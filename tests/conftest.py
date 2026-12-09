"""Shared fixtures, S-expression parser, and contract validators for MathAbstract.

Strictly follows ``contracts/ir_schema.md`` (v1.0). All external binary and DB
accesses are read-only against repository artifacts and temporary test dirs.
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import Any

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
ARTIFACTS_DIR = REPO_ROOT / "artifacts"
MANIFESTS_DIR = REPO_ROOT / "manifests"
RUST_ENGINE_DIR = REPO_ROOT / "rust_engine"
STD_SCOUT_DIR = REPO_ROOT / "lean_env" / "std_scout"
MATHLIB_DAG_SQLITE = Path(
    os.environ.get("MATHLIB_DAG_SQLITE", str(ARTIFACTS_DIR / "mathlib_dag.sqlite"))
)


def require_local_artifact(path: Path) -> Path:
    """Return `path` if present, or skip cleanly when gitignored export dumps are absent."""
    if not path.is_file():
        pytest.skip(f"Local generated artifact not present (gitignored): {path.name}")
    return path

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

FORBIDDEN_UNSEALED_CERT_PREFIXES: tuple[str, ...] = (
    "Lean.Grind.",
    "Int.Linear.",
    "Lean.Omega.",
    "Mathlib.Tactic.Ring.",
    "Mathlib.Tactic.Linarith.",
    "Mathlib.Tactic.Abel.",
    "Mathlib.Tactic.Polyrith.",
    "Mathlib.Tactic.Positivity.",
    "Mathlib.Tactic.FunProp.",
    "Mathlib.Tactic.GCongr.",
    "Aesop.",
)

VALID_SEXP_HEADS: frozenset[str] = frozenset(
    {
        "lam",
        "forall",
        "let",
        "app",
        "const",
        "slot",
        "bvar",
        "lit",
        "sort",
        "inst",
        "cert",
        "eq_chain",
        "irrel",
        "dual",
        "op",
        "ac_bag",
        # Level expressions inside (sort ...) and (const ...)
        "zero",
        "succ",
        "max",
        "imax",
        "param",
        "mvar",
        # Meta / hole / pattern nodes emitted by Stitch or DTS-AU
        "hole",
        "mapp",
        "proj",
        "fvar",
    }
)


# ---------------------------------------------------------------------------
# Strict S-expression parser (contracts/ir_schema.md §2)
# ---------------------------------------------------------------------------

Sexp = str | list["Sexp"]


def tokenize_sexp(text: str) -> list[str]:
    """Tokenize a canonical prefix S-expression (supporting quoted atoms)."""
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in ("(", ")"):
            tokens.append(ch)
            i += 1
            continue
        if ch == '"':
            j = i + 1
            buf = ['"']
            while j < n:
                c = text[j]
                buf.append(c)
                if c == "\\" and j + 1 < n:
                    j += 1
                    buf.append(text[j])
                elif c == '"':
                    j += 1
                    break
                j += 1
            tokens.append("".join(buf))
            i = j
            continue
        j = i
        while j < n and not text[j].isspace() and text[j] not in ("(", ")"):
            j += 1
        tokens.append(text[i:j])
        i = j
    return tokens


def parse_sexp(text: str) -> Sexp:
    """Parse a single canonical S-expression; raises ValueError on malformed input."""
    tokens = tokenize_sexp(text)
    if not tokens:
        raise ValueError("Empty S-expression")

    stack: list[list[Sexp]] = []
    root: list[Sexp] = []
    cur = root
    for tok in tokens:
        if tok == "(":
            node: list[Sexp] = []
            cur.append(node)
            stack.append(cur)
            cur = node
        elif tok == ")":
            if not stack:
                raise ValueError(f"Unmatched ')' in S-expression: {text[:120]!r}")
            cur = stack.pop()
        else:
            cur.append(tok)
    if stack:
        raise ValueError(f"Unclosed '(' in S-expression: {text[:120]!r}")
    if len(root) != 1:
        raise ValueError(
            f"Expected single root S-expression, got {len(root)}: {text[:120]!r}"
        )
    return root[0]


def iter_sexp_nodes(expr: Sexp) -> list[list[Sexp]]:
    """Pre-order traversal yielding every list node inside ``expr``."""
    out: list[list[Sexp]] = []
    stack: list[Sexp] = [expr]
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            out.append(cur)
            for child in reversed(cur):
                if isinstance(child, list):
                    stack.append(child)
    return out


def find_unsealed_consts(expr: Sexp) -> list[str]:
    """Return all ``(const <name> ...)`` names appearing OUTSIDE ``(cert ...)``."""
    found: list[str] = []
    stack: list[Sexp] = [expr]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, list) or not cur:
            continue
        head = cur[0]
        if head == "cert":
            # Everything inside (cert <family> <prop>) is sealed by (C1).
            continue
        if head == "const" and len(cur) >= 2 and isinstance(cur[1], str):
            found.append(cur[1])
            continue
        for child in reversed(cur[1:]):
            if isinstance(child, list):
                stack.append(child)
    return found


def sexp_has_consecutive_dual(expr: Sexp) -> bool:
    """Return True if ``(dual (dual ...))`` or ``(op (op ...))`` appears unreduced."""
    for node in iter_sexp_nodes(expr):
        if len(node) == 2 and node[0] in ("dual", "op"):
            child = node[1]
            if isinstance(child, list) and len(child) >= 1 and child[0] == node[0]:
                return True
    return False


# ---------------------------------------------------------------------------
# Artifact & binary locators
# ---------------------------------------------------------------------------


def load_jsonl(path: Path) -> list[dict[str, Any]]:
    """Read a UTF-8 JSONL file into a list of dicts."""
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, start=1):
            stripped = line.strip()
            if not stripped:
                continue
            try:
                obj = json.loads(stripped)
            except json.JSONDecodeError as exc:
                raise AssertionError(
                    f"Invalid JSON on {path}:{lineno}: {exc}"
                ) from exc
            assert isinstance(obj, dict), f"{path}:{lineno} must be a JSON object"
            rows.append(obj)
    return rows


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> Path:
    """Write a list of dicts to a UTF-8 JSONL file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")
    return path


def find_rust_engine_bin() -> Path:
    """Locate the compiled ``mathabstract-engine`` binary (release preferred)."""
    exe_ext = ".exe" if os.name == "nt" else ""
    candidates = [
        RUST_ENGINE_DIR / "target" / "release" / f"mathabstract-engine{exe_ext}",
        RUST_ENGINE_DIR / "target" / "debug" / f"mathabstract-engine{exe_ext}",
    ]
    for path in candidates:
        if path.is_file():
            return path
    raise AssertionError(
        f"mathabstract-engine binary not found in {[str(p) for p in candidates]}; "
        "build rust_engine with `cargo build --release` first."
    )


def find_lean_bin(name: str) -> Path:
    """Locate a compiled Lean executable under ``lean_env/std_scout/.lake/build/bin``."""
    exe_ext = ".exe" if os.name == "nt" else ""
    path = STD_SCOUT_DIR / ".lake" / "build" / "bin" / f"{name}{exe_ext}"
    if path.is_file():
        return path
    raise AssertionError(
        f"Lean executable `{name}` not found at {path}; build std_scout with `lake build`."
    )


def run_rust_engine(
    input_jsonl: Path,
    method: str,
    out_jsonl: Path,
    metrics_json: Path,
    *,
    max_arity: int = 6,
    min_support: int = 3,
    min_modules: int = 2,
    max_enodes: int = 500_000,
    sat_iters: int = 2,
    timeout: float = 30.0,
) -> tuple[list[dict[str, Any]], dict[str, Any], subprocess.CompletedProcess[str]]:
    """Invoke ``mathabstract-engine`` via the locked §6 CLI contract."""
    binary = find_rust_engine_bin()
    cmd = [
        str(binary),
        "--input",
        str(input_jsonl),
        "--method",
        method,
        "--out",
        str(out_jsonl),
        "--metrics-out",
        str(metrics_json),
        "--max-arity",
        str(max_arity),
        "--min-support",
        str(min_support),
        "--min-modules",
        str(min_modules),
        "--max-enodes",
        str(max_enodes),
        "--sat-iters",
        str(sat_iters),
    ]
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout,
        check=False,
    )
    assert proc.returncode == 0, (
        f"mathabstract-engine failed (rc={proc.returncode}):\n"
        f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    candidates = load_jsonl(out_jsonl) if out_jsonl.is_file() else []
    metrics = (
        json.loads(metrics_json.read_text(encoding="utf-8"))
        if metrics_json.is_file()
        else {}
    )
    return candidates, metrics, proc


def run_lean_verifier(
    candidates_jsonl: Path,
    export_jsonl: Path,
    class_dag_json: Path,
    out_jsonl: Path,
    *,
    check_dedup: bool = True,
    max_candidates: int = 50,
    timeout: float = 120.0,
) -> tuple[list[dict[str, Any]], subprocess.CompletedProcess[str]]:
    """Invoke Lean ``verifier`` via the locked §7 CLI contract (`lake exe` for DLL path)."""
    find_lean_bin("verifier")  # assert executable was actually built
    cmd = [
        "lake",
        "--dir",
        str(STD_SCOUT_DIR),
        "exe",
        "verifier",
        "--candidates",
        str(candidates_jsonl),
        "--export",
        str(export_jsonl),
        "--class-dag",
        str(class_dag_json),
        "--out",
        str(out_jsonl),
        "--check-dedup",
        "true" if check_dedup else "false",
        "--max-candidates",
        str(max_candidates),
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(STD_SCOUT_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout,
        check=False,
    )
    assert proc.returncode == 0, (
        f"Lean verifier failed (rc={proc.returncode}):\n"
        f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    rows = load_jsonl(out_jsonl) if out_jsonl.is_file() else []
    return rows, proc


def make_export_record(
    decl_name: str,
    module: str,
    proof_c0_c4_sexp: str,
    *,
    kind: str = "theorem",
    is_prop: bool = True,
    is_private: bool = False,
    is_to_dual_or_additive_twin: bool = False,
    twin_source: str | None = None,
    level_params: list[str] | None = None,
    type_telescope: list[dict[str, Any]] | None = None,
    stmt_norm_sexp: str = "(const True )",
    proof_no_c15_sexp: str | None = None,
    proof_raw_dag_nodes: int = 30,
    proof_raw_tree_nodes: int = 60,
    proof_c0_c4_dag_nodes: int = 12,
    proof_no_c15_dag_nodes: int = 18,
    boilerplate_collapsed_nodes: int = 6,
    cert_leaves: list[dict[str, Any]] | None = None,
    used_consts: list[str] | None = None,
    surface_tokens_raw: int = 30,
    surface_tokens_clean: int = 24,
    heartbeats_clean: int = 1000,
) -> dict[str, Any]:
    """Construct a schema-compliant §4 exporter record for synthetic tests."""
    return {
        "decl_name": decl_name,
        "module": module,
        "kind": kind,
        "is_prop": is_prop,
        "is_private": is_private,
        "is_to_dual_or_additive_twin": is_to_dual_or_additive_twin,
        "twin_source": twin_source,
        "level_params": level_params if level_params is not None else [],
        "type_telescope": type_telescope if type_telescope is not None else [],
        "stmt_raw_sexp": stmt_norm_sexp,
        "stmt_norm_sexp": stmt_norm_sexp,
        "proof_raw_dag_nodes": proof_raw_dag_nodes,
        "proof_raw_tree_nodes": proof_raw_tree_nodes,
        "proof_c0_c4_sexp": proof_c0_c4_sexp,
        "proof_c0_c4_dag_nodes": proof_c0_c4_dag_nodes,
        "proof_no_c15_sexp": proof_no_c15_sexp or proof_c0_c4_sexp,
        "proof_no_c15_dag_nodes": proof_no_c15_dag_nodes,
        "boilerplate_collapsed_nodes": boilerplate_collapsed_nodes,
        "cert_leaves": cert_leaves if cert_leaves is not None else [],
        "used_consts": used_consts if used_consts is not None else [],
        "surface_tokens_raw": surface_tokens_raw,
        "surface_tokens_clean": surface_tokens_clean,
        "heartbeats_clean": heartbeats_clean,
        "info_spans": [],
    }


@pytest.fixture(scope="session")
def phase0_export_rows() -> list[dict[str, Any]]:
    """Load the live Phase-0 exported Std corpus."""
    path = require_local_artifact(ARTIFACTS_DIR / "phase0_export.jsonl")
    rows = load_jsonl(path)
    assert len(rows) >= 500, f"Phase-0 export unexpectedly small: {len(rows)} rows"
    return rows


@pytest.fixture(scope="session")
def phase0_class_dag() -> dict[str, Any]:
    """Load the live Phase-0 typeclass inheritance DAG."""
    path = require_local_artifact(ARTIFACTS_DIR / "phase0_class_dag.json")
    return json.loads(path.read_text(encoding="utf-8"))
