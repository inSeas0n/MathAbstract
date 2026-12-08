"""Staged pipeline orchestrator (`phase0`, `phase1`, `phase2`, `phase3`) driving:
Lean `exporter` -> Rust `mathabstract-engine` (5 methods) -> Lean `verifier` -> `fca_synth` -> `mdl_milp`.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

from mathabstract.fca_synth import synthesize_from_manifest
from mathabstract.mdl_milp import evaluate_phase0_gate, select_optimal_library_milp
from mathabstract.topology import (
    query_cross_shelf_bridges,
    seal_split,
    seal_subobject_14_families,
    verify_manifest_sha256,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
RUST_BIN = REPO_ROOT / "rust_engine" / "target" / "release" / "mathabstract-engine.exe"
ARTIFACTS_DIR = REPO_ROOT / "artifacts"
MANIFESTS_DIR = REPO_ROOT / "manifests"

METHODS_ORDER = ["no_c15_stitch", "b0_stitch", "b1_stitch", "b2_lgg", "dts_egau"]


def _run_cmd(cmd: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def _load_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if s:
                rows.append(json.loads(s))
    return rows


def run_rust_suite(
    export_jsonl: Path,
    phase: str,
    methods: list[str] | None = None,
    max_arity: int = 6,
    min_support: int = 3,
    min_modules: int = 2,
    max_enodes: int = 500_000,
    sat_iters: int = 2,
) -> dict[str, dict[str, Any]]:
    if not RUST_BIN.exists():
        raise FileNotFoundError(f"Rust binary missing at {RUST_BIN}; run `cargo build --release` first.")
    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    results: dict[str, dict[str, Any]] = {}
    for method in methods or METHODS_ORDER:
        cand_out = ARTIFACTS_DIR / f"{phase}_candidates_{method}.jsonl"
        metrics_out = ARTIFACTS_DIR / f"{phase}_metrics_{method}.json"
        _run_cmd(
            [
                str(RUST_BIN),
                "--input",
                str(export_jsonl),
                "--method",
                method,
                "--out",
                str(cand_out),
                "--metrics-out",
                str(metrics_out),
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
        )
        metrics = json.loads(metrics_out.read_text(encoding="utf-8"))
        metrics["candidates_file"] = str(cand_out)
        results[method] = metrics
    return results


def _find_lean_exe(env_name: str, exe_name: str) -> Path | None:
    p = REPO_ROOT / "lean_env" / env_name / ".lake" / "build" / "bin" / f"{exe_name}.exe"
    return p if p.exists() else None


def run_phase0(
    export_jsonl: Path | None = None,
    class_dag_json: Path | None = None,
    lean_native_ms: float | None = None,
) -> dict[str, Any]:
    export_path = export_jsonl or (ARTIFACTS_DIR / "phase0_export.jsonl")
    dag_path = class_dag_json or (ARTIFACTS_DIR / "phase0_class_dag.json")
    if not export_path.exists():
        raise FileNotFoundError(f"Phase-0 export not found at {export_path}")

    decls = _load_jsonl(export_path)
    n_decls = len(decls)
    raw_avg = sum(int(d.get("proof_raw_dag_nodes", 0)) for d in decls) / max(1, n_decls)
    no_c15_avg = sum(int(d.get("proof_no_c15_dag_nodes", 0)) for d in decls) / max(1, n_decls)
    c0_c4_avg = sum(int(d.get("proof_c0_c4_dag_nodes", 0)) for d in decls) / max(1, n_decls)

    method_metrics = run_rust_suite(export_path, phase="phase0")

    # Invoke Lean `verifier` via `lake --dir ... exe verifier` (resolves Windows libleanshared.dll)
    std_scout_dir = REPO_ROOT / "lean_env" / "std_scout"
    verifier_bin = _find_lean_exe("std_scout", "verifier")
    verified_summaries: dict[str, Any] = {}
    sorry_count = 0
    nonstd_axioms = 0
    if verifier_bin is not None and dag_path.exists():
        for m in ("b1_stitch", "dts_egau"):
            cand_file = Path(method_metrics[m]["candidates_file"])
            ver_out = ARTIFACTS_DIR / f"phase0_verified_{m}.jsonl"
            if cand_file.exists() and cand_file.stat().st_size > 0:
                try:
                    _run_cmd(
                        [
                            "lake",
                            "--dir",
                            str(std_scout_dir),
                            "exe",
                            "verifier",
                            "--candidates",
                            str(cand_file),
                            "--export",
                            str(export_path),
                            "--class-dag",
                            str(dag_path),
                            "--out",
                            str(ver_out),
                            "--check-dedup",
                            "true",
                            "--max-candidates",
                            "25",
                        ],
                        cwd=std_scout_dir,
                    )
                    vrows = _load_jsonl(ver_out)
                    for vr in vrows:
                        if not vr.get("sorry_free", True):
                            sorry_count += 1
                        bad = set(vr.get("axioms", [])) - {"propext", "Classical.choice", "Quot.sound"}
                        if bad:
                            nonstd_axioms += 1
                    milp_res = select_optimal_library_milp(vrows, require_surface_gain=False)
                    verified_summaries[m] = {"verified_rows": len(vrows), "milp": milp_res}
                except Exception as exc:
                    verified_summaries[m] = {"verifier_error": str(exc)}

    # Check native_au timing if recorded (`phase0_native_au.json` or `phase0_native_au_metrics.json`)
    if lean_native_ms is None:
        for fname in ("phase0_native_au.json", "phase0_native_au_metrics.json"):
            native_metrics_path = ARTIFACTS_DIR / fname
            if native_metrics_path.exists():
                nm = json.loads(native_metrics_path.read_text(encoding="utf-8"))
                val = float(nm.get("total_ms", nm.get("elapsed_ms", 0.0)))
                if val > 0:
                    lean_native_ms = val
                    break

    no_c15_bp = int(method_metrics["no_c15_stitch"]["candidates_boilerplate"])
    c0_c4_bp = int(method_metrics["b1_stitch"]["candidates_boilerplate"])
    dts_ms = float(method_metrics["dts_egau"]["elapsed_ms"])

    gate = evaluate_phase0_gate(
        no_c15_bp_count=no_c15_bp,
        c0_c4_bp_count=c0_c4_bp,
        raw_avg_nodes=raw_avg,
        c0_c4_avg_nodes=c0_c4_avg,
        rust_ms=dts_ms,
        lean_native_ms=lean_native_ms,
        sorry_count=sorry_count,
        nonstandard_axiom_count=nonstd_axioms,
    )

    summary = {
        "phase": "phase0",
        "export_jsonl": str(export_path),
        "decls_exported": n_decls,
        "avg_dag_nodes": {
            "raw": round(raw_avg, 2),
            "no_c15": round(no_c15_avg, 2),
            "c0_c4": round(c0_c4_avg, 2),
        },
        "methods": method_metrics,
        "verified": verified_summaries,
        "gate": gate,
    }
    out_summary = ARTIFACTS_DIR / "phase0_summary.json"
    out_summary.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return summary


def run_phase1() -> dict[str, Any]:
    split_path = MANIFESTS_DIR / "phase1_split.json"
    if not split_path.exists():
        seal_split("Mathlib.Order.Heyting.Hom", split_path, phase="phase1")
    manifest = json.loads(split_path.read_text(encoding="utf-8"))
    if not verify_manifest_sha256(manifest) or manifest.get("disc_to_ho_leak") != 0:
        raise ValueError("Phase-1 split manifest failed SHA-256 or disc_to_ho_leak == 0 check")

    export_path = ARTIFACTS_DIR / "phase1_export.jsonl"
    if not export_path.exists():
        return {
            "phase": "phase1",
            "status": "awaiting_mathlib_export",
            "manifest_sha256": manifest["sha256_manifest"],
            "stats": manifest["stats"],
        }
    methods = run_rust_suite(export_path, phase="phase1")
    summary = {
        "phase": "phase1",
        "manifest_sha256": manifest["sha256_manifest"],
        "methods": methods,
    }
    (ARTIFACTS_DIR / "phase1_summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    return summary


def run_phase2() -> dict[str, Any]:
    sub_path = MANIFESTS_DIR / "subobject_14_families.json"
    if not sub_path.exists():
        seal_subobject_14_families(sub_path)
    manifest = json.loads(sub_path.read_text(encoding="utf-8"))
    if not verify_manifest_sha256(manifest):
        raise ValueError("Phase-2 subobject_14_families.json failed SHA-256 check")

    fca_out = synthesize_from_manifest(manifest)
    bridges = query_cross_shelf_bridges()
    summary = {
        "phase": "phase2",
        "manifest_sha256": manifest["sha256_manifest"],
        "fca_synthesis": fca_out,
        "cross_shelf_bridges": bridges,
    }
    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    (ARTIFACTS_DIR / "phase2_fca_summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    return summary


def run_phase3() -> dict[str, Any]:
    return {
        "phase": "phase3",
        "status": "ready_gated_behind_phase2",
        "bridges": query_cross_shelf_bridges(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="MathAbstract staged phase runner")
    parser.add_argument("phase", choices=["phase0", "phase1", "phase2", "phase3"])
    parser.add_argument("--export", type=Path, default=None)
    parser.add_argument("--class-dag", type=Path, default=None)
    parser.add_argument("--lean-native-ms", type=float, default=None)
    args = parser.parse_args()

    if args.phase == "phase0":
        res = run_phase0(args.export, args.class_dag, args.lean_native_ms)
    elif args.phase == "phase1":
        res = run_phase1()
    elif args.phase == "phase2":
        res = run_phase2()
    else:
        res = run_phase3()

    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)
