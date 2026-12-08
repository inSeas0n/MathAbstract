"""Read-only SQLite topology oracle over mathlib_dag.sqlite, formalizes_ledger.sqlite, and cross_shelf_graph.sqlite.

Provides:
- `seal_split`: SHA-256-sealed leak-free topological-DAG prefix/suffix split (`disc_to_ho_leak == 0`).
- `import_meet`: <1 ms common-ancestor import placement oracle.
- `prescreen_families`: avg_out_degree >= 4.0 structural family prescreener deduplicating `@[to_additive]` & homonyms.
- `seal_subobject_14_families`: Phase-2 sealed manifest of the 14 Subobject + ModelTheory.Substructures families.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sqlite3
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

DEFAULT_DAG_DB = Path(
    os.environ.get(
        "MATHLIB_DAG_SQLITE",
        r"C:\Antigravity\Hippo\out\domains\math-formal-rag\mathlib_dag.sqlite",
    )
)
DEFAULT_LEDGER_DB = Path(
    os.environ.get(
        "FORMALIZES_LEDGER_SQLITE",
        r"C:\Antigravity\Hippo\out\formalizes_ledger.sqlite",
    )
)
DEFAULT_CROSS_DB = Path(
    os.environ.get(
        "CROSS_SHELF_GRAPH_SQLITE",
        r"C:\Antigravity\Hippo\out\cross_shelf_graph.sqlite",
    )
)

# Canonical 14 Verified Mathlib4 v4.36.0 Directed-Sup Subobject + ModelTheory.Substructure Families
# (strictly deduplicated against AddSub* @[to_additive] twins)
SUBOBJECT_14_CANONICAL: list[tuple[str, str, list[str]]] = [
    (
        "Subsemigroup",
        "Mathlib.Algebra.Group.Subsemigroup.Defs",
        ["Mathlib.Algebra.Group.Subsemigroup.Membership", "Mathlib.Algebra.Group.Subsemigroup.Lemmas"],
    ),
    (
        "Submonoid",
        "Mathlib.Algebra.Group.Submonoid.Defs",
        ["Mathlib.Algebra.Group.Submonoid.Membership", "Mathlib.Algebra.Group.Submonoid.Pointwise"],
    ),
    (
        "Subgroup",
        "Mathlib.Algebra.Group.Subgroup.Defs",
        ["Mathlib.Algebra.Group.Subgroup.Lattice", "Mathlib.Algebra.Group.Subgroup.Pointwise"],
    ),
    (
        "Subsemiring",
        "Mathlib.Algebra.Ring.Subsemiring.Defs",
        ["Mathlib.Algebra.Ring.Subsemiring.Basic", "Mathlib.Algebra.Ring.Subsemiring.Pointwise"],
    ),
    (
        "Subring",
        "Mathlib.Algebra.Ring.Subring.Defs",
        ["Mathlib.Algebra.Ring.Subring.Basic", "Mathlib.Algebra.Ring.Subring.Pointwise"],
    ),
    (
        "NonUnitalSubsemiring",
        "Mathlib.RingTheory.NonUnitalSubsemiring.Defs",
        ["Mathlib.RingTheory.NonUnitalSubsemiring.Basic"],
    ),
    (
        "NonUnitalSubring",
        "Mathlib.RingTheory.NonUnitalSubring.Defs",
        ["Mathlib.RingTheory.NonUnitalSubring.Basic"],
    ),
    (
        "Submodule",
        "Mathlib.Algebra.Module.Submodule.Defs",
        ["Mathlib.LinearAlgebra.Span.Defs", "Mathlib.LinearAlgebra.Span.Basic"],
    ),
    (
        "Subalgebra",
        "Mathlib.Algebra.Algebra.Subalgebra.Basic",
        ["Mathlib.Algebra.Algebra.Subalgebra.Directed"],
    ),
    (
        "NonUnitalSubalgebra",
        "Mathlib.Algebra.Algebra.NonUnitalSubalgebra",
        ["Mathlib.Algebra.Algebra.NonUnitalSubalgebra"],
    ),
    (
        "NonUnitalStarSubalgebra",
        "Mathlib.Algebra.Star.NonUnitalSubalgebra",
        ["Mathlib.Algebra.Star.NonUnitalSubalgebra"],
    ),
    (
        "Subfield",
        "Mathlib.Algebra.Field.Subfield.Defs",
        ["Mathlib.Algebra.Field.Subfield.Basic"],
    ),
    (
        "IntermediateField",
        "Mathlib.FieldTheory.IntermediateField.Basic",
        ["Mathlib.FieldTheory.IntermediateField.Adjoin.Basic"],
    ),
    (
        "FirstOrder.Language.Substructure",
        "Mathlib.ModelTheory.Substructures",
        ["Mathlib.ModelTheory.Substructures"],
    ),
]

# Directed-Sup closure property aliases normalized across snake/camel Mathlib conventions
DIRECTED_SUP_ALIASES: dict[str, list[str]] = {
    "coe_iSup_of_directed": ["coe_iSup_of_directed"],
    "mem_iSup_of_directed": ["mem_iSup_of_directed"],
    "coe_sSup_of_directedOn": ["coe_sSup_of_directedOn", "coe_sSup_of_directed_on"],
    "mem_sSup_of_directedOn": ["mem_sSup_of_directedOn", "mem_sSup_of_directed_on", "mem_sSup_of_directed"],
    "coe_iSup_eq_iUnion_finset_coe_biSup": ["coe_iSup_eq_iUnion_finset_coe_biSup"],
    "coe_iSup_of_chain": ["coe_iSup_of_chain"],
    "mem_iSup_of_chain": ["mem_iSup_of_chain"],
    "isMulCommutative_iSup": ["isMulCommutative_iSup"],
}

# Core structural properties tracked across the 14 subobject families for Phase-2 FCA context seeding
SUBOBJECT_KEY_SUFFIXES: list[str] = list(DIRECTED_SUP_ALIASES.keys()) + [
    "ext",
    "le_def",
    "mem_top",
    "mem_bot",
    "mem_inf",
    "mem_sInf",
    "coe_inf",
    "coe_sInf",
    "coe_top",
    "coe_bot",
    "closure_le",
    "subset_closure",
    "closure_eq",
    "closure_mono",
    "gc",
    "gi",
    "map_comap_le",
    "le_comap_map",
    "map_le_iff_le_comap",
    "comap_mono",
    "map_mono",
    "comap_top",
    "comap_bot",
    "map_bot",
    "comap_inf",
    "map_sup",
    "mem_map",
    "mem_comap",
    "completeLattice",
    "setLike",
]


def _connect_ro(path: Path) -> sqlite3.Connection:
    uri = f"file:{path.as_posix()}?mode=ro"
    return sqlite3.connect(uri, uri=True)


def canonical_sha256(payload: dict[str, Any]) -> str:
    clean = {k: v for k, v in payload.items() if k != "sha256_manifest"}
    blob = json.dumps(clean, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def verify_manifest_sha256(manifest: dict[str, Any]) -> bool:
    expected = manifest.get("sha256_manifest")
    if not isinstance(expected, str) or len(expected) != 64:
        return False
    return canonical_sha256(manifest) == expected


def load_import_graph(
    dag_db: Path = DEFAULT_DAG_DB,
) -> tuple[dict[int, str], dict[str, int], dict[int, list[int]], dict[int, int]]:
    """Load module names, import adjacency (src -> imported dst), and theorem counts."""
    con = _connect_ro(dag_db)
    try:
        cur = con.cursor()
        id_to_name: dict[int, str] = {}
        name_to_id: dict[str, int] = {}
        for mid, mname in cur.execute("SELECT module_id, module_name FROM module_nodes"):
            id_to_name[mid] = mname
            name_to_id[mname] = mid

        imports: dict[int, list[int]] = defaultdict(list)
        for src, dst in cur.execute("SELECT src, dst FROM module_imports"):
            imports[src].append(dst)

        thm_counts: dict[int, int] = defaultdict(int)
        for mid, cnt in cur.execute(
            "SELECT module_id, COUNT(*) FROM decl_nodes WHERE kind IN ('theorem', 'lemma') GROUP BY module_id"
        ):
            thm_counts[mid] = int(cnt)
        return id_to_name, name_to_id, dict(imports), dict(thm_counts)
    finally:
        con.close()


def transitive_imports(start_ids: list[int], imports: dict[int, list[int]]) -> set[int]:
    visited: set[int] = set()
    stack = list(start_ids)
    while stack:
        u = stack.pop()
        if u in visited:
            continue
        visited.add(u)
        for v in imports.get(u, ()):
            if v not in visited:
                stack.append(v)
    return visited


def compute_topological_depths(
    subgraph_ids: set[int], imports: dict[int, list[int]]
) -> dict[int, int]:
    """Compute longest import-chain depth inside `subgraph_ids` (0 for leaf/base modules).

    Invariant: if `u` imports `v` (both in `subgraph_ids`), then `depth[u] >= depth[v] + 1 > depth[v]`.
    Therefore ANY prefix/suffix cut `D = {m : depth[m] < k}`, `H = {m : depth[m] >= k}` has
    STRICTLY ZERO reverse import edges `D -> H` (`disc_to_ho_leak == 0`).
    """
    indeg: dict[int, int] = {u: 0 for u in subgraph_ids}
    rev_adj: dict[int, list[int]] = defaultdict(list)
    for u in subgraph_ids:
        for v in imports.get(u, ()):
            if v in subgraph_ids and v != u:
                indeg[u] += 1
                rev_adj[v].append(u)

    q: deque[int] = deque(u for u, d in indeg.items() if d == 0)
    depth: dict[int, int] = {u: 0 for u in subgraph_ids}
    processed = 0
    while q:
        v = q.popleft()
        processed += 1
        dv = depth[v]
        for u in rev_adj.get(v, ()):
            if dv + 1 > depth[u]:
                depth[u] = dv + 1
            indeg[u] -= 1
            if indeg[u] == 0:
                q.append(u)

    if processed != len(subgraph_ids):
        raise ValueError(f"Cycle detected in module_imports subgraph ({processed}/{len(subgraph_ids)})")
    return depth


def count_disc_to_ho_leaks(
    disc_ids: set[int], ho_ids: set[int], imports: dict[int, list[int]]
) -> int:
    leaks = 0
    for u in disc_ids:
        for v in imports.get(u, ()):
            if v in ho_ids:
                leaks += 1
    return leaks


def seal_split(
    target_root: str,
    out_path: Path,
    phase: str = "phase1",
    mathlib_tag: str = "v4.36.0",
    target_disc_ratio: float = 0.72,
    ood_prefixes: tuple[str, ...] = ("Mathlib.Order.Filter", "Mathlib.Order.Interval", "Mathlib.Algebra.Group"),
    dag_db: Path = DEFAULT_DAG_DB,
) -> dict[str, Any]:
    """Generate and write a SHA-256-sealed leak-free topological-DAG split manifest (`ir_schema.md` §3)."""
    id_to_name, name_to_id, imports, thm_counts = load_import_graph(dag_db)

    if target_root in name_to_id:
        cone_ids = transitive_imports([name_to_id[target_root]], imports)
    else:
        matched = [mid for mid, name in id_to_name.items() if name.startswith(target_root)]
        if not matched:
            raise ValueError(f"target_root '{target_root}' not found in {dag_db}")
        cone_ids = set(matched)

    depths = compute_topological_depths(cone_ids, imports)
    unique_depths = sorted(set(depths.values()))
    total_thms = sum(thm_counts.get(m, 0) for m in cone_ids)

    best_cutoff = unique_depths[-1]
    best_err = float("inf")
    for k in unique_depths[1:]:
        disc_ids = {m for m in cone_ids if depths[m] < k}
        ho_ids = {m for m in cone_ids if depths[m] >= k}
        if not disc_ids or not ho_ids:
            continue
        disc_thms = sum(thm_counts.get(m, 0) for m in disc_ids)
        ho_thms = sum(thm_counts.get(m, 0) for m in ho_ids)
        if disc_thms == 0 or ho_thms == 0:
            continue
        ratio = disc_thms / max(1, total_thms)
        err = abs(ratio - target_disc_ratio)
        if err < best_err:
            best_err = err
            best_cutoff = k

    disc_ids = {m for m in cone_ids if depths[m] < best_cutoff}
    ho_in_ids = {m for m in cone_ids if depths[m] >= best_cutoff}
    leaks = count_disc_to_ho_leaks(disc_ids, ho_in_ids, imports)
    assert leaks == 0, f"Topological cut must yield 0 reverse leaks, got {leaks}"

    ood_mods = sorted(
        name
        for mid, name in id_to_name.items()
        if mid not in cone_ids and any(name.startswith(p) for p in ood_prefixes)
    )

    disc_mods = sorted(id_to_name[m] for m in disc_ids)
    ho_in_mods = sorted(id_to_name[m] for m in ho_in_ids)
    disc_thms = sum(thm_counts.get(m, 0) for m in disc_ids)
    ho_in_thms = sum(thm_counts.get(m, 0) for m in ho_in_ids)

    manifest: dict[str, Any] = {
        "phase": phase,
        "target_root": target_root,
        "mathlib_tag": mathlib_tag,
        "disc_to_ho_leak": leaks,
        "depth_cutoff": best_cutoff,
        "discovery_modules": disc_mods,
        "holdout_in_modules": ho_in_mods,
        "holdout_ood_modules": ood_mods,
        "stats": {
            "disc_mods": len(disc_mods),
            "ho_in_mods": len(ho_in_mods),
            "disc_thms": disc_thms,
            "ho_in_thms": ho_in_thms,
        },
    }
    manifest["sha256_manifest"] = canonical_sha256(manifest)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return manifest


def import_meet(module_names: list[str], dag_db: Path = DEFAULT_DAG_DB) -> dict[str, Any]:
    """Compute common-ancestor import meet-set (<1 ms) for legal Lean module placement."""
    id_to_name, name_to_id, imports, _ = load_import_graph(dag_db)
    valid_ids = [name_to_id[m] for m in module_names if m in name_to_id]
    if not valid_ids:
        return {"query_modules": module_names, "common_ancestors_count": 0, "maximal_meet_modules": []}

    anc_sets = [transitive_imports([mid], imports) for mid in valid_ids]
    common = set.intersection(*anc_sets)
    # Maximal elements of `common` (not imported by any other element in `common`)
    imported_by_common: set[int] = set()
    for u in common:
        for v in imports.get(u, ()):
            if v in common and v != u:
                imported_by_common.add(v)
    maximal = sorted(id_to_name[m] for m in (common - imported_by_common))
    return {
        "query_modules": sorted(set(module_names)),
        "common_ancestors_count": len(common),
        "maximal_meet_modules": maximal,
    }


def prescreen_families(
    dag_db: Path = DEFAULT_DAG_DB,
    min_avg_out_degree: float = 4.0,
    min_family_thms: int = 40,
) -> list[dict[str, Any]]:
    """Prescreen Mathlib structural families (`avg_out_degree >= 4.0`), deduplicating `@[to_additive]` & homonyms."""
    con = _connect_ro(dag_db)
    try:
        cur = con.cursor()
        rows = cur.execute(
            """
            SELECT d.qualname, d.name, m.module_name, d.kind, d.in_degree
            FROM decl_nodes d
            JOIN module_nodes m ON d.module_id = m.module_id
            WHERE d.kind IN ('structure', 'class')
              AND d.in_degree >= 25
            ORDER BY d.in_degree DESC
            LIMIT 400
            """
        ).fetchall()

        seen_additive_roots: set[str] = set()
        seen_names: set[str] = set()
        results: list[dict[str, Any]] = []
        for qualname, short_name, mod_name, kind, in_deg in rows:
            # Skip `@[to_additive]` twin families (`AddSubgroup` when `Subgroup` exists, etc.)
            if short_name.startswith("Add") and short_name[3:] in seen_additive_roots:
                continue
            # Deduplicate homonyms across unrelated modules by keeping highest in-degree primary
            if short_name in seen_names:
                continue
            stats = cur.execute(
                """
                SELECT COUNT(*), AVG(out_degree)
                FROM decl_nodes
                WHERE qualname LIKE ? AND kind IN ('theorem', 'lemma')
                """,
                (qualname + ".%",),
            ).fetchone()
            n_thms = int(stats[0] or 0)
            avg_out = float(stats[1] or 0.0)
            if n_thms >= min_family_thms and avg_out >= min_avg_out_degree:
                seen_additive_roots.add(short_name)
                seen_names.add(short_name)
                results.append(
                    {
                        "qualname": qualname,
                        "name": short_name,
                        "def_module": mod_name,
                        "kind": kind,
                        "in_degree": int(in_deg),
                        "family_thms": n_thms,
                        "avg_out_degree": round(avg_out, 3),
                    }
                )
        results.sort(key=lambda r: (-r["avg_out_degree"], -r["family_thms"]))
        return results
    finally:
        con.close()


def seal_subobject_14_families(
    out_path: Path,
    dag_db: Path = DEFAULT_DAG_DB,
    mathlib_tag: str = "v4.36.0",
) -> dict[str, Any]:
    """Generate SHA-256-sealed Phase-2 manifest for the 14 Subobject + ModelTheory.Substructures families."""
    con = _connect_ro(dag_db)
    try:
        cur = con.cursor()
        families: list[dict[str, Any]] = []
        all_def_mods: list[str] = []

        all_directed_mods: list[str] = []

        for qualname, expected_mod, directed_mods in SUBOBJECT_14_CANONICAL:
            row = cur.execute(
                """
                SELECT d.qualname, m.module_name, d.kind, d.in_degree
                FROM decl_nodes d
                JOIN module_nodes m ON d.module_id = m.module_id
                WHERE d.qualname = ?
                """,
                (qualname,),
            ).fetchone()
            mod_name = row[1] if row else expected_mod
            in_deg = int(row[3]) if row else 0
            all_def_mods.append(mod_name)
            for dm in directed_mods:
                if dm not in all_directed_mods:
                    all_directed_mods.append(dm)

            decl_rows = cur.execute(
                """
                SELECT d.qualname, d.name, d.kind, m.module_name, d.out_degree
                FROM decl_nodes d
                JOIN module_nodes m ON d.module_id = m.module_id
                WHERE d.qualname LIKE ?
                """,
                (qualname + ".%",),
            ).fetchall()

            thms = [r for r in decl_rows if r[2] in ("theorem", "lemma")]
            avg_out = sum(int(r[4]) for r in thms) / max(1, len(thms))
            family_mods = sorted({r[3] for r in decl_rows} | {mod_name} | set(directed_mods))
            present_suffixes = {r[1] for r in decl_rows}
            matched_attrs_set: set[str] = {s for s in SUBOBJECT_KEY_SUFFIXES if s in present_suffixes}
            directed_present: dict[str, str] = {}
            for canon_attr, aliases in DIRECTED_SUP_ALIASES.items():
                for alias in aliases:
                    if alias in present_suffixes:
                        matched_attrs_set.add(canon_attr)
                        directed_present[canon_attr] = f"{qualname}.{alias}"
                        break
            matched_attrs = sorted(matched_attrs_set)

            families.append(
                {
                    "family": qualname,
                    "def_module": mod_name,
                    "directed_sup_modules": list(directed_mods),
                    "in_degree": in_deg,
                    "total_decls": len(decl_rows),
                    "theorem_count": len(thms),
                    "avg_out_degree": round(avg_out, 3),
                    "modules": family_mods,
                    "directed_sup_present": directed_present,
                    "present_attributes": matched_attrs,
                }
            )
    finally:
        con.close()

    meet = import_meet(all_def_mods, dag_db=dag_db)
    payload: dict[str, Any] = {
        "phase": "phase2",
        "mathlib_tag": mathlib_tag,
        "family_count": len(families),
        "directed_sup_attributes": list(DIRECTED_SUP_ALIASES.keys()),
        "directed_sup_modules": all_directed_mods,
        "attribute_universe": list(SUBOBJECT_KEY_SUFFIXES),
        "import_meet": meet,
        "families": families,
    }
    payload["sha256_manifest"] = canonical_sha256(payload)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return payload


def query_cross_shelf_bridges(
    cross_db: Path = DEFAULT_CROSS_DB,
    ledger_db: Path = DEFAULT_LEDGER_DB,
) -> dict[str, Any]:
    """Read-only bridge query across cross_shelf_graph.sqlite and formalizes_ledger.sqlite."""
    summary: dict[str, Any] = {"cross_shelf_edges": {}, "formalizes_entries": 0}
    if cross_db.exists():
        con = _connect_ro(cross_db)
        try:
            for et, cnt in con.execute("SELECT edge_type, COUNT(*) FROM edges GROUP BY edge_type"):
                summary["cross_shelf_edges"][et] = int(cnt)
        finally:
            con.close()
    if ledger_db.exists():
        con = _connect_ro(ledger_db)
        try:
            summary["formalizes_entries"] = int(
                con.execute("SELECT COUNT(*) FROM formalizes_entries").fetchone()[0]
            )
        finally:
            con.close()
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="MathAbstract cold topology oracle")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_seal = sub.add_parser("seal-split")
    p_seal.add_argument("--target-root", default="Mathlib.Order.Heyting.Hom")
    p_seal.add_argument("--phase", default="phase1")
    p_seal.add_argument("--out", required=True)
    p_seal.add_argument("--ratio", type=float, default=0.72)

    p_sub = sub.add_parser("seal-subobjects")
    p_sub.add_argument("--out", required=True)

    p_meet = sub.add_parser("import-meet")
    p_meet.add_argument("modules", nargs="+")

    p_pre = sub.add_parser("prescreen-families")
    p_pre.add_argument("--min-avg-out-degree", type=float, default=4.0)

    args = parser.parse_args()
    if args.cmd == "seal-split":
        res = seal_split(args.target_root, Path(args.out), phase=args.phase, target_disc_ratio=args.ratio)
        print(json.dumps({"out": args.out, "sha256": res["sha256_manifest"], "stats": res["stats"], "disc_to_ho_leak": res["disc_to_ho_leak"]}))
    elif args.cmd == "seal-subobjects":
        res = seal_subobject_14_families(Path(args.out))
        print(json.dumps({"out": args.out, "sha256": res["sha256_manifest"], "family_count": res["family_count"], "import_meet": res["import_meet"]["maximal_meet_modules"][:10]}))
    elif args.cmd == "import-meet":
        print(json.dumps(import_meet(args.modules), indent=2))
    elif args.cmd == "prescreen-families":
        print(json.dumps(prescreen_families(min_avg_out_degree=args.min_avg_out_degree)[:25], indent=2))


if __name__ == "__main__":
    main()
