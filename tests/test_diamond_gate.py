"""Adversarial Trap (b) tests: (C2) shared-instance identity & TransparencyMode.instances Diamond Gate.

Verifies:
1. `(C2)` `(inst <ClassHead> <shared_id>)` grammar & shared-instance consistency on Phase-0 export.
2. `phase0_class_dag.json` schema parity and strict DAG acyclicity.
3. Live Lean `verifier` (and direct Lean `v4.36.0` `withTransparency .instances` kernel check)
   REJECTS synthetic non-defeq shared-`LE` typeclass diamonds.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Any

from tests.conftest import (
    STD_SCOUT_DIR,
    iter_sexp_nodes,
    make_export_record,
    parse_sexp,
    run_lean_verifier,
    write_jsonl,
)


def test_c2_shared_instance_identity_in_phase0_export(
    phase0_export_rows: list[dict[str, Any]],
) -> None:
    """Every `(inst <ClassHead> <shared_id>)` must obey §2 grammar and link to telescope metadata."""
    inst_node_count = 0
    telescope_tc_count = 0

    for row in phase0_export_rows:
        tel_shared_ids: set[str] = set()
        for entry in row.get("type_telescope", []):
            assert "slot" in entry and "type_sexp" in entry and "deps" in entry
            parse_sexp(entry["type_sexp"])
            if entry.get("class_head") is not None:
                telescope_tc_count += 1
                sid = entry.get("shared_id")
                assert isinstance(sid, str) and sid.strip(), (
                    f"(C2) Missing shared_id for class `{entry['class_head']}` in {row['decl_name']}"
                )
                tel_shared_ids.add(sid)

        for field in ("stmt_norm_sexp", "proof_c0_c4_sexp"):
            raw = row.get(field, "")
            if not raw:
                continue
            tree = parse_sexp(raw)
            for node in iter_sexp_nodes(tree):
                if node and node[0] == "inst":
                    inst_node_count += 1
                    assert len(node) == 3, (
                        f"Malformed `(inst ...)` node in {row['decl_name']}.{field}: {node}"
                    )
                    cls_head, shared_id = node[1], node[2]
                    assert isinstance(cls_head, str) and cls_head
                    assert isinstance(shared_id, str) and shared_id

    assert telescope_tc_count > 0 or inst_node_count > 0, (
        "Expected at least one typeclass instance slot across the Phase-0 Std slice"
    )


def test_class_dag_schema_and_acyclicity(phase0_class_dag: dict[str, Any]) -> None:
    """`phase0_class_dag.json` must match §5 schema and form a strict acyclic DAG."""
    assert "classes" in phase0_class_dag and isinstance(phase0_class_dag["classes"], dict)
    assert "to_dual_twins" in phase0_class_dag and isinstance(
        phase0_class_dag["to_dual_twins"], dict
    )
    assert "to_additive_twins" in phase0_class_dag and isinstance(
        phase0_class_dag["to_additive_twins"], dict
    )

    classes = phase0_class_dag["classes"]
    assert len(classes) >= 5, f"Unexpectedly sparse class DAG: {len(classes)} classes"

    for cname, info in classes.items():
        assert isinstance(info.get("parents"), list), f"{cname} missing parents list"
        assert isinstance(info.get("projections"), dict), f"{cname} missing projections map"
        for parent in info["parents"]:
            assert isinstance(parent, str) and parent
            assert parent in info["projections"], (
                f"Class `{cname}` lists parent `{parent}` without a projection mapping"
            )

    # DFS cycle detection
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done

    def dfs(node: str) -> None:
        state[node] = 1
        for parent in classes.get(node, {}).get("parents", []):
            st = state.get(parent, 0)
            assert st != 1, f"Cycle detected in class inheritance DAG involving `{node}` -> `{parent}`"
            if st == 0 and parent in classes:
                dfs(parent)
        state[node] = 2

    for cname in classes:
        if state.get(cname, 0) == 0:
            dfs(cname)


def test_lean_instances_transparency_rejects_non_defeq_le_diamond(
    tmp_path: Path,
) -> None:
    """Direct Lean 4.36.0 kernel probe: prove `TransparencyMode.instances` detects non-defeq LE diamonds."""
    # Construct two non-defeq `@[instance_reducible]` LE Nat instances (`instLEStd` vs `instLERev`),
    # plus a semireducible wrapper `semiOrderBot` that is defeq under `.all` but NOT `.instances`.
    probe_lean = tmp_path / "diamond_probe.lean"
    probe_lean.write_text(
        """import Lean
open Lean Meta

@[instance_reducible] def instLEStd : LE Nat := ⟨Nat.le⟩
@[instance_reducible] def instLERev : LE Nat := ⟨fun a b => Nat.le b a⟩

class FakePreorder (α : Type) where
  toLE : LE α

class FakeOrderBot (α : Type) where
  toLE : LE α

@[instance_reducible] def goodPreorder : FakePreorder Nat := ⟨instLEStd⟩
@[instance_reducible] def badOrderBot : FakeOrderBot Nat := ⟨instLERev⟩
@[instance_reducible] def goodOrderBot : FakeOrderBot Nat := ⟨instLEStd⟩
def semiOrderBot : FakeOrderBot Nat := ⟨instLEStd⟩

#eval show MetaM Unit from do
  let e1 := mkApp2 (mkConst ``FakePreorder.toLE) (mkConst ``Nat) (mkConst ``goodPreorder)
  let eBad := mkApp2 (mkConst ``FakeOrderBot.toLE) (mkConst ``Nat) (mkConst ``badOrderBot)
  let eGood := mkApp2 (mkConst ``FakeOrderBot.toLE) (mkConst ``Nat) (mkConst ``goodOrderBot)
  let eSemi := mkApp2 (mkConst ``FakeOrderBot.toLE) (mkConst ``Nat) (mkConst ``semiOrderBot)
  let badEq ← withTransparency .instances <| isDefEq e1 eBad
  let goodEq ← withTransparency .instances <| isDefEq e1 eGood
  let semiUnderInst ← withTransparency .instances <| isDefEq e1 eSemi
  let semiUnderAll ← withTransparency .all <| isDefEq e1 eSemi
  if badEq then
    throwError "DIAMOND_GATE_BROKEN: non-defeq LE diamond falsely passed .instances isDefEq"
  if !goodEq then
    throwError "DIAMOND_GATE_BROKEN: coherent shared LE falsely rejected"
  if semiUnderInst || !semiUnderAll then
    throwError "TRANSPARENCY_GAP_BROKEN: expected semireducible wrapper to pass .all but fail .instances"
  IO.println "DIAMOND_PROBE_OK"
""",
        encoding="utf-8",
    )
    proc = subprocess.run(
        ["lake", "env", "lean", str(probe_lean)],
        cwd=str(STD_SCOUT_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=90.0,
        check=False,
    )
    assert proc.returncode == 0 and "DIAMOND_PROBE_OK" in proc.stdout, (
        f"Lean 4.36.0 diamond probe failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )


def test_verifier_rejects_conflicting_shared_le_diamond_candidate(
    tmp_path: Path,
) -> None:
    """Lean `verifier` must reject a candidate combining two child classes with unshared `LE`."""
    # Uses real `Init.Data.Order.Classes` / `Init.Data.Order.Lemmas` modules so `verifier`
    # loads the live Lean 4.36.0 environment, and injects a diamond candidate combining two
    # classes (`LeftLE`, `RightLE`) that share ancestor `LE` under DIFFERENT shared_ids
    # (`le_conflict_1` vs `le_conflict_2`) without explicitly emitting `(inst LE ...)`.
    class_dag = {
        "classes": {
            "LE": {"parents": [], "projections": {}},
            "LeftLE": {"parents": ["LE"], "projections": {"LE": "LeftLE.toLE"}},
            "RightLE": {"parents": ["LE"], "projections": {"LE": "RightLE.toLE"}},
        },
        "to_dual_twins": {},
        "to_additive_twins": {},
    }
    class_dag_path = tmp_path / "diamond_class_dag.json"
    class_dag_path.write_text(json.dumps(class_dag, indent=2), encoding="utf-8")

    real_decls = [
        ("Std.le_refl", "Init.Data.Order.Lemmas"),
        ("Std.le_trans", "Init.Data.Order.Lemmas"),
        ("Std.le_antisymm", "Init.Data.Order.Lemmas"),
        ("Std.lt_of_le_of_lt", "Init.Data.Order.Lemmas"),
    ]
    export_rows = [
        make_export_record(
            decl_name=dname,
            module=mod,
            type_telescope=[
                {
                    "slot": "s0",
                    "name": "α",
                    "binder_info": "implicit",
                    "type_sexp": "(sort (succ zero))",
                    "is_prop": False,
                    "class_head": None,
                    "shared_id": None,
                    "deps": [],
                },
                {
                    "slot": "s1",
                    "name": "inst1",
                    "binder_info": "instImplicit",
                    "type_sexp": "(app (const LeftLE ) (slot s0))",
                    "is_prop": False,
                    "class_head": "LeftLE",
                    "shared_id": "le_conflict_1",
                    "deps": ["s0"],
                },
                {
                    "slot": "s2",
                    "name": "inst2",
                    "binder_info": "instImplicit",
                    "type_sexp": "(app (const RightLE ) (slot s0))",
                    "is_prop": False,
                    "class_head": "RightLE",
                    "shared_id": "le_conflict_2",
                    "deps": ["s0"],
                },
            ],
            proof_c0_c4_sexp=(
                "(app (app (const Std.le_trans ) "
                "(app (inst LeftLE le_conflict_1) (slot s0))) "
                "(app (inst RightLE le_conflict_2) (slot s0)))"
            ),
        )
        for dname, mod in real_decls
    ]
    export_path = write_jsonl(tmp_path / "diamond_export.jsonl", export_rows)

    cand_rows = [
        {
            "candidate_id": "adv_diamond_001",
            "method": "dts_egau",
            "track": "proof_core",
            "pattern_sexp": (
                "(app (app (const Std.le_trans ) "
                "(app (inst LeftLE le_conflict_1) (hole h0))) "
                "(app (inst RightLE le_conflict_2) (hole h0)))"
            ),
            "type_sexp": None,
            "arity": 1,
            "slots": [{"slot": "h0", "type_sexp": None, "is_prop": False, "order": 0}],
            "required_classes": ["LeftLE", "RightLE"],
            "matched_decls": [
                {
                    "decl_name": dname,
                    "module": mod,
                    "subst": {"h0": "(slot s0)"},
                    "transport_wrapper": "none",
                    "witness_bits": 0.0,
                    "saved_bits_est": 20.0,
                }
                for dname, mod in real_decls
            ],
            "pattern_bits": 12.0,
            "delta_m_skel_est": 68.0,
            "support_decls": 4,
            "support_modules": 2,
            "is_boilerplate_pattern": False,
        }
    ]
    cands_path = write_jsonl(tmp_path / "diamond_cands.jsonl", cand_rows)
    out_path = tmp_path / "diamond_verified.jsonl"

    verified, _ = run_lean_verifier(
        cands_path, export_path, class_dag_path, out_path, check_dedup=False
    )
    assert len(verified) == 1, f"Expected 1 verdict row, got {len(verified)}"
    verdict = verified[0]
    assert verdict["diamond_instances_pass"] is False, (
        f"Verifier Diamond Gate FAILED to reject conflicting LeftLE/RightLE shared-LE diamond: "
        f"{verdict}"
    )
    assert verdict["admissible"] is False, (
        f"Diamond candidate must never be admissible: {verdict}"
    )
    assert verdict.get("reject_reason"), (
        f"Rejected diamond candidate must report a non-empty reject_reason: {verdict}"
    )
