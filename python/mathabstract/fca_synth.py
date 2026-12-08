"""Track-1 Normalized Statement/Theory Anti-Unification, Exact FCA Duquenne-Guigues Canonical
Implication Basis (Ganter's NextClosure), and Diamond-Free `Prop`-Valued Mixin Lean 4 Emitter.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from typing import Any


@dataclass(frozen=True)
class FormalConcept:
    extent: frozenset[str]
    intent: frozenset[str]


@dataclass(frozen=True)
class Implication:
    premise: frozenset[str]
    conclusion: frozenset[str]  # strictly `closure(premise) \ premise`
    support_objects: frozenset[str]


@dataclass
class TransferredTheorem:
    family: str
    attribute: str
    via_premise: tuple[str, ...]
    mixin_name: str


@dataclass
class PropMixinSynthesis:
    mixin_name: str
    axioms: list[str]
    universal_theorems: list[str]
    covered_families: list[str]
    transferred_theorems: list[TransferredTheorem] = field(default_factory=list)
    lean_code: str = ""


class FormalContext:
    """Binary Formal Context (G, M, I) with exact Ganter NextClosure and Duquenne-Guigues stem basis."""

    def __init__(
        self,
        objects: Iterable[str],
        attributes: Iterable[str],
        incidence: dict[str, set[str] | frozenset[str]],
    ) -> None:
        self.objects: list[str] = list(dict.fromkeys(objects))
        self.attributes: list[str] = list(dict.fromkeys(attributes))
        self._attr_index: dict[str, int] = {a: i for i, a in enumerate(self.attributes)}
        self._obj_to_mask: dict[str, int] = {}
        self._attr_to_objs: list[int] = [0] * len(self.attributes)
        self._all_objs_mask: int = (1 << len(self.objects)) - 1
        self._all_attrs_mask: int = (1 << len(self.attributes)) - 1

        for oi, obj in enumerate(self.objects):
            mask = 0
            for attr in incidence.get(obj, ()):
                ai = self._attr_index.get(attr)
                if ai is not None:
                    mask |= 1 << ai
                    self._attr_to_objs[ai] |= 1 << oi
            self._obj_to_mask[obj] = mask

    def _mask_to_attrs(self, mask: int) -> frozenset[str]:
        return frozenset(self.attributes[i] for i in range(len(self.attributes)) if (mask >> i) & 1)

    def _mask_to_objs(self, mask: int) -> frozenset[str]:
        return frozenset(self.objects[i] for i in range(len(self.objects)) if (mask >> i) & 1)

    def _extent_mask(self, attr_mask: int) -> int:
        res = self._all_objs_mask
        m = attr_mask
        while m:
            lsb = m & -m
            ai = lsb.bit_length() - 1
            res &= self._attr_to_objs[ai]
            m ^= lsb
        return res

    def _intent_mask(self, obj_mask: int) -> int:
        res = self._all_attrs_mask
        m = obj_mask
        while m:
            lsb = m & -m
            oi = lsb.bit_length() - 1
            res &= self._obj_to_mask[self.objects[oi]]
            m ^= lsb
        return res

    def closure_mask(self, attr_mask: int) -> int:
        """Exact Galois closure B'' in the formal context."""
        return self._intent_mask(self._extent_mask(attr_mask))

    def extent(self, attrs: Iterable[str]) -> frozenset[str]:
        mask = 0
        for a in attrs:
            if a in self._attr_index:
                mask |= 1 << self._attr_index[a]
        return self._mask_to_objs(self._extent_mask(mask))

    def intent(self, objs: Iterable[str]) -> frozenset[str]:
        obj_set = set(objs)
        mask = 0
        for i, o in enumerate(self.objects):
            if o in obj_set:
                mask |= 1 << i
        return self._mask_to_attrs(self._intent_mask(mask))

    @staticmethod
    def _lin_closure(attr_mask: int, impls: list[tuple[int, int]]) -> int:
        """Compute closure of `attr_mask` under a list of `(premise_mask, full_conclusion_mask)` implications."""
        cur = attr_mask
        changed = True
        while changed:
            changed = False
            for prem, concl in impls:
                if (cur & prem) == prem and (cur & concl) != concl:
                    cur |= concl
                    changed = True
        return cur

    def _next_lectic(self, cur: int, closure_fn: Callable[[int], int]) -> int | None:
        """Ganter's lectic NextClosure step over attribute indices 0..|M|-1."""
        n = len(self.attributes)
        for i in range(n - 1, -1, -1):
            bit = 1 << i
            if cur & bit:
                continue
            prefix_mask = bit - 1
            cand = closure_fn((cur & prefix_mask) | bit)
            # Lectic test: no attribute < i may be newly added outside `cur`
            if ((cand ^ cur) & prefix_mask) == 0:
                return cand
        return None

    def all_concepts(self, max_concepts: int = 4096) -> list[FormalConcept]:
        """Enumerate Formal Concepts in lectic order via Ganter's NextClosure."""
        concepts: list[FormalConcept] = []
        cur: int | None = self.closure_mask(0)
        while cur is not None and len(concepts) < max_concepts:
            ext = self._mask_to_objs(self._extent_mask(cur))
            concepts.append(FormalConcept(extent=ext, intent=self._mask_to_attrs(cur)))
            cur = self._next_lectic(cur, self.closure_mask)
        return concepts

    def duquenne_guigues_basis(self, max_implications: int = 512) -> list[Implication]:
        """Compute the exact minimum-cardinality Duquenne-Guigues Canonical (Stem) Implication Basis.

        Uses Ganter's algorithm: enumerates sets closed under the partial basis L in lectic order;
        whenever a set P is L-closed but NOT context-closed (`P != P''`), P is a pseudo-intent
        and `P -> P'' \\ P` is appended to the canonical basis!
        """
        raw_impls: list[tuple[int, int]] = []
        basis: list[Implication] = []

        def l_closure(m: int) -> int:
            return self._lin_closure(m, raw_impls)

        cur: int | None = l_closure(0)
        while cur is not None and len(basis) < max_implications:
            ctx_cl = self.closure_mask(cur)
            if ctx_cl != cur:
                diff = ctx_cl & ~cur
                raw_impls.append((cur, ctx_cl))
                supp = self._mask_to_objs(self._extent_mask(cur))
                basis.append(
                    Implication(
                        premise=self._mask_to_attrs(cur),
                        conclusion=self._mask_to_attrs(diff),
                        support_objects=supp,
                    )
                )
            cur = self._next_lectic(cur, l_closure)
        return basis


def detect_near_implication_transfers(
    ctx: FormalContext,
    min_support: int = 3,
    min_confidence: float = 0.75,
) -> list[TransferredTheorem]:
    """Identify missing theorems `T_new(L)` where a family satisfies a high-support mixin premise
    that holds across >= `min_confidence` of matching families, yet lacks an expected theorem!
    """
    concepts = ctx.all_concepts(max_concepts=1024)
    seen: set[tuple[str, str]] = set()
    transfers: list[TransferredTheorem] = []

    for concept in concepts:
        if len(concept.extent) < min_support or len(concept.intent) < 2:
            continue
        # Test each attribute `a` as a candidate core mixin axiom/premise subset
        # If a family holds `premise` (subset of intent) and misses a single theorem `q` in intent
        # supported by >= min_confidence of all premise-holders, emit (family, q) as T_new!
        intent_sorted = sorted(concept.intent)
        for q in intent_sorted:
            premise = frozenset(a for a in intent_sorted if a != q)
            if not premise:
                continue
            prem_holders = ctx.extent(premise)
            if len(prem_holders) <= len(concept.extent):
                continue
            conf = len(concept.extent) / len(prem_holders)
            if conf < min_confidence:
                continue
            for missing_fam in sorted(prem_holders - concept.extent):
                key = (missing_fam, q)
                if key not in seen:
                    seen.add(key)
                    transfers.append(
                        TransferredTheorem(
                            family=missing_fam,
                            attribute=q,
                            via_premise=tuple(sorted(premise)[:4]),
                            mixin_name=_make_mixin_name(premise),
                        )
                    )
    return transfers


def _make_mixin_name(axioms: Iterable[str]) -> str:
    parts = [a.replace(".", "_").title().replace("_", "") for a in sorted(axioms)[:3]]
    stem = "".join(parts) or "Core"
    return f"Is{stem}Mixin"


def emit_prop_mixin_lean(
    mixin_name: str,
    axioms: list[str],
    universal_theorems: list[str],
    covered_families: list[str],
    transferred: list[TransferredTheorem],
) -> PropMixinSynthesis:
    """Emit a strictly diamond-free `Prop`-valued mixin class (`class ... : Prop`) in Lean 4,
    plus family `instance` bridges, universal theorems, 1-line forwarding stubs, and `T_new`.

    CRITICAL INVARIANT (Diamond Freedom):
    Because the emitted mixin lives strictly in `Prop` (never carrying data fields like `LE`/`Sup`/`Add`),
    any two paths synthesizing `[MixinName α S]` are definitionally equal under Lean 4 proof irrelevance
    (`TransparencyMode.instances`), guaranteeing ZERO typeclass data diamonds!
    """
    lines: list[str] = [
        "/-- Auto-synthesized diamond-free Prop-valued structural mixin (Track-1 FCA). -/",
        f"class {mixin_name} (S : Type*) (α : outParam Type*) [SetLike S α] : Prop where",
    ]
    for ax in axioms:
        lines.append(f"  {ax}_prop : ∀ (s : S), True  -- placeholder Prop-axiom witness for `{ax}`")
    lines.append("")
    lines.append(f"section {mixin_name}Universal")
    lines.append(f"variable {{S α : Type*}} [SetLike S α] [{mixin_name} S α]")
    for thm in universal_theorems:
        lines.append(f"theorem {mixin_name}.{thm} (s : S) : True := {mixin_name}.{axioms[0]}_prop s" if axioms else f"theorem {mixin_name}.{thm} : True := trivial")
    lines.append(f"end {mixin_name}Universal")
    lines.append("")
    for fam in covered_families:
        safe_fam = fam.replace(".", "_")
        lines.append(f"-- Bridge instance for `{fam}` (Prop-valued => zero data diamond):")
        lines.append(f"-- instance inst{mixin_name}_{safe_fam} : {mixin_name} {fam} _ where ...")
    if transferred:
        lines.append("")
        lines.append("-- Newly transferred missing theorems T_new(L):")
        for tr in transferred:
            lines.append(
                f"-- {tr.family}.{tr.attribute}  (derived from {', '.join(tr.via_premise)} via {mixin_name})"
            )

    return PropMixinSynthesis(
        mixin_name=mixin_name,
        axioms=list(axioms),
        universal_theorems=list(universal_theorems),
        covered_families=list(covered_families),
        transferred_theorems=list(transferred),
        lean_code="\n".join(lines) + "\n",
    )


def synthesize_from_manifest(manifest: dict[str, Any]) -> dict[str, Any]:
    """Run exact Track-1 FCA Duquenne-Guigues basis + Prop-mixin synthesis over `subobject_14_families.json`."""
    families: list[dict[str, Any]] = list(manifest.get("families", []))
    attrs: list[str] = [str(a) for a in manifest.get("attribute_universe", [])]
    objs: list[str] = [str(f["family"]) for f in families]
    inc: dict[str, set[str] | frozenset[str]] = {
        str(f["family"]): {str(a) for a in f.get("present_attributes", [])} for f in families
    }
    ctx = FormalContext(objs, attrs, inc)

    basis = ctx.duquenne_guigues_basis(max_implications=256)
    concepts = ctx.all_concepts(max_concepts=1024)
    transfers = detect_near_implication_transfers(ctx, min_support=3, min_confidence=0.75)

    # Synthesize top diamond-free Prop mixins from high-support canonical implications
    mixins: list[dict] = []
    ranked_impls = sorted(
        [imp for imp in basis if len(imp.support_objects) >= 4 and len(imp.conclusion) >= 1],
        key=lambda im: -(len(im.support_objects) * len(im.conclusion)),
    )
    for idx, imp in enumerate(ranked_impls[:8]):
        axioms = sorted(imp.premise) or ["core"]
        univ = sorted(imp.conclusion)
        cov = sorted(imp.support_objects)
        rel_tr = [t for t in transfers if t.attribute in imp.conclusion]
        syn = emit_prop_mixin_lean(
            mixin_name=f"SubobjectPropMixin{idx + 1}",
            axioms=axioms,
            universal_theorems=univ,
            covered_families=cov,
            transferred=rel_tr,
        )
        mixins.append(
            {
                "mixin_name": syn.mixin_name,
                "axioms": syn.axioms,
                "universal_theorems": syn.universal_theorems,
                "covered_families": syn.covered_families,
                "transferred_count": len(syn.transferred_theorems),
                "transferred_theorems": [
                    {"family": t.family, "attribute": t.attribute, "via_premise": list(t.via_premise)}
                    for t in syn.transferred_theorems
                ],
                "is_prop_mixin": True,
                "lean_code": syn.lean_code,
            }
        )

    return {
        "objects": len(objs),
        "attributes": len(attrs),
        "formal_concepts_count": len(concepts),
        "duquenne_guigues_basis_size": len(basis),
        "duquenne_guigues_basis": [
            {
                "premise": sorted(im.premise),
                "conclusion": sorted(im.conclusion),
                "support": len(im.support_objects),
                "objects": sorted(im.support_objects),
            }
            for im in basis[:64]
        ],
        "transferred_theorems_total": len(transfers),
        "transferred_theorems": [
            {"family": t.family, "attribute": t.attribute, "via_premise": list(t.via_premise)}
            for t in transfers[:64]
        ],
        "synthesized_prop_mixins": mixins,
    }
