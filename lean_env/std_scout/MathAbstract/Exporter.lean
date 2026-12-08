import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import MathAbstract.Sexp

namespace MathAbstract.Exporter

open Lean Meta MathAbstract

/-- Map from projection function name -> (childClass, parentClass). -/
abbrev ProjMap := Std.HashMap Name (Name × Name)

/-- Per-declaration state for `(C1)` cert leaves, `(C2)` shared-instance identities, and bounded DAG expansion budget. -/
structure CanonState where
  instMap    : Std.HashMap Expr String := {}
  nextInstId : Nat := 0
  certLeaves : Array CertLeaf := #[]
  nextCertId : Nat := 0
  nodeBudget : Nat := 2500
  deriving Inhabited

abbrev CanonM := StateRefT CanonState MetaM

/-- Recognize decision-procedure certificate heads per `contracts/ir_schema.md` & brief `(C1)`. -/
def certFamily? (n : Name) : Option String :=
  let s := n.toString
  if s.startsWith "Lean.Grind." then some "grind"
  else if s.startsWith "Int.Linear." then some "int_linear"
  else if s.startsWith "Lean.Omega." then some "omega"
  else if s.startsWith "Mathlib.Tactic.Ring." then some "ring"
  else if s.startsWith "Mathlib.Tactic.Linarith." then some "linarith"
  else if s.startsWith "Mathlib.Tactic.Abel." then some "abel"
  else if s.startsWith "Mathlib.Tactic.Polyrith." then some "polyrith"
  else if s.startsWith "Mathlib.Tactic.Positivity." then some "positivity"
  else if s.startsWith "Mathlib.Tactic.FunProp." then some "fun_prop"
  else if s.startsWith "Mathlib.Tactic.GCongr." then some "gcongr"
  else if s.startsWith "Aesop." then some "aesop"
  else none

/-- Compute exact raw DAG node count and raw tree node count in O(|DAG|) via bounded memoized DP. -/
partial def computeRawDagTreeStats (root : Expr) (maxDepth : Nat := 200) : (Nat × Nat) :=
  let rec go (e : Expr) (depth : Nat) (memo : Std.HashMap Expr Nat) : (Nat × Std.HashMap Expr Nat) :=
    if depth == 0 then (1, memo)
    else
      match memo[e]? with
      | some v => (v, memo)
      | none =>
        let (sz, memo') :=
          match e with
          | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => (1, memo)
          | .app f a =>
            let (sf, m1) := go f (depth - 1) memo
            let (sa, m2) := go a (depth - 1) m1
            (min 1000000000 (1 + sf + sa), m2)
          | .lam _ d b _ =>
            let (sd, m1) := go d (depth - 1) memo
            let (sb, m2) := go b (depth - 1) m1
            (min 1000000000 (1 + sd + sb), m2)
          | .forallE _ d b _ =>
            let (sd, m1) := go d (depth - 1) memo
            let (sb, m2) := go b (depth - 1) m1
            (min 1000000000 (1 + sd + sb), m2)
          | .letE _ t v b _ =>
            let (st, m1) := go t (depth - 1) memo
            let (sv, m2) := go v (depth - 1) m1
            let (sb, m3) := go b (depth - 1) m2
            (min 1000000000 (1 + st + sv + sb), m3)
          | .mdata _ b =>
            let (sb, m1) := go b (depth - 1) memo
            (min 1000000000 (1 + sb), m1)
          | .proj _ _ b =>
            let (sb, m1) := go b (depth - 1) memo
            (min 1000000000 (1 + sb), m1)
        (sz, memo'.insert e sz)
  let (treeSz, memo) := go root maxDepth {}
  (memo.size, treeSz)

/-- Collect all referenced constant names in an `Expr` (deduplicated, sorted, stack-bounded). -/
partial def collectExprConsts (root : Expr) (maxDepth : Nat := 200) : Array String :=
  let rec go (e : Expr) (depth : Nat) (seenExpr : Std.HashSet Expr) (consts : Std.HashSet String)
      : (Std.HashSet Expr × Std.HashSet String) :=
    if depth == 0 || seenExpr.contains e then (seenExpr, consts)
    else
      let seenExpr := seenExpr.insert e
      match e with
      | .const n _ => (seenExpr, consts.insert n.toString)
      | .app f a =>
        let (se1, c1) := go f (depth - 1) seenExpr consts
        go a (depth - 1) se1 c1
      | .lam _ d b _ | .forallE _ d b _ =>
        let (se1, c1) := go d (depth - 1) seenExpr consts
        go b (depth - 1) se1 c1
      | .letE _ t v b _ =>
        let (se1, c1) := go t (depth - 1) seenExpr consts
        let (se2, c2) := go v (depth - 1) se1 c1
        go b (depth - 1) se2 c2
      | .mdata _ b | .proj _ _ b => go b (depth - 1) seenExpr consts
      | _ => (seenExpr, consts)
  let (_, cset) := go root maxDepth {} {}
  cset.toArray.qsort (· < ·)

/-- Convert raw Lean `Expr` to S-expr (minimal normalization; bounded depth for `stmt_raw_sexp`). -/
partial def exprToRawSexp (e : Expr) (fvarMap : Std.HashMap FVarId String := {}) (depth : Nat := 0) (maxDepth : Nat := 64) : Sexp :=
  if depth >= maxDepth then Sexp.mkConst "TRUNCATED" ""
  else
    match e with
    | .bvar idx => Sexp.mkBVar idx
    | .fvar id =>
      match fvarMap[id]? with
      | some s => Sexp.mkSlot s
      | none => Sexp.mkSlot s!"fv_{id.name}"
    | .mvar id => Sexp.mkSlot s!"?m_{id.name}"
    | .sort lvl => Sexp.mkSort (Sexp.levelToSexp lvl)
    | .const n lvls => Sexp.mkConst n.toString (Sexp.levelsToCsv lvls)
    | .lit (.natVal k) => Sexp.mkLit (toString k)
    | .lit (.strVal s) => Sexp.mkLit s
    | .app f a => Sexp.mkApp (exprToRawSexp f fvarMap (depth + 1) maxDepth) (exprToRawSexp a fvarMap (depth + 1) maxDepth)
    | .lam _ d b _ =>
      let slot := s!"l{depth}"
      Sexp.mkLam slot (exprToRawSexp d fvarMap (depth + 1) maxDepth) (exprToRawSexp b fvarMap (depth + 1) maxDepth)
    | .forallE _ d b _ =>
      let slot := s!"a{depth}"
      Sexp.mkForall slot (exprToRawSexp d fvarMap (depth + 1) maxDepth) (exprToRawSexp b fvarMap (depth + 1) maxDepth)
    | .letE _ t v b _ =>
      let slot := s!"z{depth}"
      Sexp.mkLet slot (exprToRawSexp t fvarMap (depth + 1) maxDepth) (exprToRawSexp v fvarMap (depth + 1) maxDepth) (exprToRawSexp b fvarMap (depth + 1) maxDepth)
    | .mdata _ b => exprToRawSexp b fvarMap depth maxDepth
    | .proj structName idx b =>
      Sexp.mkApp (Sexp.mkConst s!"{structName}.proj_{idx}" "") (exprToRawSexp b fvarMap (depth + 1) maxDepth)

/-- Unwrap parent-class projection chains to recover the canonical root instance expression for `(C2)`. -/
partial def unwrapInstRoot (projMap : ProjMap) (e : Expr) (fuel : Nat := 16) : Expr :=
  if fuel == 0 then e
  else
    let e := e.consumeMData
    match e with
    | .proj structName _ inner =>
      -- Structure projection of a parent subobject instance
      if projMap.values.any (fun (child, _) => child == structName) then
        unwrapInstRoot projMap inner (fuel - 1)
      else e
    | .app .. =>
      match e.getAppFn with
      | .const fnName _ =>
        if projMap.contains fnName then
          let args := e.getAppArgs
          if h : args.size > 0 then
            unwrapInstRoot projMap args[args.size - 1] (fuel - 1)
          else e
        else e
      | _ => e
    | _ => e

/-- Allocate or reuse deterministic `shared_id` (`i0`, `i1`, ...) for a canonical root instance expression. -/
def getOrAllocSharedId (projMap : ProjMap) (instExpr : Expr) : CanonM String := do
  let root := unwrapInstRoot projMap instExpr
  let st ← get
  match st.instMap[root]? with
  | some sid => return sid
  | none =>
    let sid := s!"i{st.nextInstId}"
    set { st with instMap := st.instMap.insert root sid, nextInstId := st.nextInstId + 1 }
    return sid

def isProofAuxName (n : Name) : Bool :=
  (n.toString.splitOn "._proof_").length > 1

def isWrapperConst (n : Name) : Bool :=
  n == ``id || n == ``autoParam || n == ``optParam || n == ``outParam || n == ``semiOutParam

/-- Shared `(C1) + (C2) + (C3) + (C4)` canonicalization pass in `MetaM` (depth & node-budget bounded). -/
partial def canonExprToSexp
    (env : Environment)
    (projMap : ProjMap)
    (e : Expr)
    (fvarMap : Std.HashMap FVarId String)
    (slotIdx : Nat)
    (inlineFuel : Nat := 3)
    (inTypePos : Bool := false)
    (maxDepth : Nat := 64) : CanonM Sexp := do
  if maxDepth == 0 then
    return Sexp.mkConst "TRUNCATED" ""
  let stBudget ← get
  if stBudget.nodeBudget == 0 then
    return Sexp.mkConst "TRUNCATED" ""
  set { stBudget with nodeBudget := stBudget.nodeBudget - 1 }
  -- (C4) strip MData & headBeta
  let e := e.consumeMData.headBeta

  -- (C1) Inline module-private `._proof_*` helpers
  if !inTypePos && inlineFuel > 0 then
    match e.getAppFn with
    | .const fnName lvls =>
      if isProofAuxName fnName then
        if let some ci := env.find? fnName then
          if let some body := ci.value? (allowOpaque := true) then
            let instBody := body.instantiateLevelParams ci.levelParams lvls
            let applied := mkAppN instBody e.getAppArgs
            return (← canonExprToSexp env projMap applied fvarMap slotIdx (inlineFuel - 1) inTypePos (maxDepth - 1))
    | _ => pure ()

  -- (C1) Seal decision-procedure certificates into `(cert <family> <prop_sexp>)`
  if !inTypePos then
    match e.getAppFn with
    | .const fnName _ =>
      if let some fam := certFamily? fnName then
        let propTy ← try Meta.inferType e catch _ => pure (mkConst ``True)
        let propSexp ← canonExprToSexp env projMap propTy fvarMap slotIdx 0 true (maxDepth - 1)
        let st ← get
        let cid := s!"cert{st.nextCertId}"
        let leaf : CertLeaf := { id := cid, tacticFamily := fam, propSexp := propSexp.render }
        set { st with certLeaves := st.certLeaves.push leaf, nextCertId := st.nextCertId + 1 }
        return Sexp.mkCert fam propSexp
    | _ => pure ()

  -- (C2) Shared-instance-preserving typeclass erasure `(inst <ClassHead> <shared_id>)`
  if !inTypePos then
    let instCls? : Option Name ← try
      let ty ← Meta.inferType e
      match ty.getAppFn.constName? with
      | some c => if Lean.isClass env c then pure (some c) else pure none
      | none => pure none
    catch _ => pure none
    if let some clsName := instCls? then
      let sid ← getOrAllocSharedId projMap e
      return Sexp.mkInst clsName.toString sid

  match e with
  | .bvar idx => return Sexp.mkBVar idx
  | .fvar id =>
    match fvarMap[id]? with
    | some s => return Sexp.mkSlot s
    | none => return Sexp.mkSlot s!"fv_{id.name}"
  | .mvar id => return Sexp.mkSlot s!"?m_{id.name}"
  | .sort lvl => return Sexp.mkSort (Sexp.levelToSexp lvl)
  | .const n lvls => return Sexp.mkConst n.toString (Sexp.levelsToCsv lvls)
  | .lit (.natVal k) => return Sexp.mkLit (toString k)
  | .lit (.strVal s) => return Sexp.mkLit s
  | .mdata _ b => canonExprToSexp env projMap b fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
  | .proj structName idx b =>
    let bs ← canonExprToSexp env projMap b fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
    return Sexp.mkApp (Sexp.mkConst s!"{structName}.proj_{idx}" "") bs
  | .lam n d b bi =>
    let sName := s!"s{slotIdx}"
    let ds ← canonExprToSexp env projMap d fvarMap slotIdx 0 true (maxDepth - 1)
    let bs ← Meta.withLocalDecl n bi d fun fv => do
      let b' := b.instantiate1 fv
      canonExprToSexp env projMap b' (fvarMap.insert fv.fvarId! sName) (slotIdx + 1) inlineFuel inTypePos (maxDepth - 1)
    return Sexp.mkLam sName ds bs
  | .forallE n d b bi =>
    let sName := s!"s{slotIdx}"
    let ds ← canonExprToSexp env projMap d fvarMap slotIdx 0 true (maxDepth - 1)
    let bs ← Meta.withLocalDecl n bi d fun fv => do
      let b' := b.instantiate1 fv
      canonExprToSexp env projMap b' (fvarMap.insert fv.fvarId! sName) (slotIdx + 1) 0 true (maxDepth - 1)
    return Sexp.mkForall sName ds bs
  | .letE n t v b _ =>
    let sName := s!"s{slotIdx}"
    let ts ← canonExprToSexp env projMap t fvarMap slotIdx 0 true (maxDepth - 1)
    let vs ← canonExprToSexp env projMap v fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
    let bs ← Meta.withLetDecl n t v fun fv => do
      let b' := b.instantiate1 fv
      canonExprToSexp env projMap b' (fvarMap.insert fv.fvarId! sName) (slotIdx + 1) inlineFuel inTypePos (maxDepth - 1)
    return Sexp.mkLet sName ts vs bs
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    -- (C4) Unfold trivial wrappers, normalize OfNat, normalize GE.ge -> LE.le and GT.gt -> LT.lt
    match fn with
    | .const fnName lvls =>
      -- @id α x => x
      if fnName == ``id && args.size >= 2 then
        let rest := mkAppN args[1]! (args.extract 2 args.size)
        return (← canonExprToSexp env projMap rest fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1))
      -- @autoParam α _ / @optParam α _ / @outParam α => α
      if (fnName == ``autoParam || fnName == ``optParam) && args.size == 2 then
        return (← canonExprToSexp env projMap args[0]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1))
      if (fnName == ``outParam || fnName == ``semiOutParam) && args.size == 1 then
        return (← canonExprToSexp env projMap args[0]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1))
      -- @OfNat.ofNat α n inst => (lit n)
      if fnName == ``OfNat.ofNat && args.size == 3 then
        match args[1]! with
        | .lit (.natVal k) => return Sexp.mkLit (toString k)
        | _ => pure ()
      -- (C4) Normalize GE.ge α inst a b -> LE.le α inst b a
      if fnName == ``GE.ge && args.size == 4 then
        let fnS := Sexp.mkConst "LE.le" (Sexp.levelsToCsv lvls)
        let a0 ← canonExprToSexp env projMap args[0]! fvarMap slotIdx 0 true (maxDepth - 1)
        let a1 ← canonExprToSexp env projMap args[1]! fvarMap slotIdx 0 false (maxDepth - 1)
        let a2 ← canonExprToSexp env projMap args[3]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        let a3 ← canonExprToSexp env projMap args[2]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        return Sexp.mkAppN fnS #[a0, a1, a2, a3]
      -- (C4) Normalize GT.gt α inst a b -> LT.lt α inst b a
      if fnName == ``GT.gt && args.size == 4 then
        let fnS := Sexp.mkConst "LT.lt" (Sexp.levelsToCsv lvls)
        let a0 ← canonExprToSexp env projMap args[0]! fvarMap slotIdx 0 true (maxDepth - 1)
        let a1 ← canonExprToSexp env projMap args[1]! fvarMap slotIdx 0 false (maxDepth - 1)
        let a2 ← canonExprToSexp env projMap args[3]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        let a3 ← canonExprToSexp env projMap args[2]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        return Sexp.mkAppN fnS #[a0, a1, a2, a3]
      -- Functor-stratified duality wrappers (R0) for OrderDual / MulOpposite
      if (fnName.toString == "OrderDual.toDual" || fnName.toString == "OrderDual.ofDual") && args.size >= 2 then
        let inner ← canonExprToSexp env projMap args[args.size - 1]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        return Sexp.mkDual inner
      if (fnName.toString == "MulOpposite.op" || fnName.toString == "MulOpposite.unop") && args.size >= 2 then
        let inner ← canonExprToSexp env projMap args[args.size - 1]! fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        return Sexp.mkOp inner
    | _ => pure ()

    -- Determine whether parent application is Type-valued (for (C3) Prop-irrelevance quotienting)
    let parentIsProp ← try
      Meta.isProof e
    catch _ => pure true

    let fnS ← canonExprToSexp env projMap fn fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
    let mut acc := fnS
    for arg in args do
      let argIsProof ← if !parentIsProp && !inTypePos then
        try Meta.isProof arg catch _ => pure false
      else
        pure false
      if argIsProof then
        -- (C3) Cost-weighted Prop-irrelevance quotienting inside Type-valued terms
        let propTy ← try Meta.inferType arg catch _ => pure (mkConst ``True)
        let propSexp ← canonExprToSexp env projMap propTy fvarMap slotIdx 0 true (maxDepth - 1)
        let (dagCnt, _) := computeRawDagTreeStats arg
        let cutBits := max 1 (dagCnt * 4)
        acc := Sexp.mkApp acc (Sexp.mkIrrel propSexp cutBits)
      else
        let argS ← canonExprToSexp env projMap arg fvarMap slotIdx inlineFuel inTypePos (maxDepth - 1)
        acc := Sexp.mkApp acc argS
    return acc

-- ============================================================================
-- (C1.5) Tactic-Boilerplate Collapse (`Sexp -> Sexp`)
-- ============================================================================

/-- Unroll curried `(app (app f a1) a2)` spine into `(head, args)`. -/
partial def unrollAppSexp (s : Sexp) : (Sexp × Array Sexp) :=
  let rec go (e : Sexp) (revArgs : Array Sexp) : (Sexp × Array Sexp) :=
    match e with
    | .list #[.atom "app", fn, arg] => go fn (revArgs.push arg)
    | other => (other, revArgs.reverse)
  go s #[]

def headConstName? : Sexp → Option String
  | .list #[.atom "const", .atom nm, _] => some nm
  | .list #[.atom "const", .atom nm] => some nm
  | _ => none

def isTrivialIdentityConst (nm : String) : Bool :=
  nm == "Eq.refl" || nm == "eq_self" || nm == "iff_self" || nm == "Iff.refl" ||
  nm == "Iff.rfl" || nm == "rfl" || nm == "True.intro" || nm == "implies_true" ||
  nm == "true_implies" || nm == "and_self" || nm == "or_self" || nm == "id" ||
  nm == "propext"

def isBoilerplateHead (nm : String) : Bool :=
  nm == "of_eq_true" || nm == "eq_true" || nm == "eq_false" ||
  nm == "Eq.trans" || nm == "Eq.mpr" || nm == "Eq.mp" ||
  nm == "congrArg" || nm == "congrFun" || nm == "congrFun'" || nm == "congr" ||
  nm == "Eq.ndrec" || nm == "Eq.rec" || nm == "id" ||
  nm == "eq_self" || nm == "iff_self" || nm == "propext" ||
  nm == "Iff.mpr" || nm == "Iff.mp" || nm == "Iff.trans"

/-- Extract semantic proof steps from a boilerplate elaboration chain (strictly fuel-bounded). -/
partial def extractEqChainSteps (s : Sexp) (fuel : Nat := 64) : Array Sexp :=
  if fuel == 0 then #[s]
  else
    match s with
    | .list xs =>
      if xs.size >= 1 && xs[0]! == .atom "eq_chain" then
        xs.extract 1 xs.size
      else
        let (hd, args) := unrollAppSexp s
        match headConstName? hd with
        | some "of_eq_true" =>
          if args.size >= 2 then extractEqChainSteps args[args.size - 1]! (fuel - 1) else #[s]
        | some "eq_true" =>
          if args.size >= 2 then extractEqChainSteps args[args.size - 1]! (fuel - 1) else #[s]
        | some "eq_false" =>
          if args.size >= 2 then extractEqChainSteps args[args.size - 1]! (fuel - 1) else #[s]
        | some "id" =>
          if args.size >= 2 then extractEqChainSteps args[args.size - 1]! (fuel - 1) else #[s]
        | some "Eq.trans" =>
          if args.size >= 2 then
            extractEqChainSteps args[args.size - 2]! (fuel - 1) ++ extractEqChainSteps args[args.size - 1]! (fuel - 1)
          else #[s]
        | some "Iff.trans" =>
          if args.size >= 2 then
            extractEqChainSteps args[args.size - 2]! (fuel - 1) ++ extractEqChainSteps args[args.size - 1]! (fuel - 1)
          else #[s]
        | some "Eq.mpr" | some "Eq.mp" | some "Iff.mpr" | some "Iff.mp" =>
          if args.size >= 2 then
            extractEqChainSteps args[args.size - 2]! (fuel - 1) ++ extractEqChainSteps args[args.size - 1]! (fuel - 1)
          else #[s]
        | some "Eq.ndrec" | some "Eq.rec" =>
          if args.size >= 6 then
            extractEqChainSteps args[5]! (fuel - 1) ++ extractEqChainSteps args[3]! (fuel - 1)
          else if args.size >= 2 then
            extractEqChainSteps args[args.size - 1]! (fuel - 1)
          else #[s]
        | some "congrArg" =>
          if args.size >= 2 then extractEqChainSteps args[args.size - 1]! (fuel - 1) else #[s]
        | some "congrFun" | some "congrFun'" =>
          if args.size >= 2 then extractEqChainSteps args[args.size - 2]! (fuel - 1) else #[s]
        | some "congr" =>
          if args.size >= 2 then
            extractEqChainSteps args[args.size - 2]! (fuel - 1) ++ extractEqChainSteps args[args.size - 1]! (fuel - 1)
          else #[s]
        | some "propext" =>
          if args.size >= 1 then extractEqChainSteps args[args.size - 1]! (fuel - 1) else #[s]
        | some nm =>
          if isTrivialIdentityConst nm then #[] else #[s]
        | none => #[s]
    | _ => #[s]

/-- Deduplicate consecutive identical steps and drop trivial identity leaves. -/
def cleanChainSteps (steps : Array Sexp) : Array Sexp := Id.run do
  let mut out : Array Sexp := #[]
  for st in steps do
    let (hd, _) := unrollAppSexp st
    let drop := match headConstName? hd with
      | some nm => isTrivialIdentityConst nm
      | none => false
    if !drop then
      if out.isEmpty || out[out.size - 1]! != st then
        out := out.push st
  return out

/-- Full `(C1.5)` boilerplate-collapse pass over an S-expression (strictly terminating on partially-applied heads). -/
partial def collapseBoilerplate (s : Sexp) (fuel : Nat := 64) : Sexp :=
  if fuel == 0 then s
  else
    match s with
    | .atom _ => s
    | .list #[.atom "lam", slot, ty, body] =>
      Sexp.mkLam (match slot with | .atom a => a | _ => "s") ty (collapseBoilerplate body (fuel - 1))
    | .list #[.atom "let", slot, ty, val, body] =>
      Sexp.mkLet (match slot with | .atom a => a | _ => "s") ty (collapseBoilerplate val (fuel - 1)) (collapseBoilerplate body (fuel - 1))
    | .list #[.atom "forall", slot, ty, body] =>
      .list #[.atom "forall", slot, ty, body]
    | .list #[.atom "cert", _, _] | .list #[.atom "irrel", _, _]
    | .list #[.atom "inst", _, _] | .list #[.atom "const", _, _]
    | .list #[.atom "slot", _] | .list #[.atom "bvar", _]
    | .list #[.atom "lit", _] | .list #[.atom "sort", _] => s
    | .list _ =>
      let (hd, args) := unrollAppSexp s
      match headConstName? hd with
      | some nm =>
        if isBoilerplateHead nm && args.size >= 1 then
          let rawSteps := extractEqChainSteps s (fuel - 1)
          -- Guard against partially-applied boilerplate heads returning `#[s]` unchanged!
          if rawSteps.size == 1 && rawSteps[0]! == s then
            let newArgs := args.map fun a => collapseBoilerplate a (fuel - 1)
            Sexp.mkAppN hd newArgs
          else
            Id.run do
              let collapsedSteps := rawSteps.map fun st => collapseBoilerplate st (fuel - 1)
              let mut flat : Array Sexp := #[]
              for st in collapsedSteps do
                match st with
                | .list xs =>
                  if xs.size >= 1 && xs[0]! == .atom "eq_chain" then
                    flat := flat ++ xs.extract 1 xs.size
                  else
                    flat := flat.push st
                | _ => flat := flat.push st
              let cleaned := cleanChainSteps flat
              if cleaned.isEmpty then Sexp.mkConst "Eq.refl" ""
              else if cleaned.size == 1 then cleaned[0]!
              else Sexp.mkEqChain cleaned
        else
          let newArgs := args.map fun a => collapseBoilerplate a (fuel - 1)
          Sexp.mkAppN hd newArgs
      | none =>
        match s with
        | .list xs => .list (xs.map fun x => collapseBoilerplate x (fuel - 1))
        | _ => s

-- ============================================================================
-- (C0) Intra-Proof DAG-to-`let` Hoisting (Capture-Safe)
-- ============================================================================

/-- Collect free `(slot sK)` identifiers inside an S-expression. -/
partial def freeSlots (s : Sexp) (bound : Std.HashSet String := {}) : Std.HashSet String :=
  match s with
  | .atom _ => {}
  | .list #[.atom "slot", .atom nm] =>
    if bound.contains nm then {} else ({} : Std.HashSet String).insert nm
  | .list #[.atom "lam", .atom nm, ty, body]
  | .list #[.atom "forall", .atom nm, ty, body] =>
    let s1 := freeSlots ty bound
    let s2 := freeSlots body (bound.insert nm)
    s2.fold (init := s1) fun acc x => acc.insert x
  | .list #[.atom "let", .atom nm, ty, val, body] =>
    let s1 := freeSlots ty bound
    let s2 := freeSlots val bound
    let s3 := freeSlots body (bound.insert nm)
    let m := s2.fold (init := s1) fun acc x => acc.insert x
    s3.fold (init := m) fun acc x => acc.insert x
  | .list xs =>
    xs.foldl (init := {}) fun acc x =>
      (freeSlots x bound).fold (init := acc) fun a y => a.insert y

/-- Check if an S-expression is atomic/small and should not be let-hoisted. -/
def isHoistableCompound (s : Sexp) : Bool :=
  match s with
  | .atom _ => false
  | .list xs =>
    if xs.isEmpty then false
    else
      match xs[0]! with
      | .atom "const" | .atom "slot" | .atom "bvar" | .atom "lit"
      | .atom "sort" | .atom "inst" | .atom "lam" | .atom "let" | .atom "forall" => false
      | _ => Sexp.treeSize s >= 5

/-- Replace exact occurrences of `target` with `replacement` (capture-safe). -/
partial def replaceSexp (s target replacement : Sexp) : Sexp :=
  if s == target then replacement
  else
    match s with
    | .atom _ => s
    | .list xs => .list (xs.map fun x => replaceSexp x target replacement)

/-- `(C0)` Hoist shared compound sub-DAGs (occurrence >= 2, no inner-captured slots) into outer `let`s. -/
partial def hoistDagLets (root : Sexp) (outerSlots : Std.HashSet String) (maxHoists : Nat := 12) : Sexp := Id.run do
  -- Peel leading outer lambdas so hoisted lets sit directly inside the outer theorem binders
  let rec peelLams (e : Sexp) (lams : Array (String × Sexp)) (scope : Std.HashSet String)
      : (Array (String × Sexp) × Sexp × Std.HashSet String) :=
    match e with
    | .list #[.atom "lam", .atom nm, ty, body] =>
      peelLams body (lams.push (nm, ty)) (scope.insert nm)
    | _ => (lams, e, scope)
  let (lams, body0, scope) := peelLams root #[] outerSlots

  -- Count sub-expression frequencies in `body0` (only sub-exprs whose free slots ⊆ scope)
  let rec countSubs (e : Sexp) (innerBound : Std.HashSet String) (counts : Std.HashMap Sexp Nat)
      : Std.HashMap Sexp Nat :=
    let counts :=
      if isHoistableCompound e then
        let fs := freeSlots e {}
        let ok := fs.toArray.all fun s => !innerBound.contains s && scope.contains s
        if ok then
          counts.insert e ((counts[e]?.getD 0) + 1)
        else counts
      else counts
    match e with
    | .atom _ => counts
    | .list #[.atom "lam", .atom nm, ty, b]
    | .list #[.atom "forall", .atom nm, ty, b] =>
      let c1 := countSubs ty innerBound counts
      countSubs b (innerBound.insert nm) c1
    | .list #[.atom "let", .atom nm, ty, v, b] =>
      let c1 := countSubs ty innerBound counts
      let c2 := countSubs v innerBound c1
      countSubs b (innerBound.insert nm) c2
    | .list xs =>
      xs.foldl (fun acc x => countSubs x innerBound acc) counts

  let counts := countSubs body0 {} {}
  let mut cands : Array (Sexp × Nat × Nat) := #[]
  for (sub, cnt) in counts.toList do
    if cnt >= 2 then
      cands := cands.push (sub, cnt, Sexp.treeSize sub)
  -- Sort by descending savings `(cnt - 1) * treeSize`, then ascending treeSize for bottom-up safety
  cands := cands.qsort fun (_, c1, sz1) (_, c2, sz2) =>
    let s1 := (c1 - 1) * sz1
    let s2 := (c2 - 1) * sz2
    if s1 != s2 then s1 > s2 else sz1 < sz2
  let chosen := (cands.extract 0 (min maxHoists cands.size)).qsort fun (_, _, sz1) (_, _, sz2) => sz1 < sz2

  let mut curBody := body0
  let mut bindings : Array (String × Sexp) := #[]
  let mut idx := 0
  for (sub, _, _) in chosen do
    -- Re-apply earlier bindings inside `sub` as well
    let mut sub' := sub
    for (bName, bVal) in bindings do
      sub' := replaceSexp sub' bVal (Sexp.mkSlot bName)
    let bName := s!"d{idx}"
    let nextBody := replaceSexp curBody sub' (Sexp.mkSlot bName)
    if nextBody != curBody then
      bindings := bindings.push (bName, sub')
      curBody := nextBody
      idx := idx + 1

  -- Wrap hoisted lets around curBody (reverse order so d0 is outermost)
  let mut wrapped := curBody
  for i in [0:bindings.size] do
    let (bName, bVal) := bindings[bindings.size - 1 - i]!
    wrapped := Sexp.mkLet bName (Sexp.mkConst "Any" "") bVal wrapped
  -- Re-wrap peeled outer lambdas
  for i in [0:lams.size] do
    let (nm, ty) := lams[lams.size - 1 - i]!
    wrapped := Sexp.mkLam nm ty wrapped
  return wrapped

-- ============================================================================
-- Surface Tokenizer (for `surface_tokens_raw` and `surface_tokens_clean`)
-- ============================================================================

def countLexTokens (src : String) : Nat :=
  let (count, _) := src.foldl (init := (0, false)) fun (cnt, inWord) c =>
    if c.isAlphanum || c == '_' || c == '\'' || c == '.' then
      if !inWord then (cnt + 1, true) else (cnt, true)
    else
      if !c.isWhitespace then (cnt + 1, false) else (cnt, false)
  max 1 count

def estimateSurfaceTokens (sRaw sClean : Sexp) : (Nat × Nat) :=
  let rawT := countLexTokens sRaw.render
  let cleanT := min rawT (countLexTokens sClean.render)
  (rawT, max 1 cleanT)

-- ============================================================================
-- Class DAG & Projection Map Builder
-- ============================================================================

def buildClassDagAndProjMap (env : Environment) : (ClassDag × ProjMap) := Id.run do
  let mut classes : Array (String × ClassInfo) := #[]
  let mut projMap : ProjMap := {}
  let mut dualTwins : Array (String × String) := #[]
  let mut addTwins : Array (String × String) := #[]

  for (declName, _) in env.constants.map₁.toList do
    if Lean.isClass env declName then
      match Lean.getStructureInfo? env declName with
      | some info =>
        let mut parents : Array String := #[]
        let mut projs : Array (String × String) := #[]
        for p in info.parentInfo do
          parents := parents.push p.structName.toString
          projs := projs.push (p.structName.toString, p.projFn.toString)
          projMap := projMap.insert p.projFn (declName, p.structName)
        classes := classes.push (declName.toString, { parents, projections := projs })
      | none =>
        classes := classes.push (declName.toString, { parents := #[], projections := #[] })

  -- Also scan `map₂` (newly added decls, usually empty on pure importModules)
  for (declName, _) in env.constants.map₂.toList do
    if Lean.isClass env declName then
      match Lean.getStructureInfo? env declName with
      | some info =>
        let mut parents : Array String := #[]
        let mut projs : Array (String × String) := #[]
        for p in info.parentInfo do
          parents := parents.push p.structName.toString
          projs := projs.push (p.structName.toString, p.projFn.toString)
          projMap := projMap.insert p.projFn (declName, p.structName)
        classes := classes.push (declName.toString, { parents, projections := projs })
      | none => pure ()

  -- Detect OrderDual / Opposite twin declarations in environment
  let constSet := env.constants
  for (declName, ci) in constSet.map₁.toList do
    if isThmInfo ci then
      let s := declName.toString
      if let some base := stripSuffixStr s "_dual" then
        if env.contains base.toName then
          dualTwins := dualTwins.push (s, base)
      else if (s.splitOn "Opposite.").length > 1 then
        let alt := s.replace "Opposite." ""
        if alt != s && env.contains alt.toName then
          dualTwins := dualTwins.push (s, alt)

  let classesSorted := classes.qsort (fun a b => a.1 < b.1)
  let dualSorted := dualTwins.qsort (fun a b => a.1 < b.1)
  let addSorted := addTwins.qsort (fun a b => a.1 < b.1)
  return ({ classes := classesSorted, toDualTwins := dualSorted, toAdditiveTwins := addSorted }, projMap)

-- ============================================================================
-- Single Declaration Export Pipeline
-- ============================================================================

def binderInfoToStr : BinderInfo → String
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit   => "instImplicit"

def isSkippedAuxDecl (n : Name) : Bool :=
  if n.isInternalDetail then true
  else
    let s := n.toString
    (s.splitOn "._proof_").length > 1 ||
    (s.splitOn "._cstage").length > 1 ||
    (s.splitOn "._sunfold").length > 1 ||
    (s.splitOn "._closed").length > 1 ||
    (s.splitOn ".match_").length > 1 ||
    s.endsWith ".rec" || s.endsWith ".recOn" || s.endsWith ".casesOn" ||
    s.endsWith ".brecOn" || s.endsWith ".below" || s.endsWith ".noConfusion" ||
    s.endsWith ".noConfusionType" || s.endsWith ".ctorIdx" || s.endsWith ".inj" ||
    s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" || s.endsWith ".eq_1" ||
    s.endsWith ".eq_def"

def exportOneDecl
    (env : Environment)
    (projMap : ProjMap)
    (dualMap : Std.HashMap String String)
    (modName : Name)
    (declName : Name)
    (ci : ConstantInfo) : MetaM (Option ExportRecord) := do
  -- Export theorems (and Prop-valued defs) that have accessible proof terms
  let isThm := match ci with | .thmInfo _ => true | _ => false
  let isDef := match ci with | .defnInfo _ => true | _ => false
  if !isThm && !isDef then return none
  let isPropFlag ← try Meta.isProp ci.type catch _ => pure isThm
  if !isThm && !isPropFlag then return none
  let some val := ci.value? (allowOpaque := true) | return none

  let hb0 ← IO.getNumHeartbeats
  let (rawDagNodes, rawTreeNodes) := computeRawDagTreeStats val
  let usedConsts := collectExprConsts val
  let stmtRawSexp := (exprToRawSexp ci.type).render

  -- Run Track-1 telescope + proof canonicalization sharing the same CanonState
  let canonWork : CanonM (Array TelescopeEntry × Sexp × Sexp × Std.HashSet String) := do
    -- 1. Statement telescope & normalized statement
    let (tele, stmtNorm) ← Meta.forallTelescope ci.type fun (fvars : Array Expr) (body : Expr) => do
      let mut fvarMap : Std.HashMap FVarId String := {}
      let mut fvarList : Array (FVarId × String) := #[]
      let mut tele : Array TelescopeEntry := #[]
      for i in [0:fvars.size] do
        let fv : Expr := fvars[i]!
        let slot := s!"s{i}"
        let ldecl : LocalDecl ← fv.fvarId!.getDecl
        let isP ← try Meta.isProp ldecl.type catch _ => pure false
        let headC := ldecl.type.getAppFn.constName?
        let clsHead := match headC with
          | some c => if Lean.isClass env c then some c.toString else none
          | none => none
        let sid ← if clsHead.isSome then some <$> getOrAllocSharedId projMap fv else pure none
        let mut deps : Array String := #[]
        for (prevFv, prevSlot) in fvarList do
          if ldecl.type.containsFVar prevFv then
            deps := deps.push prevSlot
        let tySexp ← canonExprToSexp env projMap ldecl.type fvarMap i 0 true
        tele := tele.push {
          slot := slot,
          name := ldecl.userName.toString,
          binderInfo := binderInfoToStr ldecl.binderInfo,
          typeSexp := tySexp.render,
          isProp := isP,
          classHead := clsHead,
          sharedId := sid,
          deps := deps
        }
        fvarMap := fvarMap.insert fv.fvarId! slot
        fvarList := fvarList.push (fv.fvarId!, slot)
      let bodySexp ← canonExprToSexp env projMap body fvarMap fvars.size 0 true
      let mut wrapped := bodySexp
      for i in [0:tele.size] do
        let entry := tele[tele.size - 1 - i]!
        let tyS := match Sexp.parse entry.typeSexp with | .ok s => s | .error _ => Sexp.mkConst "Unknown" ""
        wrapped := Sexp.mkForall entry.slot tyS wrapped
      return (tele, wrapped)

    -- 2. Proof canonicalization (C1 + C2 + C3 + C4, before C1.5 and C0)
    let proofCore ← canonExprToSexp env projMap val {} 0 4 false
    let mut outerSlots : Std.HashSet String := {}
    for e in tele do
      outerSlots := outerSlots.insert e.slot
    return (tele, stmtNorm, proofCore, outerSlots)

  let ((telescope, stmtNormSexp, coreProofSexp, outerSlotSet), cState) ← canonWork.run {}

  -- Apply (C0) without (C1.5) -> proof_no_c15
  let noC15Sexp := hoistDagLets coreProofSexp outerSlotSet
  let noC15Dag := Sexp.dagSize noC15Sexp

  -- Apply (C1.5) then (C0) -> proof_c0_c4
  let collapsedCore := collapseBoilerplate coreProofSexp
  let c0c4Sexp := hoistDagLets collapsedCore outerSlotSet
  let c0c4Dag := Sexp.dagSize c0c4Sexp
  let collapsedNodes := if noC15Dag >= c0c4Dag then noC15Dag - c0c4Dag else 0

  let (surfRaw, surfClean) := estimateSurfaceTokens noC15Sexp c0c4Sexp
  let hb1 ← IO.getNumHeartbeats
  let hbDelta := max 1 (hb1 - hb0)

  let twinSrc := dualMap[declName.toString]?
  let rec_ : ExportRecord := {
    declName                  := declName.toString,
    module                    := modName.toString,
    kind                      := if isThm then "theorem" else "def",
    isProp                    := isPropFlag,
    isPrivate                 := Lean.isPrivateName declName,
    isToDualOrAdditiveTwin    := twinSrc.isSome,
    twinSource                := twinSrc,
    levelParams               := ci.levelParams.toArray.map (·.toString),
    typeTelescope             := telescope,
    stmtRawSexp               := stmtRawSexp,
    stmtNormSexp              := stmtNormSexp.render,
    proofRawDagNodes          := rawDagNodes,
    proofRawTreeNodes         := rawTreeNodes,
    proofC0C4Sexp             := c0c4Sexp.render,
    proofC0C4DagNodes         := c0c4Dag,
    proofNoC15Sexp            := noC15Sexp.render,
    proofNoC15DagNodes        := noC15Dag,
    boilerplateCollapsedNodes := collapsedNodes,
    certLeaves                := cState.certLeaves,
    usedConsts                := usedConsts,
    surfaceTokensRaw          := surfRaw,
    surfaceTokensClean        := surfClean,
    heartbeatsClean           := hbDelta,
    infoSpans                 := #[]
  }
  return some rec_

-- ============================================================================
-- CLI Argument Parsing & Main Entrypoint
-- ============================================================================

structure CliConfig where
  modulesFile    : String := ""
  outPath        : String := ""
  classDagOut    : String := ""
  maxDecls       : Option Nat := none
  includePrivate : Bool := false
  deriving Repr

def parseArgs (args : List String) : Except String CliConfig := do
  let mut cfg : CliConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--modules-file" :: v :: tl => cfg := { cfg with modulesFile := v }; rest := tl
    | "--out" :: v :: tl => cfg := { cfg with outPath := v }; rest := tl
    | "--class-dag-out" :: v :: tl => cfg := { cfg with classDagOut := v }; rest := tl
    | "--max-decls" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with maxDecls := some n }; rest := tl
      | none => throw s!"invalid --max-decls: {v}"
    | "--include-private" :: v :: tl =>
      cfg := { cfg with includePrivate := (v == "true" || v == "1") }; rest := tl
    | flag :: _ => throw s!"unknown or incomplete flag: {flag}"
    | [] => break
  if cfg.modulesFile.isEmpty then throw "missing required --modules-file"
  if cfg.outPath.isEmpty then throw "missing required --out"
  if cfg.classDagOut.isEmpty then throw "missing required --class-dag-out"
  return cfg

def ensureParentDir (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent

def runExporter
    (cfg : CliConfig)
    (extraTwinExtractor : Environment → (Array (String × String) × Array (String × String)) := fun _ => (#[], #[]))
    : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let rawLines ← IO.FS.lines cfg.modulesFile
  let mut modNames : Array Name := #[]
  for line in rawLines do
    let s := trimStr line
    if !s.isEmpty && !s.startsWith "#" then
      modNames := modNames.push s.toName
  if modNames.isEmpty then
    IO.eprintln "exporter error: no modules found in --modules-file"
    return 1

  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let imports : Array Import := modNames.map fun m => { module := m, importAll := true }
  let env0 ← Lean.importModules imports {} (loadExts := true) (level := .private)
  let env := env0.setExporting false

  -- Build and write class_dag.json (merging live Mathlib4 ToDual/ToAdditive extensions when available)
  let (baseClassDag, projMap) := buildClassDagAndProjMap env
  let (extraDual, extraAdd) := extraTwinExtractor env
  let dedupPairs (ps : Array (String × String)) : Array (String × String) := Id.run do
    let mut m : Std.HashMap String String := {}
    for (k, v) in ps do
      if k != v then m := m.insert k v
    return m.toArray.qsort (fun a b => a.1 < b.1)
  let classDag : ClassDag := {
    classes := baseClassDag.classes,
    toDualTwins := dedupPairs (baseClassDag.toDualTwins ++ extraDual),
    toAdditiveTwins := dedupPairs (baseClassDag.toAdditiveTwins ++ extraAdd)
  }
  ensureParentDir cfg.classDagOut
  IO.FS.writeFile cfg.classDagOut (toJson classDag).pretty

  let mut dualMap : Std.HashMap String String := {}
  for (twin, src) in classDag.toDualTwins do
    dualMap := dualMap.insert twin src
  for (twin, src) in classDag.toAdditiveTwins do
    dualMap := dualMap.insert twin src

  -- Index target modules by moduleIdx
  let targetSet : Std.HashSet Name := modNames.foldl (fun acc m => acc.insert m) {}
  let mut targetDecls : Array (Name × Name) := #[]
  for idx in [0:env.header.moduleNames.size] do
    let mName := env.header.moduleNames[idx]!
    if targetSet.contains mName then
      let mData := env.header.moduleData[idx]!
      for cName in mData.constNames do
        if !isSkippedAuxDecl cName then
          if cfg.includePrivate || !Lean.isPrivateName cName then
            targetDecls := targetDecls.push (mName, cName)

  ensureParentDir cfg.outPath
  let handle ← IO.FS.Handle.mk cfg.outPath .write

  let coreCtx : Core.Context := { fileName := "<mathabstract-exporter>", fileMap := default, maxHeartbeats := 0 }
  let coreState : Core.State := { env := env }

  let exportAction : MetaM (Nat × Nat × Nat × Nat × Nat) := do
    let mut exported : Nat := 0
    let mut sumRawDag : Nat := 0
    let mut sumNoC15Dag : Nat := 0
    let mut sumC0C4Dag : Nat := 0
    let mut sumCerts : Nat := 0
    for (mName, cName) in targetDecls do
      if let some lim := cfg.maxDecls then
        if exported >= lim then break
      if let some ci := env.find? cName then
        try
          if let some rec_ ← exportOneDecl env projMap dualMap mName cName ci then
            handle.putStrLn (toJson rec_).compress
            exported := exported + 1
            sumRawDag := sumRawDag + rec_.proofRawDagNodes
            sumNoC15Dag := sumNoC15Dag + rec_.proofNoC15DagNodes
            sumC0C4Dag := sumC0C4Dag + rec_.proofC0C4DagNodes
            sumCerts := sumCerts + rec_.certLeaves.size
        catch _ =>
          pure ()
    return (exported, sumRawDag, sumNoC15Dag, sumC0C4Dag, sumCerts)

  let ((exported, sumRawDag, sumNoC15Dag, sumC0C4Dag, sumCerts), _) ←
    (exportAction.run' {} {}).toIO coreCtx coreState
  handle.flush
  let elapsedMs := (← IO.monoMsNow) - t0
  let avgRaw := if exported > 0 then Float.ofNat sumRawDag / Float.ofNat exported else 0.0
  let avgNoC15 := if exported > 0 then Float.ofNat sumNoC15Dag / Float.ofNat exported else 0.0
  let avgC0C4 := if exported > 0 then Float.ofNat sumC0C4Dag / Float.ofNat exported else 0.0
  IO.println s!"[exporter] modules={modNames.size} exported={exported} classes={classDag.classes.size} dual_twins={classDag.toDualTwins.size} add_twins={classDag.toAdditiveTwins.size} certs={sumCerts} avg_raw_dag={avgRaw} avg_no_c15_dag={avgNoC15} avg_c0_c4_dag={avgC0C4} elapsed_ms={elapsedMs}"
  return 0

def cliMain (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"exporter usage error: {msg}"
    IO.eprintln "Usage: exporter --modules-file <path.txt> --out <export.jsonl> --class-dag-out <class_dag.json> [--max-decls N] [--include-private false]"
    return 2
  | .ok cfg =>
    runExporter cfg

end MathAbstract.Exporter
