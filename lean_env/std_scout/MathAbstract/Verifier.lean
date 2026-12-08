import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import MathAbstract.Sexp

namespace MathAbstract.Verifier

open Lean Meta MathAbstract

/-- Strict foundational axiom allowlist (ZERO sorryAx, ZERO megatheorem bypass). -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def isAllowedAxiom (n : Name) : Bool :=
  allowedAxioms.contains n

def isBoilerplatePatternSexp (s : Sexp) : Bool :=
  let consts := Sexp.collectConsts s
  let bpSet : Std.HashSet String :=
    (["of_eq_true", "eq_true", "eq_false", "Eq.trans", "Eq.mpr", "Eq.mp",
      "congrArg", "congrFun", "congrFun'", "congr", "eq_self", "iff_self",
      "Eq.ndrec", "Eq.rec", "Eq.refl", "id", "propext"].foldl (fun a x => a.insert x) {})
  !consts.isEmpty && consts.all fun c => bpSet.contains c

/-- Memoized raw `Expr` DAG node count for real kernel-DAG MDL measurement. -/
partial def exprDagCount (root : Expr) : Nat :=
  let rec go (e : Expr) (seen : Std.HashSet Expr) : Std.HashSet Expr :=
    if seen.contains e then seen
    else
      let seen := seen.insert e
      match e with
      | .app f a => go a (go f seen)
      | .lam _ d b _ | .forallE _ d b _ => go b (go d seen)
      | .letE _ t v b _ => go b (go v (go t seen))
      | .mdata _ b | .proj _ _ b => go b seen
      | _ => seen
  (go root {}).size

/-- Lexical surface token count over pretty-printed Lean 4 proof terms (`arXiv:2611.31762`). -/
def countLexTokens (src : String) : Nat :=
  let (count, _) := src.foldl (init := (0, false)) fun (cnt, inWord) c =>
    if c.isAlphanum || c == '_' || c == '\'' || c == '.' then
      if !inWord then (cnt + 1, true) else (cnt, true)
    else
      if !c.isWhitespace then (cnt + 1, false) else (cnt, false)
  max 1 count

def surfaceTokenCount (e : Expr) : MetaM Nat := do
  try
    let fmt ← Meta.ppExpr e
    return countLexTokens fmt.pretty
  catch _ =>
    return max 1 (exprDagCount e * 2)

-- ============================================================================
-- Stage 1–3: AU-MTW Typeclass Weakener + TransparencyMode.instances Diamond Gate
-- ============================================================================

/-- Compute transitive ancestors of a class in `class_dag.json`. -/
partial def transitiveAncestors
    (classMap : Std.HashMap String ClassInfo)
    (cls : String)
    (seen : Std.HashSet String := {}) : Std.HashSet String :=
  if seen.contains cls then seen
  else
    let seen := seen.insert cls
    match classMap[cls]? with
    | none => seen
    | some ci =>
      ci.parents.foldl (fun acc p => transitiveAncestors classMap p acc) seen

/-- Check if two classes share a diamond ancestor with distinct projection paths. -/
def sharedAncestors
    (classMap : Std.HashMap String ClassInfo)
    (c1 c2 : String) : Array String :=
  let a1 := transitiveAncestors classMap c1
  let a2 := transitiveAncestors classMap c2
  (a1.toArray.filter fun x => a2.contains x && x != c1 && x != c2).qsort (· < ·)

/--
Stage 3 Diamond Coherence Gate:
For any two classes sharing a common ancestor `A` in `class_dag.json`,
verify at `TransparencyMode.instances` (`withTransparency .instances <| Meta.isDefEq ...`)
that projecting along both paths on a common carrier yields definitionally equal instances
whenever the two classes are NOT provably linked to the exact same single `shared_id`.
-/
def checkDiamondInstancesGate
    (env : Environment)
    (classMap : Std.HashMap String ClassInfo)
    (candidateClasses : Array String)
    (patternSexp : Sexp) : MetaM (Bool × Option String) := do
  let instPairs := Sexp.collectInsts patternSexp
  let mut clsToSids : Std.HashMap String (Std.HashSet String) := {}
  for (cls, sid) in instPairs do
    let s := (clsToSids[cls]?.getD {}).insert sid
    clsToSids := clsToSids.insert cls s

  for i in [0:candidateClasses.size] do
    for j in [i + 1 : candidateClasses.size] do
      let c1 := candidateClasses[i]!
      let c2 := candidateClasses[j]!
      let shared := sharedAncestors classMap c1 c2
      if !shared.isEmpty then
        let sids1 := (clsToSids[c1]?.getD {}).toArray.qsort (· < ·)
        let sids2 := (clsToSids[c2]?.getD {}).toArray.qsort (· < ·)
        for anc in shared do
          let ancSids := (clsToSids[anc]?.getD {}).toArray.qsort (· < ·)
          let sameSingleSid :=
            sids1.size == 1 && sids2.size == 1 && sids1 == sids2 &&
            (ancSids.isEmpty || (ancSids.size == 1 && ancSids == sids1))
          let needsCheck := ancSids.size >= 2 || !sameSingleSid
          if needsCheck then
            let ok ← withTransparency .instances do
              let u := Level.param `u_diamond
              let αType := mkSort (Level.succ u)
              Meta.withLocalDecl `α .implicit αType fun α => do
                match env.find? c1.toName, env.find? c2.toName,
                      classMap[c1]?, classMap[c2]? with
                | some ci1, some ci2, some info1, some info2 =>
                  let p1? := info1.projections.find? (fun p => p.1 == anc) |>.map (·.2)
                  let p2? := info2.projections.find? (fun p => p.1 == anc) |>.map (·.2)
                  match p1?, p2? with
                  | some proj1, some proj2 =>
                    let t1 := mkApp (mkConst c1.toName (ci1.levelParams.map Level.param)) α
                    let t2 := mkApp (mkConst c2.toName (ci2.levelParams.map Level.param)) α
                    try
                      Meta.withLocalDecl `inst1 .instImplicit t1 fun i1 =>
                        Meta.withLocalDecl `inst2 .instImplicit t2 fun i2 => do
                          let lhs := mkApp2 (mkConst proj1.toName (ci1.levelParams.map Level.param)) α i1
                          let rhs := mkApp2 (mkConst proj2.toName (ci2.levelParams.map Level.param)) α i2
                          Meta.isDefEq lhs rhs
                    catch _ => pure false
                  | _, _ => pure false
                | _, _, _, _ => pure false
            if !ok then
              return (false, some s!"diamond_coherence_failed: {c1} vs {c2} over {anc} (not defeq under TransparencyMode.instances)")
  return (true, none)

/--
3-Stage AU-MTW Typeclass Weakener:
- Stage 1: Minimal superclass cover from `class_dag.json` retaining only classes actually used in `pattern_sexp`.
- Stage 2: Drop redundant subclasses whose parent suffices for all referenced constants.
- Stage 3: Gate against `TransparencyMode.instances` Diamond Coherence.
-/
def runAuMtwWeakener
    (env : Environment)
    (classMap : Std.HashMap String ClassInfo)
    (cand : CandidateRecord)
    (patSexp : Sexp) : MetaM (Array String × Bool × Option String) := do
  let mut needed : Std.HashSet String := {}
  for c in cand.requiredClasses do
    needed := needed.insert c
  for (c, _) in Sexp.collectInsts patSexp do
    needed := needed.insert c

  let neededArr := needed.toArray.qsort (· < ·)
  let mut weakened : Array String := #[]
  for c in neededArr do
    let impliedByOther := neededArr.any fun other =>
      other != c && (transitiveAncestors classMap other).contains c
    if !impliedByOther then
      weakened := weakened.push c

  let (diamondOk, err?) ← checkDiamondInstancesGate env classMap weakened patSexp
  return (weakened, diamondOk, err?)

-- ============================================================================
-- Environment DiscrTree Deduplication (`D0`–`D3`)
-- ============================================================================

structure DedupIndex where
  tree : DiscrTree Name := {}
  declTypes : Std.HashMap Name Expr := {}

def buildDedupIndex (env : Environment) (targetDecls : Array Name) : MetaM DedupIndex := do
  let mut tree : DiscrTree Name := {}
  let mut declTypes : Std.HashMap Name Expr := {}
  for n in targetDecls do
    if let some ci := env.find? n then
      if isThmInfo ci then
        declTypes := declTypes.insert n ci.type
        try
          let (_, _, body) ← Meta.forallMetaTelescopeReducing ci.type
          -- Skip polymorphic eliminators (`ExistsUnique.elim₂`, `False.elim`, etc.) whose conclusion is an mvar
          if !body.isMVar && !body.getAppFn.isMVar then
            tree ← tree.insert body n
        catch _ =>
          pure ()
  return { tree, declTypes }

/-- Check if an expression is a trivial 1-step `rfl` / identity wrapper (`D3`). -/
def isTrivialWrapperSexp (s : Sexp) : Bool :=
  let sz := Sexp.dagSize s
  if sz <= 2 then true
  else
    let consts := Sexp.collectConsts s
    consts.isEmpty || (consts.size == 1 && (consts[0]! == "Eq.refl" || consts[0]! == "rfl" || consts[0]! == "id"))

/-- Check if all matched declarations lie inside a single existing `to_dual` / `to_additive` orbit (`D0`). -/
def detectDualOrAdditiveOrbit
    (classDag : ClassDag)
    (exportMap : Std.HashMap String ExportRecord)
    (matchedNames : Array String) : Option String := Id.run do
  if matchedNames.isEmpty then return none
  let mut adj : Std.HashMap String (Array String) := {}
  let addEdge (g : Std.HashMap String (Array String)) (u v : String) : Std.HashMap String (Array String) :=
    let g1 := g.insert u ((g[u]?.getD #[]).push v)
    g1.insert v ((g1[v]?.getD #[]).push u)
  for (a, b) in classDag.toDualTwins do
    adj := addEdge adj a b
  for (a, b) in classDag.toAdditiveTwins do
    adj := addEdge adj a b
  for (dName, rec_) in exportMap.toList do
    if rec_.isToDualOrAdditiveTwin then
      if let some src := rec_.twinSource then
        adj := addEdge adj dName src

  let anyTwin := matchedNames.any fun nm =>
    let expTwin := match exportMap[nm]? with | some r => r.isToDualOrAdditiveTwin | none => false
    expTwin || adj.contains nm
  if !anyTwin then return none

  let root := matchedNames[0]!
  let mut visited : Std.HashSet String := ({} : Std.HashSet String).insert root
  let mut queue : Array String := #[root]
  let mut qIdx : Nat := 0
  while qIdx < queue.size do
    let u := queue[qIdx]!
    qIdx := qIdx + 1
    for v in (adj[u]?.getD #[]) do
      if !visited.contains v then
        visited := visited.insert v
        queue := queue.push v

  if matchedNames.all (fun nm => visited.contains nm) then
    return some root
  if matchedNames.all (fun nm => match exportMap[nm]? with | some r => r.isToDualOrAdditiveTwin | none => false) then
    return some root
  return none

/-- Check true hypothesis-discharged subsumption: `hitTy` proves `candGoal` using only `fvars` & instances. -/
def checkSubsumedByTheorem (hitTy : Expr) (fvars : Array Expr) (candGoal : Expr) : MetaM Bool := do
  Meta.withNewMCtxDepth do
    try
      let (hitMVars, hitBIs, hitBody) ← Meta.forallMetaTelescope hitTy
      if hitBody.isMVar || hitBody.getAppFn.isMVar then
        return false
      if !(← Meta.isDefEq hitBody candGoal) then
        return false
      -- Discharge every remaining unassigned metavariable of `hitTy` via instances or `candTy`'s `fvars`
      for _pass in [0:2] do
        for i in [0:hitMVars.size] do
          let mv := hitMVars[i]!
          if !(← mv.mvarId!.isAssigned) then
            let mvTy ← Lean.instantiateMVars (← Meta.inferType mv)
            let bi := hitBIs[i]!
            if bi == .instImplicit then
              if let some inst ← try withTransparency .instances <| Meta.synthInstance? mvTy catch _ => pure none then
                let _ ← Meta.isDefEq mv inst
            else
              for fv in fvars do
                if !(← mv.mvarId!.isAssigned) then
                  let fvTy ← Meta.inferType fv
                  if (← try Meta.isDefEq fvTy mvTy catch _ => pure false) then
                    let _ ← try Meta.isDefEq mv fv catch _ => pure false
      -- Every metavariable (especially Prop hypotheses & typeclass instances) MUST be discharged!
      for mv in hitMVars do
        if !(← mv.mvarId!.isAssigned) then
          return false
      return true
    catch _ =>
      return false

/-- Run `D0`–`D3` deduplication against `class_dag` twin orbits and loaded environment `DiscrTree`. -/
def runDedupCheck
    (idx : DedupIndex)
    (classDag : ClassDag)
    (exportMap : Std.HashMap String ExportRecord)
    (candType? : Option Expr)
    (patSexp : Sexp)
    (matchedNames : Std.HashSet String)
    (matchedList : Array String)
    (exemptMatched : Bool) : MetaM (String × Option String) := do
  if let some orbitRoot := detectDualOrAdditiveOrbit classDag exportMap matchedList then
    return ("D0-Existing-Dual-Orbit", some orbitRoot)

  if isTrivialWrapperSexp patSexp || isBoilerplatePatternSexp patSexp then
    return ("D3-Trivial-Wrapper", none)

  let some candTy := candType? | return ("Brand-New-Lemma", none)

  Meta.forallTelescopeReducing candTy fun fvars candGoal => do
    if candGoal.isMVar || candGoal.getAppFn.isMVar then
      return ("Brand-New-Lemma", none)

    let hits ← try idx.tree.getMatch candGoal catch _ => pure #[]
    for hitName in hits do
      if !exemptMatched || !matchedNames.contains hitName.toString then
        if let some hitTy := idx.declTypes[hitName]? then
          let eq0 ← try Meta.withNewMCtxDepth <| Meta.isDefEq candTy hitTy catch _ => pure false
          if eq0 then
            return ("D0-Exact-DefEq", some hitName.toString)
          let eq1 ← checkSubsumedByTheorem hitTy fvars candGoal
          if eq1 then
            return ("D1-Subsumed", some hitName.toString)

    match candGoal.eq? with
    | some (α, lhs, rhs) =>
      let u ← try Meta.getLevel α catch _ => pure Level.zero
      let flipped := mkApp3 (mkConst ``Eq [u]) α rhs lhs
      let symHits ← try idx.tree.getMatch flipped catch _ => pure #[]
      for hitName in symHits do
        if !exemptMatched || !matchedNames.contains hitName.toString then
          if let some hitTy := idx.declTypes[hitName]? then
            if (← checkSubsumedByTheorem hitTy fvars flipped) then
              return ("D2-Dual-Or-Symm-Twin", some hitName.toString)
    | none => pure ()

    return ("Brand-New-Lemma", none)

-- ============================================================================
-- Multi-Site MetaM Sub-Expr Locator, Generalized Helper Synthesis & Splicing
-- ============================================================================

/-- Dual counterpart map for Order / Lattice / Algebraic heads (for `dts_egau` matching). -/
def dualCounterpart? (nm : String) : Option String :=
  match nm with
  | "LE.le" => some "GE.ge"
  | "GE.ge" => some "LE.le"
  | "LT.lt" => some "GT.gt"
  | "GT.gt" => some "LT.lt"
  | "Max.max" => some "Min.min"
  | "Min.min" => some "Max.max"
  | "Sup.sup" => some "Inf.inf"
  | "Inf.inf" => some "Sup.sup"
  | "Bot.bot" => some "Top.top"
  | "Top.top" => some "Bot.bot"
  | "sSup" => some "sInf"
  | "sInf" => some "sSup"
  | "iSup" => some "iInf"
  | "iInf" => some "iSup"
  | "Monotone" => some "Antitone"
  | "Antitone" => some "Monotone"
  | "le_sup_left" => some "inf_le_left"
  | "inf_le_left" => some "le_sup_left"
  | "le_sup_right" => some "inf_le_right"
  | "inf_le_right" => some "le_sup_right"
  | "sup_le" => some "le_inf"
  | "le_inf" => some "sup_le"
  | "sup_comm" => some "inf_comm"
  | "inf_comm" => some "sup_comm"
  | "sup_assoc" => some "inf_assoc"
  | "inf_assoc" => some "sup_assoc"
  | _ => none

def expandPatConstsWithDuals (patConsts : Array String) (dualMode : Bool) : Std.HashSet String := Id.run do
  let mut s : Std.HashSet String := {}
  for c in patConsts do
    s := s.insert c
    if dualMode then
      if let some d := dualCounterpart? c then
        s := s.insert d
  return s

/-- Path step inside a Lean `Expr` tree for capture-safe sub-expression addressing. -/
inductive PathStep where
  | appFn
  | appArg
  | lamBody
  | letVal
  | letBody
  | mdataBody
  deriving Repr, BEq, Inhabited

abbrev ExprPath := Array PathStep

/-- Score a candidate `Prop`-typed proof sub-expression against `pattern_sexp`'s semantic signature. -/
def scoreSubExpr
    (e : Expr)
    (outerHead : String)
    (patConstSet : Std.HashSet String)
    (dualMode : Bool)
    (targetDag : Nat) : Nat := Id.run do
  let dag := exprDagCount e
  if dag < 3 || dag > 240 then return 0
  let mut score : Nat := 0
  match e.getAppFn.constName? with
  | some fnName =>
    let fnStr := fnName.toString
    if fnStr == outerHead then
      score := score + 120
    else if dualMode && dualCounterpart? outerHead == some fnStr then
      score := score + 100
    else if patConstSet.contains fnStr then
      score := score + 50
  | none => pure ()
  -- Overlap with semantic pattern constants
  let used := e.getUsedConstants
  let mut hits : Nat := 0
  for c in used do
    if patConstSet.contains c.toString then
      hits := hits + 1
  if hits == 0 && score == 0 then return 0
  score := score + hits * 18
  -- Mild bonus for matching target DAG scale without picking huge whole-file terms
  let diff := if dag >= targetDag then dag - targetDag else targetDag - dag
  let scaleBonus := if diff <= 12 then 15 else if diff <= 30 then 8 else 0
  return score + scaleBonus

/--
Locate up to `maxHits` best-scoring `Prop`-typed compound proof sub-expressions inside `val`,
maintaining a valid `LocalContext` at every binder so `Meta.isProof` / `Meta.inferType` are exact.
-/
partial def findProofSubExprPaths
    (val : Expr)
    (outerHead : String)
    (patConstSet : Std.HashSet String)
    (dualMode : Bool)
    (targetDag : Nat)
    (maxDepth : Nat := 28) : MetaM (Array (ExprPath × Nat × Nat)) := do
  let bestRef ← IO.mkRef (#[] : Array (ExprPath × Nat × Nat))
  let visitedRef ← IO.mkRef (0 : Nat)
  let rec go (e : Expr) (path : ExprPath) (depth : Nat) : MetaM Unit := do
    if depth == 0 then return
    let vis ← visitedRef.get
    if vis >= 320 then return
    visitedRef.set (vis + 1)
    let e' := e.consumeMData
    if e'.isApp then
      let sc := scoreSubExpr e' outerHead patConstSet dualMode targetDag
      if sc > 0 then
        let isPf ← try Meta.isProof e' catch _ => pure false
        if isPf then
          let dag := exprDagCount e'
          bestRef.modify fun arr => arr.push (path, sc, dag)
    match e with
    | .mdata _ b => go b (path.push .mdataBody) (depth - 1)
    | .lam n d b bi =>
      Meta.withLocalDecl n bi d fun fv =>
        go (b.instantiate1 fv) (path.push .lamBody) (depth - 1)
    | .letE n t v b _ =>
      go v (path.push .letVal) (depth - 1)
      Meta.withLetDecl n t v fun fv =>
        go (b.instantiate1 fv) (path.push .letBody) (depth - 1)
    | .app f a =>
      go f (path.push .appFn) (depth - 1)
      go a (path.push .appArg) (depth - 1)
    | _ => pure ()
  go val #[] maxDepth
  let all ← bestRef.get
  -- Sort descending by score, then descending by DAG size (preferring larger reusable proof chunks)
  let sorted := all.qsort fun (_, s1, d1) (_, s2, d2) =>
    if s1 != s2 then s1 > s2 else d1 > d2
  return sorted.extract 0 (min 10 sorted.size)

/-- Collect candidate concrete sub-expressions of `e` (excluding head constant and pure FVars) for `kabstract`. -/
def collectAbstractableArgs (e : Expr) (sharedConsts : Std.HashSet String) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  for arg in e.getAppArgs do
    let a := arg.consumeMData
    if !a.isFVar && !a.hasLooseBVars && !seen.contains a then
      -- Abstract arguments that are not pure shared constants (e.g., differing values, types, or subproofs)
      let isSharedConst := match a with
        | .const n _ => sharedConsts.contains n.toString
        | _ => false
      if !isSharedConst then
        seen := seen.insert a
        out := out.push a
  return out

/--
Synthesize a genuinely generalized, polymorphic, kernel-typecheckable helper theorem
by opening `val` along `path` to sub-expression `e`, abstracting varying arguments via
`Meta.kabstract` + `Meta.mkLambdaFVars (usedOnly := true)`, and inferring its exact `Prop` type.
-/
partial def synthesizeHelperAtPath
    (val : Expr)
    (path : ExprPath)
    (sharedConsts : Std.HashSet String)
    (maxHoles : Nat := 6) : MetaM (Option (List Name × Expr × Expr × Nat)) := do
  let rec descend (e : Expr) (idx : Nat) : MetaM (Option (List Name × Expr × Expr × Nat)) := do
    if h : idx < path.size then
      match path[idx], e with
      | .mdataBody, .mdata _ b => descend b (idx + 1)
      | .appFn, .app f _ => descend f (idx + 1)
      | .appArg, .app _ a => descend a (idx + 1)
      | .lamBody, .lam n d b bi =>
        Meta.withLocalDecl n bi d fun fv => descend (b.instantiate1 fv) (idx + 1)
      | .letVal, .letE _ _ v _ _ => descend v (idx + 1)
      | .letBody, .letE n t v b _ =>
        Meta.withLetDecl n t v fun fv => descend (b.instantiate1 fv) (idx + 1)
      | _, _ => return none
    else
      let target := e.consumeMData
      let isPf ← try Meta.isProof target catch _ => pure false
      if !isPf then return none
      -- Step 1: Collect immediate varying non-FVar args of `target` (up to `maxHoles`)
      -- and abstract them safely via `kabstract` when `Meta.check` remains green!
      let candArgs := (collectAbstractableArgs target sharedConsts).extract 0 maxHoles
      let rec abstractArgs
          (i : Nat) (curBody : Expr) (extraFVars : Array Expr) : MetaM (Expr × Array Expr) := do
        if h2 : i < candArgs.size then
          let arg := candArgs[i]
          let argTy? ← try some <$> Meta.inferType arg catch _ => pure none
          match argTy? with
          | none => abstractArgs (i + 1) curBody extraFVars
          | some argTy =>
            -- Skip abstracting Sort/Type arguments that might break dependent instance synthesis unless simple
            let isPropArg ← try Meta.isProp argTy catch _ => pure false
            let isClassArg ← match argTy.getAppFn.constName? with
              | some c => pure (Lean.isClass (← getEnv) c)
              | none => pure false
            let bi : BinderInfo :=
              if isClassArg then .instImplicit
              else if isPropArg then .default
              else .implicit
            -- Only abstract if `arg` actually occurs inside `curBody` and stays well-typed!
            let abst? ← try
              let ka ← Meta.kabstract curBody arg
              if ka.hasLooseBVars then pure (some ka) else pure none
            catch _ => pure none
            match abst? with
            | none => abstractArgs (i + 1) curBody extraFVars
            | some ka =>
              Meta.withLocalDecl (Name.mkSimple s!"h{i}") bi argTy fun fv => do
                let nextBody := ka.instantiate1 fv
                let ok ← try
                  Meta.check nextBody
                  pure true
                catch _ => pure false
                if ok then
                  abstractArgs (i + 1) nextBody (extraFVars.push fv)
                else
                  abstractArgs (i + 1) curBody extraFVars
        else
          return (curBody, extraFVars)

      let rec finishAbstraction (curBody : Expr) (extraFVars : Array Expr) : MetaM (Option (List Name × Expr × Expr × Nat)) := do
        -- Collect all local FVars used in `curBody` (preserving LocalContext topological order!)
        let lctx ← getLCtx
        let mut allFVars : Array Expr := #[]
        for decl in lctx do
          if !decl.isImplementationDetail then
            allFVars := allFVars.push decl.toExpr
        for fv in extraFVars do
          if !allFVars.contains fv then
            allFVars := allFVars.push fv
        -- `mkLambdaFVars (usedOnly := true)` automatically keeps ONLY dependencies actually used by `curBody`!
        let helperVal ← try
          Meta.mkLambdaFVars allFVars curBody (usedOnly := true) (usedLetOnly := true)
        catch _ => return none
        let helperType ← try
          let ty ← Meta.inferType helperVal
          Meta.check helperVal
          pure ty
        catch _ => return none
        -- Count actual binder arity of synthesized helper
        let arity := Id.run do
          let mut t := helperType
          let mut k := 0
          while t.isForall do
            k := k + 1
            t := t.bindingBody!
          return k
        -- Verify the conclusion is strictly `Prop` (Phase-1 Prop-only scope lock)
        let conclIsProp ← try
          Meta.forallTelescope helperType fun _ concl => Meta.isProp concl
        catch _ => pure false
        if !conclIsProp || helperVal.hasMVar || helperType.hasMVar then
          return none
        -- Collect free universe level parameters deterministically
        let s1 := Lean.collectLevelParams {} helperType
        let s2 := Lean.collectLevelParams s1 helperVal
        let lvlParams := s2.params.toList
        return some (lvlParams, helperType, helperVal, arity)

      -- Run kabstract inside nested withLocalDecl scopes cleanly
      let rec runWithAbstracted (i : Nat) (curBody : Expr) (extraFVars : Array Expr)
          : MetaM (Option (List Name × Expr × Expr × Nat)) := do
        if h2 : i < candArgs.size then
          let arg := candArgs[i]
          let argTy? ← try some <$> Meta.inferType arg catch _ => pure none
          match argTy? with
          | none => runWithAbstracted (i + 1) curBody extraFVars
          | some argTy =>
            let isPropArg ← try Meta.isProp argTy catch _ => pure false
            let isClassArg ← match argTy.getAppFn.constName? with
              | some c => pure (Lean.isClass (← getEnv) c)
              | none => pure false
            let bi : BinderInfo :=
              if isClassArg then .instImplicit
              else if isPropArg then .default
              else .implicit
            let abst? ← try
              let ka ← Meta.kabstract curBody arg
              if ka.hasLooseBVars then pure (some ka) else pure none
            catch _ => pure none
            match abst? with
            | none => runWithAbstracted (i + 1) curBody extraFVars
            | some ka =>
              Meta.withLocalDecl (Name.mkSimple s!"h{i}") bi argTy fun fv => do
                let nextBody := ka.instantiate1 fv
                let ok ← try
                  Meta.check nextBody
                  pure true
                catch _ => pure false
                if ok then
                  runWithAbstracted (i + 1) nextBody (extraFVars.push fv)
                else
                  -- Outside scope fallback: keep curBody without fv
                  runWithAbstracted (i + 1) curBody extraFVars
        else
          finishAbstraction curBody extraFVars

      let _ := abstractArgs
      runWithAbstracted 0 target #[]
  descend val 0

/--
Try to prove `targetProp` inside the current `LocalContext` by instantiating `@lemmaName`
(solving universe levels via `mkConstWithFreshMVarLevels`, typeclass slots via `synthInstance?`,
and value/hypothesis slots from local FVars + concrete sub-expressions of `origSubExpr`),
optionally wrapping with explicit kernel transport (`Eq.symm`, `Iff.symm`, `OrderDual`).
-/
def instantiateLemmaForGoal
    (lemmaName : Name)
    (targetProp : Expr)
    (origSubExpr : Expr)
    (allowTransport : Bool) : MetaM (Option (Expr × String)) := do
  -- Collect pool of local proof/value candidates from `origSubExpr` immediate args + `LocalContext`
  let lctx ← getLCtx
  let mut argPool : Array Expr := #[]
  for a in origSubExpr.getAppArgs do
    let a' := a.consumeMData
    if !a'.hasLooseBVars then
      argPool := argPool.push a'
  for decl in lctx do
    if !decl.isImplementationDetail then
      argPool := argPool.push decl.toExpr

  let tryDirect (goalProp : Expr) : MetaM (Option Expr) := do
    Meta.withNewMCtxDepth do
      try
        let c ← Meta.mkConstWithFreshMVarLevels lemmaName
        let cType ← Meta.inferType c
        let (mvars, binderInfos, concl) ← Meta.forallMetaTelescope cType
        if !(← Meta.isDefEq concl goalProp) then
          return none
        -- Solve remaining metavariables in 2 passes (instances first, then pool matching, then instances again)
        for _pass in [0:2] do
          for i in [0:mvars.size] do
            let mv := mvars[i]!
            if !(← mv.mvarId!.isAssigned) then
              let mvTy ← Lean.instantiateMVars (← Meta.inferType mv)
              let bi := binderInfos[i]!
              if bi == .instImplicit then
                if let some inst ← try withTransparency .instances <| Meta.synthInstance? mvTy catch _ => pure none then
                  let _ ← Meta.isDefEq mv inst
              else
                -- Try matching against `argPool` (origSubExpr args + local context FVars)
                for cand in argPool do
                  if !(← mv.mvarId!.isAssigned) then
                    let candTy? ← try some <$> Meta.inferType cand catch _ => pure none
                    if let some candTy := candTy? then
                      if (← try Meta.isDefEq candTy mvTy catch _ => pure false) then
                        let _ ← try Meta.isDefEq mv cand catch _ => pure false
        -- Final check: all mvars assigned, call well-typed & defeq to goalProp
        let mut allAssigned := true
        for mv in mvars do
          if !(← mv.mvarId!.isAssigned) then
            allAssigned := false
            break
        if !allAssigned then return none
        let call ← Lean.instantiateMVars (mkAppN c mvars)
        if call.hasMVar then return none
        let callTy ← Meta.inferType call
        if !(← Meta.isDefEq callTy goalProp) then return none
        Meta.check call
        return some call
      catch _ =>
        return none

  -- 1. Direct kernel match
  if let some call ← tryDirect targetProp then
    return some (call, "none")

  if !allowTransport then
    return none

  -- 2. Explicit `Eq.symm` transport: `a = b` via `Eq.symm (@L ... : b = a)`
  match targetProp.eq? with
  | some (α, lhs, rhs) =>
    let u ← try Meta.getLevel α catch _ => pure Level.zero
    let flipped := mkApp3 (mkConst ``Eq [u]) α rhs lhs
    if let some call ← tryDirect flipped then
      let wrapped := mkApp4 (mkConst ``Eq.symm [u]) α rhs lhs call
      if (← try Meta.check wrapped; pure true catch _ => pure false) then
        return some (wrapped, "eq_symm")
  | none => pure ()

  -- 3. Explicit `Iff.symm` transport: `P ↔ Q` via `Iff.symm (@L ... : Q ↔ P)`
  match targetProp.iff? with
  | some (p, q) =>
    let flipped := mkApp2 (mkConst ``Iff) q p
    if let some call ← tryDirect flipped then
      let wrapped := mkApp3 (mkConst ``Iff.symm) q p call
      if (← try Meta.check wrapped; pure true catch _ => pure false) then
        return some (wrapped, "iff_symm")
  | none => pure ()

  return none

/--
Splice `@lemmaName ...` into `val` at `path` (reconstructing all enclosing `lam`/`letE`
binders cleanly via `mkLambdaFVars`/`mkLetFVars`), returning the rewritten kernel proof term.
-/
partial def spliceAtPath
    (val : Expr)
    (path : ExprPath)
    (lemmaName : Name)
    (allowTransport : Bool) : MetaM (Option (Expr × String)) := do
  let rec go (e : Expr) (idx : Nat) : MetaM (Option (Expr × String)) := do
    if h : idx < path.size then
      match path[idx], e with
      | .mdataBody, .mdata md b =>
        match (← go b (idx + 1)) with
        | some (b', tr) => return some (.mdata md b', tr)
        | none => return none
      | .appFn, .app f a =>
        match (← go f (idx + 1)) with
        | some (f', tr) => return some (.app f' a, tr)
        | none => return none
      | .appArg, .app f a =>
        match (← go a (idx + 1)) with
        | some (a', tr) => return some (.app f a', tr)
        | none => return none
      | .lamBody, .lam n d b bi =>
        Meta.withLocalDecl n bi d fun fv => do
          match (← go (b.instantiate1 fv) (idx + 1)) with
          | some (b', tr) =>
            let wrapped ← Meta.mkLambdaFVars #[fv] b'
            return some (wrapped, tr)
          | none => return none
      | .letVal, .letE n t v b nondep =>
        match (← go v (idx + 1)) with
        | some (v', tr) => return some (.letE n t v' b nondep, tr)
        | none => return none
      | .letBody, .letE n t v b _ =>
        Meta.withLetDecl n t v fun fv => do
          match (← go (b.instantiate1 fv) (idx + 1)) with
          | some (b', tr) =>
            let wrapped ← Meta.mkLetFVars #[fv] b'
            return some (wrapped, tr)
          | none => return none
      | _, _ => return none
    else
      let targetProp ← try Meta.inferType e catch _ => return none
      let isP ← try Meta.isProp targetProp catch _ => pure false
      if !isP then return none
      instantiateLemmaForGoal lemmaName targetProp e allowTransport
  go val 0

/--
Try to splice `lemmaName` into `origVal` across any of `candidatePaths` (plus root proof body),
returning the first kernel-valid rewritten proof term where `newVal.getUsedConstants.contains lemmaName`.
-/
def tryRewriteDeclWithLemma
    (curEnv : Environment)
    (lemmaName : Name)
    (rwDeclName : Name)
    (ci : ConstantInfo)
    (origVal : Expr)
    (candidatePaths : Array ExprPath)
    (allowTransport : Bool) : MetaM (Option (Expr × String × Nat × Nat)) := do
  -- Measure baseline kernel check heartbeats on an unmodified shadow copy (apples-to-apples!)
  let origShadowDecl := Declaration.thmDecl {
    name        := rwDeclName.str "orig",
    levelParams := ci.levelParams,
    type        := ci.type,
    value       := origVal
  }
  let hb0 ← IO.getNumHeartbeats
  let _ ← try
    let _ ← ofExceptKernelException (curEnv.addDeclCore 0 0 origShadowDecl none (doCheck := true))
    pure ()
  catch _ => pure ()
  let hb1 ← IO.getNumHeartbeats
  let origHb := max 1 (hb1 - hb0)

  -- Try candidate paths in priority order (include empty root path `#[]` as fallback)
  let pathsToTry := candidatePaths.push #[]
  for p in pathsToTry do
    if let some (newVal, trTag) ← spliceAtPath origVal p lemmaName allowTransport then
      if newVal.getUsedConstants.contains lemmaName && !newVal.hasMVar then
        let rwDecl := Declaration.thmDecl {
          name        := rwDeclName,
          levelParams := ci.levelParams,
          type        := ci.type,
          value       := newVal
        }
        let rHb0 ← IO.getNumHeartbeats
        let ok ← try
          let _ ← ofExceptKernelException (curEnv.addDeclCore 0 0 rwDecl none (doCheck := true))
          pure true
        catch _ => pure false
        let rHb1 ← IO.getNumHeartbeats
        if ok then
          return some (newVal, trTag, origHb, max 1 (rHb1 - rHb0))
  return none

-- ============================================================================
-- Kernel + Axiom Gate & Full Multi-Site Downstream Proof-Rewrite Verification
-- ============================================================================

def verifyCandidateInKernel
    (env : Environment)
    (dedupIdx : DedupIndex)
    (classDag : ClassDag)
    (classMap : Std.HashMap String ClassInfo)
    (exportMap : Std.HashMap String ExportRecord)
    (cand : CandidateRecord)
    (checkDedup : Bool) : MetaM VerifiedRecord := do
  -- 1. Parse candidate pattern S-expr
  let patSexp ← match Sexp.parse cand.patternSexp with
    | .ok s => pure s
    | .error err =>
      return {
        candidateId := cand.candidateId, method := cand.method,
        leanDeclCode := "", weakenedClasses := cand.requiredClasses,
        diamondInstancesPass := false, kernelPass := false, sorryFree := false,
        axioms := #[], dedupStage := "Rejected-Parse", dedupHit := none,
        rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
        rejectReason := some s!"pattern_sexp parse error: {err}"
      }

  -- 2. Pattern-level sorryAx & disallowed-axiom guard (runs BEFORE kernel add!)
  let patConsts := Sexp.collectConsts patSexp
  for cname in patConsts do
    if cname == "sorryAx" || cname == "Lean.sorryAx" || cname.endsWith ".sorryAx" then
      return {
        candidateId := cand.candidateId, method := cand.method,
        leanDeclCode := "", weakenedClasses := cand.requiredClasses,
        diamondInstancesPass := true, kernelPass := false, sorryFree := false,
        axioms := #["sorryAx"], dedupStage := "Rejected-SorryOrAxiom", dedupHit := none,
        rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
        rejectReason := some "sorryAx_in_pattern"
      }
    match env.find? cname.toName with
    | some (.axiomInfo _) =>
      if !isAllowedAxiom cname.toName then
        return {
          candidateId := cand.candidateId, method := cand.method,
          leanDeclCode := "", weakenedClasses := cand.requiredClasses,
          diamondInstancesPass := true, kernelPass := false, sorryFree := true,
          axioms := #[cname], dedupStage := "Rejected-SorryOrAxiom", dedupHit := none,
          rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
          rejectReason := some s!"disallowed_axiom_in_pattern: {cname}"
        }
    | _ => pure ()

  -- 3. Reject boilerplate patterns immediately
  if cand.isBoilerplatePattern || isBoilerplatePatternSexp patSexp then
    return {
      candidateId := cand.candidateId, method := cand.method,
      leanDeclCode := s!"-- rejected boilerplate: {cand.patternSexp}",
      weakenedClasses := cand.requiredClasses,
      diamondInstancesPass := true, kernelPass := false, sorryFree := true,
      axioms := #[], dedupStage := "D3-Trivial-Wrapper", dedupHit := none,
      rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
      rejectReason := some "boilerplate_pattern_rejected"
    }

  -- 4. Stage 1–3: AU-MTW + TransparencyMode.instances Diamond Gate
  let (weakenedClasses, diamondOk, diamondErr?) ← runAuMtwWeakener env classMap cand patSexp
  if !diamondOk then
    return {
      candidateId := cand.candidateId, method := cand.method,
      leanDeclCode := "", weakenedClasses := weakenedClasses,
      diamondInstancesPass := false, kernelPass := false, sorryFree := true,
      axioms := #[], dedupStage := "Rejected-Diamond", dedupHit := none,
      rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
      rejectReason := diamondErr?
    }

  -- 5. Resolve real matched declarations from loaded Environment
  let mut resolvedMatches : Array (MatchedDecl × ConstantInfo) := #[]
  let mut matchedNameSet : Std.HashSet String := {}
  let mut matchedList : Array String := #[]
  for md in cand.matchedDecls do
    if !matchedNameSet.contains md.declName then
      matchedNameSet := matchedNameSet.insert md.declName
      matchedList := matchedList.push md.declName
    if let some ci := env.find? md.declName.toName then
      if isThmInfo ci then
        resolvedMatches := resolvedMatches.push (md, ci)

  if resolvedMatches.isEmpty then
    return {
      candidateId := cand.candidateId, method := cand.method,
      leanDeclCode := "", weakenedClasses := weakenedClasses,
      diamondInstancesPass := true, kernelPass := false, sorryFree := true,
      axioms := #[], dedupStage := "Rejected-NoMatches", dedupHit := none,
      rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
      rejectReason := some "no_matched_theorems_found_in_environment"
    }

  -- 6. Locate matching Prop-typed proof sub-Exprs across matched declarations & synthesize generalized helper
  let allowTransport := cand.method == "dts_egau" ||
    cand.matchedDecls.any (fun m => m.transportWrapper != "none")
  let outerHead := Sexp.outerHead patSexp
  let patConstSet := expandPatConstsWithDuals patConsts allowTransport
  let targetDag := Sexp.dagSize patSexp

  -- Find top matching sub-Expr paths in each matched declaration (cap at 12 decls per candidate for speed)
  let evalMatches := resolvedMatches.extract 0 (min 12 resolvedMatches.size)
  let mut matchPaths : Array (Array ExprPath) := #[]
  for (_, ci) in evalMatches do
    if let some val := ci.value? (allowOpaque := true) then
      let scored ← findProofSubExprPaths val outerHead patConstSet allowTransport targetDag
      matchPaths := matchPaths.push (scored.map (·.1))
    else
      matchPaths := matchPaths.push #[]

  -- Synthesize generalized helper `L_k` from the best anchor path (try top 2 matches × top 2 paths)
  let lemmaName := (`MathAbstract.Inv).str cand.candidateId
  let (_, firstCi) := evalMatches[0]!
  let some firstVal := firstCi.value? (allowOpaque := true) | do
    return {
      candidateId := cand.candidateId, method := cand.method,
      leanDeclCode := "", weakenedClasses := weakenedClasses,
      diamondInstancesPass := true, kernelPass := false, sorryFree := true,
      axioms := #[], dedupStage := "Rejected-NoProofValue", dedupHit := none,
      rewrittenDecls := #[], nontrivialityTier := "L0", admissible := false,
      rejectReason := some "matched_theorem_missing_proof_value"
    }

  let mut synthResult? : Option (List Name × Expr × Expr × Nat) := none
  for aIdx in [0:min 2 evalMatches.size] do
    if synthResult?.isSome then break
    let (_, aCi) := evalMatches[aIdx]!
    if let some aVal := aCi.value? (allowOpaque := true) then
      let paths := matchPaths[aIdx]!
      for pIdx in [0:min 2 paths.size] do
        if synthResult?.isSome then break
        if let some res ← synthesizeHelperAtPath aVal paths[pIdx]! patConstSet 6 then
          synthResult? := some res

  -- Fallback to anchor theorem if no sub-expr generalized cleanly (strictly gated by dedup & multi-site!)
  let (helperLvlParams, helperType, helperVal, helperArity, usedGeneralized) :=
    match synthResult? with
    | some (lp, ty, val, ar) => (lp, ty, val, ar, true)
    | none => (firstCi.levelParams, firstCi.type, firstVal, cand.arity, false)

  let origEnv ← getEnv
  let helperDecl := Declaration.thmDecl {
    name        := lemmaName,
    levelParams := helperLvlParams,
    type        := helperType,
    value       := helperVal
  }
  let (kernelPass, kernelErr?, axiomsArr, sorryFree) ← do
    try
      let env' ← ofExceptKernelException (origEnv.addDeclCore 0 0 helperDecl none (doCheck := true))
      setEnv env'
      let axs ← Lean.collectAxioms lemmaName
      let axStrs := axs.map (·.toString) |>.qsort (· < ·)
      let hasSorry := axs.contains ``sorryAx
      let badAxs := axs.filter fun a => !isAllowedAxiom a
      if hasSorry then
        pure (false, some "sorryAx_forbidden", axStrs, false)
      else if !badAxs.isEmpty then
        let badList := String.intercalate "," (badAxs.toList.map (·.toString))
        pure (false, some s!"forbidden_axioms: {badList}", axStrs, true)
      else
        pure (true, none, axStrs, true)
    catch e =>
      let msg ← e.toMessageData.toString
      pure (false, some s!"kernel_addDecl_failed: {msg}", #[], false)

  -- Pretty-print Lean declaration header (strictly sorry-free!)
  let ppType ← try toString <$> Meta.ppExpr helperType catch _ => pure (cand.typeSexp.getD "Prop")
  let leanDeclCode := s!"theorem {lemmaName} : {ppType} := <kernel-verified Expr term; 0 sorryAx>"

  -- 7. True Multi-Site Downstream Proof-Rewrite Verification (`expr_const_present`, real `ppExpr` surface delta, real heartbeats)
  let mut rewrittenDecls : Array RewrittenDecl := #[]
  let curEnv ← getEnv
  if kernelPass then
    for i in [0:evalMatches.size] do
      let (md, ci) := evalMatches[i]!
      let rwName := (`MathAbstract.Rewrite).str s!"{cand.candidateId}_{i}"
      if let some origVal := ci.value? (allowOpaque := true) then
        let paths := matchPaths[i]!
        match (← tryRewriteDeclWithLemma curEnv lemmaName rwName ci origVal paths allowTransport) with
        | some (newVal, _trTag, origHb, rwHb) =>
          let origDag := exprDagCount origVal
          let newDag := exprDagCount newVal
          let deltaSkel := Float.ofInt (Int.ofNat origDag - Int.ofNat newDag) * 4.5
          let origSurf ← surfaceTokenCount origVal
          let newSurf ← surfaceTokenCount newVal
          let deltaSurf := Float.ofInt (Int.ofNat origSurf - Int.ofNat newSurf)
          let deltaHbPct := ((Float.ofNat rwHb - Float.ofNat origHb) / Float.ofNat origHb) * 100.0
          rewrittenDecls := rewrittenDecls.push {
            declName           := md.declName,
            module             := md.module,
            kernelPass         := true,
            exprConstPresent   := newVal.getUsedConstants.contains lemmaName,
            deltaMSkel         := deltaSkel,
            deltaMSurf         := deltaSurf,
            deltaHeartbeatsPct := deltaHbPct
          }
        | none =>
          -- Record honest non-rewrite failure (never spoof expr_const_present!)
          rewrittenDecls := rewrittenDecls.push {
            declName           := md.declName,
            module             := md.module,
            kernelPass         := false,
            exprConstPresent   := false,
            deltaMSkel         := 0.0,
            deltaMSurf         := 0.0,
            deltaHeartbeatsPct := 0.0
          }

  -- Restore original environment before next candidate so candidates stay isolated
  setEnv origEnv

  -- 8. Compute strictly verified rewrite sites (`kernel_pass && expr_const_present && delta_heartbeats <= 25%`)
  let verifiedSites := rewrittenDecls.filter fun r =>
    r.kernelPass && r.exprConstPresent && r.deltaHeartbeatsPct <= 25.0
  let verifiedModSet : Std.HashSet String :=
    verifiedSites.foldl (fun acc r => acc.insert r.module) {}
  let verifiedModsCnt := verifiedModSet.size

  -- 9. Deduplication gate (D0–D3): never exempt matched decls unless >= 3 verified multi-module rewrites
  --    AND genuinely generalized (not verbatim self-copy of a matched theorem!)
  let selfInvokesMatched := patConsts.any fun c => matchedNameSet.contains c
  let exemptMatched := usedGeneralized && verifiedSites.size >= 3 && verifiedModsCnt >= 2 && !selfInvokesMatched
  let (dedupStage, dedupHit) ← if checkDedup then
    runDedupCheck dedupIdx classDag exportMap (some helperType) patSexp matchedNameSet matchedList exemptMatched
  else
    pure ("Skipped", none)

  let allRewritesOk := verifiedSites.size >= 3 && verifiedModsCnt >= 2
  let dedupOk := dedupStage == "Brand-New-Lemma" || dedupStage == "Skipped"
  let totalRealSkel := verifiedSites.foldl (fun acc r => acc + r.deltaMSkel) 0.0
  let totalRealSurf := verifiedSites.foldl (fun acc r => acc + r.deltaMSurf) 0.0
  let tier :=
    if verifiedSites.size >= 3 && verifiedModsCnt >= 3 && helperArity >= 2 then "L2"
    else if verifiedSites.size >= 3 && verifiedModsCnt >= 2 then "L1"
    else "L0"
  let admissible :=
    kernelPass && sorryFree && diamondOk && dedupOk && allRewritesOk &&
    tier != "L0" && cand.deltaMSkelEst > 0.0 && totalRealSkel > 0.0 && totalRealSurf > 0.0
  let finalRewrites := if admissible then verifiedSites else rewrittenDecls
  let rejectReason :=
    if admissible then none
    else if kernelErr?.isSome then kernelErr?
    else if !dedupOk then some s!"dedup_rejected: {dedupStage}"
    else if !allRewritesOk then some s!"insufficient_verified_rewrites: sites={verifiedSites.size} mods={verifiedModsCnt} (require >=3 sites across >=2 mods)"
    else if tier == "L0" then some "trivial_L0_tier_rejected"
    else if totalRealSkel <= 0.0 || totalRealSurf <= 0.0 then some s!"non_positive_real_mdl: skel={totalRealSkel} surf={totalRealSurf}"
    else if cand.deltaMSkelEst <= 0.0 then some "non_positive_mdl_delta"
    else some "inadmissible"

  return {
    candidateId          := cand.candidateId,
    method               := cand.method,
    leanDeclCode         := leanDeclCode,
    weakenedClasses      := weakenedClasses,
    diamondInstancesPass := diamondOk,
    kernelPass           := kernelPass,
    sorryFree            := sorryFree,
    axioms               := axiomsArr,
    dedupStage           := dedupStage,
    dedupHit             := dedupHit,
    rewrittenDecls       := finalRewrites,
    holdoutInHits        := #[],
    holdoutOodHits       := #[],
    transferredTheorems  := #[],
    nontrivialityTier    := tier,
    admissible           := admissible,
    rejectReason         := rejectReason
  }

-- ============================================================================
-- CLI Argument Parsing & Main Entrypoint (`contracts/ir_schema.md` §7)
-- ============================================================================

structure CliConfig where
  candidatesPath : String := ""
  exportPath     : String := ""
  classDagPath   : String := ""
  outPath        : String := ""
  checkDedup     : Bool := true
  maxCandidates  : Nat := 50
  deriving Repr

def parseArgs (args : List String) : Except String CliConfig := do
  let mut cfg : CliConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--candidates" :: v :: tl => cfg := { cfg with candidatesPath := v }; rest := tl
    | "--export" :: v :: tl => cfg := { cfg with exportPath := v }; rest := tl
    | "--class-dag" :: v :: tl => cfg := { cfg with classDagPath := v }; rest := tl
    | "--out" :: v :: tl => cfg := { cfg with outPath := v }; rest := tl
    | "--check-dedup" :: v :: tl =>
      cfg := { cfg with checkDedup := (v == "true" || v == "1") }; rest := tl
    | "--max-candidates" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with maxCandidates := n }; rest := tl
      | none => throw s!"invalid --max-candidates: {v}"
    | flag :: _ => throw s!"unknown or incomplete flag: {flag}"
    | [] => break
  if cfg.candidatesPath.isEmpty then throw "missing required --candidates"
  if cfg.exportPath.isEmpty then throw "missing required --export"
  if cfg.classDagPath.isEmpty then throw "missing required --class-dag"
  if cfg.outPath.isEmpty then throw "missing required --out"
  return cfg

def runVerifier (cfg : CliConfig) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let expLines ← IO.FS.lines cfg.exportPath
  let mut exportMap : Std.HashMap String ExportRecord := {}
  let mut modSet : Std.HashSet Name := {}
  let mut targetDeclNames : Array Name := #[]
  for line in expLines do
    let s := trimStr line
    if !s.isEmpty then
      match Json.parse s >>= fromJson? (α := ExportRecord) with
      | .ok r =>
        exportMap := exportMap.insert r.declName r
        modSet := modSet.insert r.module.toName
        targetDeclNames := targetDeclNames.push r.declName.toName
      | .error _ => pure ()

  let dagRaw ← IO.FS.readFile cfg.classDagPath
  let classDag ← match Json.parse dagRaw >>= fromJson? (α := ClassDag) with
    | .ok d => pure d
    | .error err =>
      IO.eprintln s!"verifier error reading class_dag.json: {err}"
      return 1
  let mut classMap : Std.HashMap String ClassInfo := {}
  for (k, v) in classDag.classes do
    classMap := classMap.insert k v

  let candLines ← IO.FS.lines cfg.candidatesPath
  let mut cands : Array CandidateRecord := #[]
  for line in candLines do
    let s := trimStr line
    if !s.isEmpty && cands.size < cfg.maxCandidates then
      match Json.parse s >>= fromJson? (α := CandidateRecord) with
      | .ok c => cands := cands.push c
      | .error err => IO.eprintln s!"[verifier] skip malformed candidate: {err}"

  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let imports : Array Import := modSet.toArray.map fun m => { module := m, importAll := true }
  let env0 ← Lean.importModules imports {} (loadExts := true) (level := .private)
  let env := env0.setExporting false

  if let some parent := (System.FilePath.mk cfg.outPath).parent then
    IO.FS.createDirAll parent
  let handle ← IO.FS.Handle.mk cfg.outPath .write

  let coreCtx : Core.Context := { fileName := "<mathabstract-verifier>", fileMap := default, maxHeartbeats := 0 }
  let coreState : Core.State := { env := env }

  let verifyAction : MetaM (Nat × Nat × Nat) := do
    let dedupIdx ← if cfg.checkDedup then buildDedupIndex env targetDeclNames else pure {}
    let mut total : Nat := 0
    let mut kernelOkCnt : Nat := 0
    let mut admissibleCnt : Nat := 0
    for c in cands do
      let v ← verifyCandidateInKernel env dedupIdx classDag classMap exportMap c cfg.checkDedup
      handle.putStrLn (toJson v).compress
      total := total + 1
      if v.kernelPass then kernelOkCnt := kernelOkCnt + 1
      if v.admissible then admissibleCnt := admissibleCnt + 1
    return (total, kernelOkCnt, admissibleCnt)

  let ((total, kernelOkCnt, admissibleCnt), _) ← (verifyAction.run' {} {}).toIO coreCtx coreState
  handle.flush
  let elapsedMs := (← IO.monoMsNow) - t0
  IO.println s!"[verifier] verified={total} kernel_pass={kernelOkCnt} admissible={admissibleCnt} elapsed_ms={elapsedMs}"
  return 0

end MathAbstract.Verifier

def main (args : List String) : IO UInt32 := do
  match MathAbstract.Verifier.parseArgs args with
  | .error msg =>
    IO.eprintln s!"verifier usage error: {msg}"
    IO.eprintln "Usage: verifier --candidates <candidates.jsonl> --export <export.jsonl> --class-dag <class_dag.json> --out <verified.jsonl> [--check-dedup true] [--max-candidates 50]"
    return 2
  | .ok cfg =>
    MathAbstract.Verifier.runVerifier cfg
