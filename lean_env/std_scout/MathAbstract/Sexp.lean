import Lean
import Std.Data.HashMap
import Std.Data.HashSet

namespace MathAbstract

open Lean

/-- Canonical S-expression AST matching `contracts/ir_schema.md` §2. -/
inductive Sexp where
  | atom (val : String)
  | list (elems : Array Sexp)
  deriving Repr, BEq, Inhabited

partial def Sexp.hashCore : Sexp → UInt64
  | .atom s => mixHash 17 (hash s)
  | .list xs => xs.foldl (fun acc x => mixHash acc (Sexp.hashCore x)) 31

instance : Hashable Sexp where
  hash := Sexp.hashCore

namespace Sexp

/-- Escape an atom if it is empty or contains whitespace/parens/quotes. -/
def formatAtom (s : String) : String :=
  if s.isEmpty then
    "\"\""
  else
    let needsQuote := s.any fun c =>
      c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
      c == '(' || c == ')' || c == '"' || c == '\\'
    if !needsQuote then
      s
    else
      let escaped := s.foldl (init := "\"") fun acc c =>
        match c with
        | '"'  => acc ++ "\\\""
        | '\\' => acc ++ "\\\\"
        | '\n' => acc ++ "\\n"
        | '\r' => acc ++ "\\r"
        | '\t' => acc ++ "\\t"
        | _    => acc.push c
      escaped.push '"'

partial def render : Sexp → String
  | .atom s => formatAtom s
  | .list xs =>
    let parts := xs.toList.map render
    "(" ++ String.intercalate " " parts ++ ")"

instance : ToString Sexp where
  toString := render

-- Smart constructors per contracts/ir_schema.md §2
def mkLam (slot : String) (ty body : Sexp) : Sexp :=
  .list #[.atom "lam", .atom slot, ty, body]

def mkForall (slot : String) (ty body : Sexp) : Sexp :=
  .list #[.atom "forall", .atom slot, ty, body]

def mkLet (slot : String) (ty val body : Sexp) : Sexp :=
  .list #[.atom "let", .atom slot, ty, val, body]

def mkApp (fn arg : Sexp) : Sexp :=
  .list #[.atom "app", fn, arg]

def mkAppN (fn : Sexp) (args : Array Sexp) : Sexp :=
  args.foldl mkApp fn

def mkConst (fullName : String) (lvlCsv : String := "") : Sexp :=
  .list #[.atom "const", .atom fullName, .atom lvlCsv]

def mkSlot (s : String) : Sexp :=
  .list #[.atom "slot", .atom s]

def mkBVar (idx : Nat) : Sexp :=
  .list #[.atom "bvar", .atom (toString idx)]

def mkLit (val : String) : Sexp :=
  .list #[.atom "lit", .atom val]

def mkSort (lvl : Sexp) : Sexp :=
  .list #[.atom "sort", lvl]

def mkInst (classHead sharedId : String) : Sexp :=
  .list #[.atom "inst", .atom classHead, .atom sharedId]

def mkCert (tacticFamily : String) (propSexp : Sexp) : Sexp :=
  .list #[.atom "cert", .atom tacticFamily, propSexp]

def mkEqChain (steps : Array Sexp) : Sexp :=
  .list (#[.atom "eq_chain"] ++ steps)

def mkIrrel (propSexp : Sexp) (cutBits : Nat) : Sexp :=
  .list #[.atom "irrel", propSexp, .atom (toString cutBits)]

def mkDual (e : Sexp) : Sexp :=
  .list #[.atom "dual", e]

def mkOp (e : Sexp) : Sexp :=
  .list #[.atom "op", e]

def mkAcBag (opName : String) (elems : Array Sexp) : Sexp :=
  .list (#[.atom "ac_bag", .atom opName] ++ elems)

/-- Convert Lean universe `Level` to canonical S-expression (`(succ u_1)`, `zero`, etc.). -/
partial def levelToSexp (l : Level) : Sexp :=
  match l.normalize with
  | .zero => .atom "zero"
  | .succ inner => .list #[.atom "succ", levelToSexp inner]
  | .max a b => .list #[.atom "max", levelToSexp a, levelToSexp b]
  | .imax a b => .list #[.atom "imax", levelToSexp a, levelToSexp b]
  | .param n => .atom n.toString
  | .mvar id => .atom s!"?u_{id.name}"

def levelsToCsv (lvls : List Level) : String :=
  String.intercalate "," (lvls.map (fun l => (levelToSexp l).render))

/-- Tree node count (counts every syntactic node, not hash-consed). -/
partial def treeSize : Sexp → Nat
  | .atom _ => 1
  | .list xs => xs.foldl (fun acc x => acc + treeSize x) 1

/-- Structural DAG node count matching Lean `Expr` granularity (atomic S-expr forms = 1 node). -/
def isAtomicForm : Sexp → Bool
  | .atom _ => true
  | .list xs =>
    if xs.isEmpty then true
    else
      match xs[0]! with
      | .atom "const" | .atom "slot" | .atom "bvar" | .atom "lit"
      | .atom "sort" | .atom "inst" | .atom "cert" | .atom "irrel" => true
      | _ => false

partial def dagSize (s : Sexp) : Nat :=
  let rec go (e : Sexp) (seen : Std.HashSet Sexp) : Std.HashSet Sexp :=
    if seen.contains e then seen
    else
      let seen := seen.insert e
      if isAtomicForm e then seen
      else
        match e with
        | .atom _ => seen
        | .list xs =>
          -- Skip head tag atom `xs[0]` so `(app f a)` contributes 1 node + children
          (xs.extract 1 xs.size).foldl (fun acc x => go x acc) seen
  (go s {}).size

/-- Collect all `(const <name> ...)` names in an S-expression. -/
partial def collectConsts (s : Sexp) : Array String :=
  let rec go (e : Sexp) (seen : Std.HashSet String) : Std.HashSet String :=
    match e with
    | .atom _ => seen
    | .list xs =>
      let seen :=
        if xs.size >= 2 then
          match xs[0]!, xs[1]! with
          | .atom "const", .atom nm => seen.insert nm
          | _, _ => seen
        else seen
      xs.foldl (fun acc x => go x acc) seen
  let st := go s {}
  st.toArray.qsort (· < ·)

/-- Collect all `(inst <ClassHead> <shared_id>)` pairs in an S-expression. -/
partial def collectInsts (s : Sexp) : Array (String × String) :=
  let rec go (e : Sexp) (acc : Array (String × String)) : Array (String × String) :=
    match e with
    | .atom _ => acc
    | .list xs =>
      let acc :=
        if xs.size == 3 then
          match xs[0]!, xs[1]!, xs[2]! with
          | .atom "inst", .atom cls, .atom sid => acc.push (cls, sid)
          | _, _, _ => acc
        else acc
      xs.foldl (fun a x => go x a) acc
  go s #[]

/-- Recursive S-expression parser supporting quoted strings and bare atoms. -/
private structure ParseState where
  chars : Array Char
  pos   : Nat

private def skipWs (st : ParseState) : ParseState :=
  let rec go (i : Nat) : Nat :=
    if h : i < st.chars.size then
      let c := st.chars[i]
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' then go (i + 1)
      else i
    else i
  { st with pos := go st.pos }

private def parseQuoted (st : ParseState) : Except String (String × ParseState) := do
  -- Assumes current char is '"'
  let rec go (i : Nat) (acc : String) : Except String (String × Nat) :=
    if h : i < st.chars.size then
      let c := st.chars[i]
      if c == '"' then
        .ok (acc, i + 1)
      else if c == '\\' then
        if h2 : i + 1 < st.chars.size then
          let nxt := st.chars[i + 1]
          let ch := match nxt with
            | 'n' => '\n'
            | 'r' => '\r'
            | 't' => '\t'
            | '"' => '"'
            | '\\' => '\\'
            | other => other
          go (i + 2) (acc.push ch)
        else
          .error "unterminated escape in quoted string"
      else
        go (i + 1) (acc.push c)
    else
      .error "unterminated quoted string"
  let (s, nextPos) ← go (st.pos + 1) ""
  return (s, { st with pos := nextPos })

private def parseBareAtom (st : ParseState) : Except String (String × ParseState) :=
  let rec go (i : Nat) (acc : String) : String × Nat :=
    if h : i < st.chars.size then
      let c := st.chars[i]
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '(' || c == ')' then
        (acc, i)
      else
        go (i + 1) (acc.push c)
    else
      (acc, i)
  let (s, nextPos) := go st.pos ""
  if s.isEmpty then .error s!"expected atom at pos {st.pos}"
  else .ok (s, { st with pos := nextPos })

private partial def parseOne (st : ParseState) : Except String (Sexp × ParseState) := do
  let st := skipWs st
  if h : st.pos < st.chars.size then
    let c := st.chars[st.pos]
    if c == '(' then
      let mut cur : ParseState := { st with pos := st.pos + 1 }
      let mut elems : Array Sexp := #[]
      while true do
        cur := skipWs cur
        if h2 : cur.pos < cur.chars.size then
          if cur.chars[cur.pos] == ')' then
            return (.list elems, { cur with pos := cur.pos + 1 })
          let (el, nextSt) ← parseOne cur
          elems := elems.push el
          cur := nextSt
        else
          throw "unterminated '(' in S-expression"
      throw "unreachable"
    else if c == ')' then
      throw s!"unexpected ')' at pos {st.pos}"
    else if c == '"' then
      let (s, nextSt) ← parseQuoted st
      return (.atom s, nextSt)
    else
      let (s, nextSt) ← parseBareAtom st
      return (.atom s, nextSt)
  else
    throw "unexpected end of input in S-expression"

def parse (input : String) : Except String Sexp := do
  let chars := input.toList.toArray
  let (e, st) ← parseOne { chars, pos := 0 }
  let st := skipWs st
  if st.pos < st.chars.size then
    throw s!"trailing characters in S-expression at pos {st.pos}"
  return e

/-- Head symbol of an S-expression (for bucketing / fast classification). -/
partial def outerHead : Sexp → String
  | .atom s => s
  | .list xs =>
    if xs.isEmpty then ""
    else
      match xs[0]! with
      | .atom "app" =>
        if xs.size >= 2 then outerHead xs[1]! else "app"
      | .atom "const" =>
        if xs.size >= 2 then match xs[1]! with | .atom nm => nm | _ => "const" else "const"
      | .atom h => h
      | _ => "list"

end Sexp

-- ============================================================================
-- JSON Wire Structures Matching `contracts/ir_schema.md` §4, §5, §6, §7
-- ============================================================================

def floatToJsonSafe (f : Float) : Json :=
  if f.isNaN || f.isInf then Json.num 0
  else
    match Lean.JsonNumber.fromFloat? f with
    | .inl _ => Json.num 0
    | .inr jn => Json.num jn

def optStrToJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

/-- Version-independent ASCII whitespace trimmer. -/
def trimStr (s : String) : String :=
  let cs := s.toList
  let l := cs.dropWhile Char.isWhitespace
  let r := l.reverse.dropWhile Char.isWhitespace |>.reverse
  String.ofList r

/-- Version-independent suffix stripper. -/
def stripSuffixStr (s suf : String) : Option String :=
  if s.endsWith suf then
    let cs := s.toList
    let keep := cs.length - suf.length
    some (String.ofList (cs.take keep))
  else none

/-- Version-independent `ConstantInfo.thmInfo` predicate. -/
def isThmInfo : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

/-- §4 Type Telescope Entry. -/
structure TelescopeEntry where
  slot       : String
  name       : String
  binderInfo : String
  typeSexp   : String
  isProp     : Bool
  classHead  : Option String := none
  sharedId   : Option String := none
  deps       : Array String := #[]
  deriving Repr, Inhabited

instance : ToJson TelescopeEntry where
  toJson e := Json.mkObj [
    ("slot",        Json.str e.slot),
    ("name",        Json.str e.name),
    ("binder_info", Json.str e.binderInfo),
    ("type_sexp",   Json.str e.typeSexp),
    ("is_prop",     Json.bool e.isProp),
    ("class_head",  optStrToJson e.classHead),
    ("shared_id",   optStrToJson e.sharedId),
    ("deps",        toJson e.deps)
  ]

instance : FromJson TelescopeEntry where
  fromJson? j := do
    let slot ← j.getObjValAs? String "slot"
    let name ← j.getObjValAs? String "name"
    let binderInfo ← j.getObjValAs? String "binder_info"
    let typeSexp ← j.getObjValAs? String "type_sexp"
    let isProp ← j.getObjValAs? Bool "is_prop"
    let classHead := (j.getObjValAs? (Option String) "class_head").toOption.join
    let sharedId := (j.getObjValAs? (Option String) "shared_id").toOption.join
    let deps := (j.getObjValAs? (Array String) "deps").toOption.getD #[]
    return { slot, name, binderInfo, typeSexp, isProp, classHead, sharedId, deps }

/-- §4 Decision-Procedure Certificate Leaf. -/
structure CertLeaf where
  id           : String
  tacticFamily : String
  propSexp     : String
  deriving Repr, Inhabited

instance : ToJson CertLeaf where
  toJson c := Json.mkObj [
    ("id",            Json.str c.id),
    ("tactic_family", Json.str c.tacticFamily),
    ("prop_sexp",     Json.str c.propSexp)
  ]

instance : FromJson CertLeaf where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let tacticFamily ← j.getObjValAs? String "tactic_family"
    let propSexp ← j.getObjValAs? String "prop_sexp"
    return { id, tacticFamily, propSexp }

/-- §4 Lean Exporter Output Record (`artifacts/<phase>_export.jsonl`). -/
structure ExportRecord where
  declName                : String
  module                  : String
  kind                    : String
  isProp                  : Bool
  isPrivate               : Bool
  isToDualOrAdditiveTwin  : Bool := false
  twinSource              : Option String := none
  levelParams             : Array String := #[]
  typeTelescope           : Array TelescopeEntry := #[]
  stmtRawSexp             : String
  stmtNormSexp            : String
  proofRawDagNodes        : Nat
  proofRawTreeNodes       : Nat
  proofC0C4Sexp           : String
  proofC0C4DagNodes       : Nat
  proofNoC15Sexp          : String
  proofNoC15DagNodes      : Nat
  boilerplateCollapsedNodes : Nat
  certLeaves              : Array CertLeaf := #[]
  usedConsts              : Array String := #[]
  surfaceTokensRaw        : Nat := 0
  surfaceTokensClean      : Nat := 0
  heartbeatsClean         : Nat := 0
  infoSpans               : Array Json := #[]
  deriving Inhabited

instance : ToJson ExportRecord where
  toJson r := Json.mkObj [
    ("decl_name",                   Json.str r.declName),
    ("module",                      Json.str r.module),
    ("kind",                        Json.str r.kind),
    ("is_prop",                     Json.bool r.isProp),
    ("is_private",                  Json.bool r.isPrivate),
    ("is_to_dual_or_additive_twin", Json.bool r.isToDualOrAdditiveTwin),
    ("twin_source",                 optStrToJson r.twinSource),
    ("level_params",                toJson r.levelParams),
    ("type_telescope",              toJson r.typeTelescope),
    ("stmt_raw_sexp",               Json.str r.stmtRawSexp),
    ("stmt_norm_sexp",              Json.str r.stmtNormSexp),
    ("proof_raw_dag_nodes",         toJson r.proofRawDagNodes),
    ("proof_raw_tree_nodes",        toJson r.proofRawTreeNodes),
    ("proof_c0_c4_sexp",            Json.str r.proofC0C4Sexp),
    ("proof_c0_c4_dag_nodes",       toJson r.proofC0C4DagNodes),
    ("proof_no_c15_sexp",           Json.str r.proofNoC15Sexp),
    ("proof_no_c15_dag_nodes",      toJson r.proofNoC15DagNodes),
    ("boilerplate_collapsed_nodes", toJson r.boilerplateCollapsedNodes),
    ("cert_leaves",                 toJson r.certLeaves),
    ("used_consts",                 toJson r.usedConsts),
    ("surface_tokens_raw",          toJson r.surfaceTokensRaw),
    ("surface_tokens_clean",        toJson r.surfaceTokensClean),
    ("heartbeats_clean",            toJson r.heartbeatsClean),
    ("info_spans",                  Json.arr r.infoSpans)
  ]

instance : FromJson ExportRecord where
  fromJson? j := do
    let declName ← j.getObjValAs? String "decl_name"
    let module ← j.getObjValAs? String "module"
    let kind ← j.getObjValAs? String "kind"
    let isProp ← j.getObjValAs? Bool "is_prop"
    let isPrivate := (j.getObjValAs? Bool "is_private").toOption.getD false
    let isTwin := (j.getObjValAs? Bool "is_to_dual_or_additive_twin").toOption.getD false
    let twinSource := (j.getObjValAs? (Option String) "twin_source").toOption.join
    let levelParams := (j.getObjValAs? (Array String) "level_params").toOption.getD #[]
    let typeTelescope := (j.getObjValAs? (Array TelescopeEntry) "type_telescope").toOption.getD #[]
    let stmtRawSexp ← j.getObjValAs? String "stmt_raw_sexp"
    let stmtNormSexp ← j.getObjValAs? String "stmt_norm_sexp"
    let proofRawDagNodes := (j.getObjValAs? Nat "proof_raw_dag_nodes").toOption.getD 0
    let proofRawTreeNodes := (j.getObjValAs? Nat "proof_raw_tree_nodes").toOption.getD 0
    let proofC0C4Sexp ← j.getObjValAs? String "proof_c0_c4_sexp"
    let proofC0C4DagNodes := (j.getObjValAs? Nat "proof_c0_c4_dag_nodes").toOption.getD 0
    let proofNoC15Sexp := (j.getObjValAs? String "proof_no_c15_sexp").toOption.getD ""
    let proofNoC15DagNodes := (j.getObjValAs? Nat "proof_no_c15_dag_nodes").toOption.getD 0
    let boilerplateCollapsedNodes := (j.getObjValAs? Nat "boilerplate_collapsed_nodes").toOption.getD 0
    let certLeaves := (j.getObjValAs? (Array CertLeaf) "cert_leaves").toOption.getD #[]
    let usedConsts := (j.getObjValAs? (Array String) "used_consts").toOption.getD #[]
    let surfaceTokensRaw := (j.getObjValAs? Nat "surface_tokens_raw").toOption.getD 0
    let surfaceTokensClean := (j.getObjValAs? Nat "surface_tokens_clean").toOption.getD 0
    let heartbeatsClean := (j.getObjValAs? Nat "heartbeats_clean").toOption.getD 0
    return {
      declName, module, kind, isProp, isPrivate,
      isToDualOrAdditiveTwin := isTwin, twinSource, levelParams, typeTelescope,
      stmtRawSexp, stmtNormSexp, proofRawDagNodes, proofRawTreeNodes,
      proofC0C4Sexp, proofC0C4DagNodes, proofNoC15Sexp, proofNoC15DagNodes,
      boilerplateCollapsedNodes, certLeaves, usedConsts,
      surfaceTokensRaw, surfaceTokensClean, heartbeatsClean, infoSpans := #[]
    }

/-- §5 Typeclass Inheritance Entry. -/
structure ClassInfo where
  parents     : Array String := #[]
  projections : Array (String × String) := #[]
  deriving Repr, Inhabited

instance : ToJson ClassInfo where
  toJson c := Json.mkObj [
    ("parents",     toJson c.parents),
    ("projections", Json.mkObj (c.projections.toList.map fun (k, v) => (k, Json.str v)))
  ]

instance : FromJson ClassInfo where
  fromJson? j := do
    let parents := (j.getObjValAs? (Array String) "parents").toOption.getD #[]
    let mut projs : Array (String × String) := #[]
    match j.getObjVal? "projections" with
    | .ok (.obj kvs) =>
      for (k, v) in kvs.toList do
        match v.getStr? with
        | .ok s => projs := projs.push (k, s)
        | .error _ => pure ()
    | _ => pure ()
    return { parents, projections := projs }

/-- §5 Typeclass Inheritance DAG (`artifacts/<phase>_class_dag.json`). -/
structure ClassDag where
  classes         : Array (String × ClassInfo) := #[]
  toDualTwins     : Array (String × String) := #[]
  toAdditiveTwins : Array (String × String) := #[]
  deriving Repr, Inhabited

instance : ToJson ClassDag where
  toJson d := Json.mkObj [
    ("classes",           Json.mkObj (d.classes.toList.map fun (k, v) => (k, toJson v))),
    ("to_dual_twins",     Json.mkObj (d.toDualTwins.toList.map fun (k, v) => (k, Json.str v))),
    ("to_additive_twins", Json.mkObj (d.toAdditiveTwins.toList.map fun (k, v) => (k, Json.str v)))
  ]

instance : FromJson ClassDag where
  fromJson? j := do
    let mut classes : Array (String × ClassInfo) := #[]
    match j.getObjVal? "classes" with
    | .ok (.obj kvs) =>
      for (k, v) in kvs.toList do
        match fromJson? (α := ClassInfo) v with
        | .ok ci => classes := classes.push (k, ci)
        | .error _ => pure ()
    | _ => pure ()
    let parseStrMap (field : String) : Array (String × String) := Id.run do
      let mut out : Array (String × String) := #[]
      match j.getObjVal? field with
      | .ok (.obj kvs) =>
        for (k, v) in kvs.toList do
          match v.getStr? with
          | .ok s => out := out.push (k, s)
          | .error _ => pure ()
      | _ => pure ()
      return out
    return {
      classes,
      toDualTwins := parseStrMap "to_dual_twins",
      toAdditiveTwins := parseStrMap "to_additive_twins"
    }

/-- §6 Candidate Slot. -/
structure CandidateSlot where
  slot     : String
  typeSexp : Option String := none
  isProp   : Bool := false
  order    : Nat := 0
  deriving Repr, Inhabited

instance : FromJson CandidateSlot where
  fromJson? j := do
    let slot ← j.getObjValAs? String "slot"
    let typeSexp := (j.getObjValAs? (Option String) "type_sexp").toOption.join
    let isProp := (j.getObjValAs? Bool "is_prop").toOption.getD false
    let order := (j.getObjValAs? Nat "order").toOption.getD 0
    return { slot, typeSexp, isProp, order }

/-- §6 Matched Decl Entry. -/
structure MatchedDecl where
  declName         : String
  module           : String
  subst            : Array (String × String) := #[]
  transportWrapper : String := "none"
  witnessBits      : Float := 0.0
  savedBitsEst     : Float := 0.0
  deriving Repr, Inhabited

def jsonToFloatDefault (j : Json) (field : String) (default : Float := 0.0) : Float :=
  match j.getObjVal? field with
  | .ok (.num n) => n.toFloat
  | _ => default

instance : FromJson MatchedDecl where
  fromJson? j := do
    let declName ← j.getObjValAs? String "decl_name"
    let module := (j.getObjValAs? String "module").toOption.getD ""
    let mut subst : Array (String × String) := #[]
    match j.getObjVal? "subst" with
    | .ok (.obj kvs) =>
      for (k, v) in kvs.toList do
        match v.getStr? with
        | .ok s => subst := subst.push (k, s)
        | .error _ => pure ()
    | _ => pure ()
    let transportWrapper := (j.getObjValAs? String "transport_wrapper").toOption.getD "none"
    let witnessBits := jsonToFloatDefault j "witness_bits" 0.0
    let savedBitsEst := jsonToFloatDefault j "saved_bits_est" 0.0
    return { declName, module, subst, transportWrapper, witnessBits, savedBitsEst }

/-- §6 Rust Engine Candidate Record. -/
structure CandidateRecord where
  candidateId          : String
  method               : String
  track                : String := "proof_core"
  patternSexp          : String
  typeSexp             : Option String := none
  arity                : Nat := 0
  slots                : Array CandidateSlot := #[]
  requiredClasses      : Array String := #[]
  matchedDecls         : Array MatchedDecl := #[]
  patternBits          : Float := 0.0
  deltaMSkelEst        : Float := 0.0
  supportDecls         : Nat := 0
  supportModules       : Nat := 0
  isBoilerplatePattern : Bool := false
  deriving Repr, Inhabited

instance : FromJson CandidateRecord where
  fromJson? j := do
    let candidateId ← j.getObjValAs? String "candidate_id"
    let method ← j.getObjValAs? String "method"
    let track := (j.getObjValAs? String "track").toOption.getD "proof_core"
    let patternSexp ← j.getObjValAs? String "pattern_sexp"
    let typeSexp := (j.getObjValAs? (Option String) "type_sexp").toOption.join
    let arity := (j.getObjValAs? Nat "arity").toOption.getD 0
    let slots := (j.getObjValAs? (Array CandidateSlot) "slots").toOption.getD #[]
    let requiredClasses := (j.getObjValAs? (Array String) "required_classes").toOption.getD #[]
    let matchedDecls := (j.getObjValAs? (Array MatchedDecl) "matched_decls").toOption.getD #[]
    let patternBits := jsonToFloatDefault j "pattern_bits" 0.0
    let deltaMSkelEst := jsonToFloatDefault j "delta_m_skel_est" 0.0
    let supportDecls := (j.getObjValAs? Nat "support_decls").toOption.getD 0
    let supportModules := (j.getObjValAs? Nat "support_modules").toOption.getD 0
    let isBoilerplatePattern := (j.getObjValAs? Bool "is_boilerplate_pattern").toOption.getD false
    return {
      candidateId, method, track, patternSexp, typeSexp, arity, slots,
      requiredClasses, matchedDecls, patternBits, deltaMSkelEst,
      supportDecls, supportModules, isBoilerplatePattern
    }

/-- §7 Rewritten Declaration Verification Result. -/
structure RewrittenDecl where
  declName           : String
  module             : String
  kernelPass         : Bool
  exprConstPresent   : Bool
  deltaMSkel         : Float
  deltaMSurf         : Float
  deltaHeartbeatsPct : Float
  deriving Repr, Inhabited

instance : ToJson RewrittenDecl where
  toJson r := Json.mkObj [
    ("decl_name",            Json.str r.declName),
    ("module",               Json.str r.module),
    ("kernel_pass",          Json.bool r.kernelPass),
    ("expr_const_present",   Json.bool r.exprConstPresent),
    ("delta_m_skel",         floatToJsonSafe r.deltaMSkel),
    ("delta_m_surf",         floatToJsonSafe r.deltaMSurf),
    ("delta_heartbeats_pct", floatToJsonSafe r.deltaHeartbeatsPct)
  ]

/-- §7 Lean Verifier Output Record (`artifacts/<phase>_verified_<method>.jsonl`). -/
structure VerifiedRecord where
  candidateId          : String
  method               : String
  leanDeclCode         : String
  weakenedClasses      : Array String := #[]
  diamondInstancesPass : Bool
  kernelPass           : Bool
  sorryFree            : Bool
  axioms               : Array String := #[]
  dedupStage           : String
  dedupHit             : Option String := none
  rewrittenDecls       : Array RewrittenDecl := #[]
  holdoutInHits        : Array String := #[]
  holdoutOodHits       : Array String := #[]
  transferredTheorems  : Array String := #[]
  nontrivialityTier    : String
  admissible           : Bool
  rejectReason         : Option String := none
  deriving Repr, Inhabited

instance : ToJson VerifiedRecord where
  toJson v := Json.mkObj [
    ("candidate_id",           Json.str v.candidateId),
    ("method",                 Json.str v.method),
    ("lean_decl_code",         Json.str v.leanDeclCode),
    ("weakened_classes",       toJson v.weakenedClasses),
    ("diamond_instances_pass", Json.bool v.diamondInstancesPass),
    ("kernel_pass",            Json.bool v.kernelPass),
    ("sorry_free",             Json.bool v.sorryFree),
    ("axioms",                 toJson v.axioms),
    ("dedup_stage",            Json.str v.dedupStage),
    ("dedup_hit",              optStrToJson v.dedupHit),
    ("rewritten_decls",        toJson v.rewrittenDecls),
    ("holdout_in_hits",        toJson v.holdoutInHits),
    ("holdout_ood_hits",       toJson v.holdoutOodHits),
    ("transferred_theorems",   toJson v.transferredTheorems),
    ("nontriviality_tier",     Json.str v.nontrivialityTier),
    ("admissible",             Json.bool v.admissible),
    ("reject_reason",          optStrToJson v.rejectReason)
  ]

end MathAbstract
