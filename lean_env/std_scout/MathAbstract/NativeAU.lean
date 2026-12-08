import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import MathAbstract.Sexp

namespace MathAbstract.NativeAU

open Lean MathAbstract

/-- State for Plotkin syntactic anti-unification (`lgg`) over canonical S-expressions. -/
structure AuState where
  holeMap : Std.HashMap (Sexp × Sexp) String := {}
  nextHole : Nat := 0

/-- Pairwise Plotkin least-general generalization (LGG) of two S-expressions. -/
partial def antiUnifyCore (a b : Sexp) (st : AuState) (maxHoles : Nat) : (Option Sexp × AuState) :=
  if a == b then (some a, st)
  else
    match a, b with
    | .list xs, .list ys =>
      if xs.size == ys.size && xs.size >= 2 && xs[0]! == ys[0]! then
        -- Keep head tag identical, anti-unify children
        let rec go (i : Nat) (acc : Array Sexp) (cur : AuState) : (Option (Array Sexp) × AuState) :=
          if i >= xs.size then (some acc, cur)
          else
            let (res?, nextSt) := antiUnifyCore xs[i]! ys[i]! cur maxHoles
            match res? with
            | none => (none, nextSt)
            | some child => go (i + 1) (acc.push child) nextSt
        let (children?, st') := go 1 #[xs[0]!] st
        match children? with
        | some arr => (some (.list arr), st')
        | none => (none, st')
      else
        mkHole a b st maxHoles
    | _, _ => mkHole a b st maxHoles
where
  mkHole (a b : Sexp) (st : AuState) (maxHoles : Nat) : (Option Sexp × AuState) :=
    match st.holeMap[(a, b)]? with
    | some h => (some (Sexp.mkSlot h), st)
    | none =>
      if st.nextHole >= maxHoles then (none, st)
      else
        let h := s!"h{st.nextHole}"
        let st' := { holeMap := st.holeMap.insert (a, b) h, nextHole := st.nextHole + 1 }
        (some (Sexp.mkSlot h), st')

def antiUnify (a b : Sexp) (maxHoles : Nat := 6) : Option (Sexp × Nat) :=
  let (res?, st) := antiUnifyCore a b {} maxHoles
  match res? with
  | some pat =>
    -- Filter out degenerate bare-hole patterns `(slot h0)`
    match pat with
    | .list #[.atom "slot", _] => none
    | _ => some (pat, st.nextHole)
  | none => none

/-- Match a pattern (with `(slot hK)` holes) against a concrete S-expression. -/
partial def matchPattern (pat target : Sexp) (subst : Std.HashMap String Sexp := {}) : Option (Std.HashMap String Sexp) :=
  match pat with
  | .list #[.atom "slot", .atom h] =>
    if h.startsWith "h" then
      match subst[h]? with
      | some prev => if prev == target then some subst else none
      | none => some (subst.insert h target)
    else
      if pat == target then some subst else none
  | .atom _ => if pat == target then some subst else none
  | .list pxs =>
    match target with
    | .list txs =>
      if pxs.size != txs.size then none
      else
        let rec go (i : Nat) (cur : Std.HashMap String Sexp) : Option (Std.HashMap String Sexp) :=
          if i >= pxs.size then some cur
          else
            match matchPattern pxs[i]! txs[i]! cur with
            | some next => go (i + 1) next
            | none => none
        go 0 subst
    | _ => none

/-- Extract top-level meaningful compound subterms from an S-expression (bounded depth). -/
partial def extractSubterms (s : Sexp) (depth : Nat := 0) (maxDepth : Nat := 4) : Array Sexp :=
  if depth > maxDepth then #[]
  else
    let sz := Sexp.treeSize s
    let self := if sz >= 5 && sz <= 120 then #[s] else #[]
    match s with
    | .atom _ => #[]
    | .list xs =>
      xs.foldl (init := self) fun acc x => acc ++ extractSubterms x (depth + 1) maxDepth

structure CliConfig where
  exportPath   : String := ""
  outPath      : String := ""
  maxDecls     : Nat := 4000
  minSupport   : Nat := 3
  maxArity     : Nat := 6
  bucketCap    : Nat := 32
  deriving Repr

def parseArgs (args : List String) : Except String CliConfig := do
  let mut cfg : CliConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--export" :: v :: tl => cfg := { cfg with exportPath := v }; rest := tl
    | "--out" :: v :: tl => cfg := { cfg with outPath := v }; rest := tl
    | "--max-decls" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with maxDecls := n }; rest := tl
      | none => throw s!"invalid --max-decls: {v}"
    | "--min-support" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with minSupport := n }; rest := tl
      | none => throw s!"invalid --min-support: {v}"
    | "--max-arity" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with maxArity := n }; rest := tl
      | none => throw s!"invalid --max-arity: {v}"
    | flag :: _ => throw s!"unknown or incomplete flag: {flag}"
    | [] => break
  if cfg.exportPath.isEmpty then throw "missing required --export"
  if cfg.outPath.isEmpty then throw "missing required --out"
  return cfg

def runNativeAU (cfg : CliConfig) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let lines ← IO.FS.lines cfg.exportPath
  let mut parsed : Array (String × String × Sexp) := #[]
  for line in lines do
    if parsed.size >= cfg.maxDecls then break
    let s := trimStr line
    if !s.isEmpty then
      match Json.parse s >>= fromJson? (α := ExportRecord) with
      | .ok r =>
        match Sexp.parse r.proofC0C4Sexp with
        | .ok sexpr => parsed := parsed.push (r.declName, r.module, sexpr)
        | .error _ => pure ()
      | .error _ => pure ()
  let tParse ← IO.monoMsNow

  -- Bucket extracted subterms by (outerHead, childCount)
  let mut buckets : Std.HashMap (String × Nat) (Array (String × String × Sexp)) := {}
  let mut totalSubterms : Nat := 0
  for (dName, modName, sexpr) in parsed do
    let subs := extractSubterms sexpr
    let mut seenLocal : Std.HashSet Sexp := {}
    for sub in subs do
      if !seenLocal.contains sub then
        seenLocal := seenLocal.insert sub
        totalSubterms := totalSubterms + 1
        let hd := Sexp.outerHead sub
        let ar := match sub with | .list xs => xs.size | _ => 0
        let key := (hd, ar)
        let arr := buckets[key]?.getD #[]
        buckets := buckets.insert key (arr.push (dName, modName, sub))
  let tBucket ← IO.monoMsNow

  -- Pairwise anti-unification inside each bucket (capped at bucketCap seeds per bucket)
  let mut candPats : Std.HashMap Sexp (Nat × Nat × Nat) := {} -- pattern -> (arity, supportDecls, supportMods)
  let mut pairChecks : Nat := 0
  for (_, entries) in buckets.toList do
    if entries.size >= cfg.minSupport then
      let lim := min cfg.bucketCap entries.size
      let mut localPats : Std.HashSet Sexp := {}
      for i in [0:lim] do
        for j in [i + 1 : lim] do
          let (d1, _, s1) := entries[i]!
          let (d2, _, s2) := entries[j]!
          if d1 != d2 then
            pairChecks := pairChecks + 1
            if let some (pat, arity) := antiUnify s1 s2 cfg.maxArity then
              if Sexp.treeSize pat >= 5 && !localPats.contains pat then
                localPats := localPats.insert pat
                -- Count support across entire bucket
                let mut supDecls : Std.HashSet String := {}
                let mut supMods : Std.HashSet String := {}
                for (dn, mn, sub) in entries do
                  if (matchPattern pat sub).isSome then
                    supDecls := supDecls.insert dn
                    supMods := supMods.insert mn
                if supDecls.size >= cfg.minSupport then
                  candPats := candPats.insert pat (arity, supDecls.size, supMods.size)

  let tDone ← IO.monoMsNow
  let mut topList : Array (Sexp × Nat × Nat × Nat) := #[]
  for (pat, (ar, sd, sm)) in candPats.toList do
    topList := topList.push (pat, ar, sd, sm)
  topList := topList.qsort fun (p1, _, s1, _) (p2, _, s2, _) =>
    (Sexp.treeSize p1 * s1) > (Sexp.treeSize p2 * s2)
  let top20 := topList.extract 0 (min 20 topList.size)

  let topJson := Json.arr <| top20.map fun (pat, ar, sd, sm) =>
    Json.mkObj [
      ("pattern_sexp", Json.str pat.render),
      ("arity", toJson ar),
      ("pattern_tree_nodes", toJson (Sexp.treeSize pat)),
      ("support_decls", toJson sd),
      ("support_modules", toJson sm)
    ]

  let report := Json.mkObj [
    ("engine", Json.str "lean_native_au"),
    ("decls_loaded", toJson parsed.size),
    ("subterms_indexed", toJson totalSubterms),
    ("buckets", toJson buckets.size),
    ("pair_checks", toJson pairChecks),
    ("patterns_found", toJson candPats.size),
    ("parse_ms", toJson (tParse - t0)),
    ("bucket_ms", toJson (tBucket - tParse)),
    ("au_ms", toJson (tDone - tBucket)),
    ("total_ms", toJson (tDone - t0)),
    ("top_patterns", topJson)
  ]

  if let some parent := (System.FilePath.mk cfg.outPath).parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile cfg.outPath report.pretty
  IO.println s!"[native_au] decls={parsed.size} subterms={totalSubterms} buckets={buckets.size} pairs={pairChecks} patterns={candPats.size} total_ms={tDone - t0}"
  return 0

end MathAbstract.NativeAU

def main (args : List String) : IO UInt32 := do
  match MathAbstract.NativeAU.parseArgs args with
  | .error msg =>
    IO.eprintln s!"native_au usage error: {msg}"
    IO.eprintln "Usage: native_au --export <export.jsonl> --out <native_au_metrics.json> [--max-decls N] [--min-support 3]"
    return 2
  | .ok cfg =>
    MathAbstract.NativeAU.runNativeAU cfg
