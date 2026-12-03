/-
P1 audit script (NOT part of the P1Lean library; it lives outside the repository).
Run from the P1Lean checkout:   lake env lean <path>/Audit.lean
(optionally AUDIT_DECLS="P1.a P1.b ..." to change the roots; default: the 11 main results)
For each main declaration it computes the full constant closure (types, definition values,
theorem proofs, opaque values, inductive constructors/recursors) and reports
  * axioms in the closure (expected: exactly propext, Classical.choice, Quot.sound)
  * sorryAx, Lean.ofReduceBool / Lean.ofReduceNat (native_decide), Lean.trustCompiler
  * opaque, partial, unsafe, @[extern], @[implemented_by] constants in the closure
  * per-package / per-module counts, and any module outside core/Mathlib(+deps)/P1Lean.
Closure listings are written to $AUDIT_OUT (default: current directory).
-/
import Lean
import P1Lean.Final

open Lean Meta Elab Command

/-- Full closure: types, definition values, theorem proofs, opaque values, inductive ctors/recs. -/
partial def fullClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut es := #[ci.type]
        match ci with
        | .defnInfo d => es := es.push d.value
        | .thmInfo t => es := es.push t.value
        | .opaqueInfo d => es := es.push d.value
        | .inductInfo i => for c in i.ctors ++ i.all do stack := c :: stack
        | .ctorInfo c => stack := c.induct :: stack
        | .recInfo r => for c in r.all do stack := c :: stack
        | .quotInfo _ => pure ()
        | .axiomInfo _ => pure ()
        for e in es do
          for c in e.getUsedConstants do
            unless seen.contains c do stack := c :: stack
  return seen

def pkgOf (mod : Name) : String :=
  match mod.getRoot.toString with
  | "Init" | "Std" | "Lean" | "Lake" => "core (Init/Std/Lean)"
  | "Mathlib" => "Mathlib"
  | "Batteries" => "Batteries"
  | "Aesop" | "Qq" | "ProofWidgets" | "Plausible" | "LeanSearchClient" | "ImportGraph" =>
      "other Mathlib deps"
  | "P1Lean" => "P1Lean"
  | s => s!"OTHER ({s})"

def modOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«<current file>»

def sortNames (a : Array Name) : Array Name := a.qsort (·.toString < ·.toString)

def defaultRoots : Array Name := #[
  ``P1.theorem1_final, ``P1.corollary2_final, ``P1.corollary3_final, ``P1.lemma61_final,
  ``P1.lemma61_count_final, ``P1.theoremD_final, ``P1.theoremD_ramsey_final,
  ``P1.theoremD_ramseyR_final, ``P1.theoremC_final, ``P1.theoremC_littleO_final,
  ``P1.hb_le_final]

/-- Roots: env var AUDIT_DECLS (space-separated full names) if set and non-empty, else the defaults. -/
def getRoots : IO (Array Name) := do
  match ← IO.getEnv "AUDIT_DECLS" with
  | some s =>
    let ws := (s.splitOn " ").filter (· ≠ "") |>.map String.toName
    return if ws.isEmpty then defaultRoots else ws.toArray
  | none => return defaultRoots

/-- Constants that must NOT be reachable (the intentionally unproved statements). -/
def forbidden : Array Name := #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat,
  `Lean.reduceBool, `Lean.reduceNat, `Lean.trustCompiler,
  `P1.theoremB, `P1.betaB_spec, `P1.theorem1, `P1.corollary2, `P1.corollary3, `P1.lemma61,
  `P1.lemma61_count, `P1.theoremD, `P1.theoremD_ramsey, `P1.theoremD_ramseyR, `P1.theoremC,
  `P1.theoremC_littleO, `P1.hb_le]

def auditOne (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := fullClosure env #[n]
  let mut counts : Std.HashMap String Nat := {}
  let mut mods : Std.HashMap Name Nat := {}
  let mut axs : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut partials : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut externs : Array Name := #[]
  let mut implBy : Array Name := #[]
  let mut lines : Array String := #[]
  for c in sortNames s.toArray do
    let some ci := env.find? c | logWarning m!"constant {c} referenced but not in environment"
    let m := modOf env c
    let pkg := pkgOf m
    counts := counts.insert pkg (counts.getD pkg 0 + 1)
    mods := mods.insert m (mods.getD m 0 + 1)
    if ci matches .axiomInfo _ then axs := axs.push c
    if ci matches .opaqueInfo _ then opaques := opaques.push c
    if ci.isPartial then partials := partials.push c
    if ci.isUnsafe then unsafes := unsafes.push c
    if isExtern env c then externs := externs.push c
    if (Compiler.implementedByAttr.getParam? env c).isSome then implBy := implBy.push c
    lines := lines.push s!"{c}\t{m}\t{pkg}"
  let out := ((← IO.getEnv "AUDIT_OUT").getD ".")
  IO.FS.writeFile (System.FilePath.mk out / s!"closure-{n}.tsv") (String.intercalate "\n" lines.toList ++ "\n")
  let modLines := (mods.toList.toArray.qsort (·.1.toString < ·.1.toString)).map
    fun (m, k) => s!"{m}\t{pkgOf m}\t{k}"
  IO.FS.writeFile (System.FilePath.mk out / s!"modules-{n}.tsv") (String.intercalate "\n" modLines.toList ++ "\n")
  logInfo m!"closure of {n}: {s.size} constants in {mods.size} modules"
  for (k, v) in counts.toList.toArray.qsort (·.1 < ·.1) do
    let nm := (mods.toList.filter (fun (m, _) => pkgOf m == k)).length
    logInfo m!"  {k}: {v} constants, {nm} modules"
  let p1mods := (mods.toList.filter (fun (m, _) => pkgOf m == "P1Lean")).toArray.qsort (·.1.toString < ·.1.toString)
  logInfo m!"  P1Lean modules: {p1mods.map fun (m, k) => s!"{m}:{k}"}"
  let other := (mods.toList.filter (fun (m, _) => (pkgOf m).startsWith "OTHER")).toArray
  logInfo m!"  modules outside core/Mathlib(+deps)/P1Lean: {other.map (·.1)}"
  logInfo m!"axioms in closure: {sortNames axs}"
  logInfo m!"axioms exactly [Classical.choice, Quot.sound, propext]: {sortNames axs == #[``Classical.choice, ``Quot.sound, ``propext]}"
  logInfo m!"forbidden constants present: {forbidden.filter s.contains}"
  logInfo m!"sorryAx in closure: {s.contains ``sorryAx}"
  logInfo m!"Lean.ofReduceBool/ofReduceNat (native_decide) in closure: {s.contains `Lean.ofReduceBool || s.contains `Lean.ofReduceNat}"
  logInfo m!"Lean.trustCompiler in closure: {s.contains `Lean.trustCompiler}"
  logInfo m!"P1Lean.Statements constants in closure: {(sortNames s.toArray).filter (fun c => modOf env c == `P1Lean.Statements)}"
  logInfo m!"partial defs in closure ({partials.size}): {partials}"
  logInfo m!"unsafe constants in closure ({unsafes.size}): {unsafes}"
  logInfo m!"opaque constants in closure ({opaques.size}): {opaques}"
  logInfo m!"@[extern] constants in closure ({externs.size}): {externs}"
  logInfo m!"@[implemented_by] constants in closure ({implBy.size}): {implBy}"

elab "#p1ClosureAudit" : command => do
  let auditRoots ← getRoots
  logInfo m!"audit roots: {auditRoots}"
  for n in auditRoots do
    unless (← getEnv).contains n do throwError "audit root {n} not found in environment"
  for n in auditRoots do auditOne n
  let env ← getEnv
  let u := fullClosure env auditRoots
  logInfo m!"union closure of all {auditRoots.size} main declarations: {u.size} constants"
  let p1 := (sortNames u.toArray).filter (fun c => pkgOf (modOf env c) == "P1Lean")
  logInfo m!"P1Lean constants in union closure: {p1.size}"
  -- P1Lean declarations whose own type/value mention sorryAx directly (expect: only Statements.lean)
  let mut withSorry : Array Name := #[]
  for (c, ci) in env.constants.toList do
    if pkgOf (modOf env c) == "P1Lean" then
      let es := #[ci.type] ++ ((ci.value? (allowOpaque := true)).toArray)
      if es.any (·.getUsedConstants.contains ``sorryAx) then withSorry := withSorry.push c
  logInfo m!"P1Lean declarations (whole library) that use sorryAx directly: {sortNames withSorry}"
  logInfo m!"  of which in the union closure: {withSorry.filter u.contains}"
  -- the proved types must be syntactically identical (Expr ==, same universe params) to Statements.lean
  for n in auditRoots do
    let s := n.getString!
    unless s.endsWith "_final" do continue
    let stmt := Name.mkStr n.getPrefix (String.intercalate "_" (s.splitOn "_").dropLast)
    match env.find? n, env.find? stmt with
    | some a, some b =>
      logInfo m!"type of {n} == type of {stmt} ({modOf env stmt}): {a.type == b.type && a.levelParams == b.levelParams}"
    | some _, none => logInfo m!"type comparison {n}: no Statements counterpart {stmt}"
    | _, _ => logInfo m!"type comparison {n} vs {stmt}: MISSING"
  -- constants mentioned in each root's STATEMENT (type), transitively through definitions, that
  -- come from P1Lean modules (a self-contained statement should mention none)
  for n in auditRoots do
    let some ci := env.find? n | continue
    let direct := sortNames (ci.type.getUsedConstants.filter fun c => pkgOf (modOf env c) == "P1Lean")
    let tcl := fullClosure env ci.type.getUsedConstants
    let viaDefs := (sortNames tcl.toArray).filter fun c =>
      pkgOf (modOf env c) == "P1Lean" && !(env.find? c matches some (.thmInfo _))
    logInfo m!"statement of {n}: P1Lean constants used directly: {direct}"
    logInfo m!"statement of {n}: P1Lean non-theorem constants reachable through the statement's definitions ({viaDefs.size}): {viaDefs}"
    logInfo m!"statement of {n}: modules outside core/Mathlib(+deps) reachable from the statement: {(sortNames tcl.toArray).filter (fun c => let p := pkgOf (modOf env c); p != "Mathlib" && p != "core (Init/Std/Lean)" && p != "Batteries" && p != "other Mathlib deps") |>.map (modOf env ·) |>.toList.eraseDups}"
  -- negative control: the traversal must find sorryAx in the closure of the sorry'd statements
  for n in #[`P1.theorem1, `P1.theoremD, `P1.theoremB] do
    logInfo m!"negative control: sorryAx in closure of {n} (expect true): {(fullClosure env #[n]).contains ``sorryAx}"

/-! ### Axioms (kernel-level report of Lean itself) -/
#print axioms P1.theorem1_final
#print axioms P1.corollary2_final
#print axioms P1.corollary3_final
#print axioms P1.lemma61_final
#print axioms P1.lemma61_count_final
#print axioms P1.theoremD_final
#print axioms P1.theoremD_ramsey_final
#print axioms P1.theoremD_ramseyR_final
#print axioms P1.theoremC_final
#print axioms P1.theoremC_littleO_final
#print axioms P1.hb_le_final

/-! ### Statements -/
#check @P1.theorem1_final
#check @P1.corollary2_final
#check @P1.corollary3_final
#check @P1.lemma61_final
#check @P1.lemma61_count_final
#check @P1.theoremD_final
#check @P1.theoremD_ramsey_final
#check @P1.theoremD_ramseyR_final
#check @P1.theoremC_final
#check @P1.theoremC_littleO_final
#check @P1.hb_le_final

/-! ### Dependency closures -/
#p1ClosureAudit
