/-
Closure audit for the P1Lean formalization. It is NOT part of the library.
Run it from the Lake project directory (lean/):   lake env lean ../verification/Audit.lean
Optional environment variables:
  AUDIT_DECLS  space-separated roots (default: the 29 main declarations listed in `defaultRoots`:
               the 15 of version 1.1 and the 14 of Theorem D, part (D-v2), and Corollary D′)
  AUDIT_OUT    directory for the closure listings (default: current directory)

It imports the whole library (`import P1Lean`, which imports every module) and reports:

* for each root, the full constant closure (types, definition values, theorem proofs, opaque
  values, inductive constructors/recursors) and in it
  - the axioms (required: exactly propext, Classical.choice, Quot.sound)
  - sorryAx, Lean.ofReduceBool / ofReduceNat / reduceBool / reduceNat, Lean.trustCompiler, and
    the unproved statements of `Supplementary/TheoremBStatement.lean` (forbidden)
  - opaque, partial, unsafe, @[extern], @[implemented_by] constants
  - per-package / per-module counts, and any module outside core/Mathlib(+deps)/P1Lean
* for each root `P1.X_final`: it is a theorem whose declared type is literally the constant
  `P1.Spec.X` (same universe parameters), and `P1.Spec.X` is a `def` of type `Prop`
* for the whole library (every declaration of every `P1Lean*` module, including the
  statement-only supplementary file): no `axiom` declaration, no declaration whose type or value
  mentions sorryAx, and the closure of all library declarations has no sorryAx and no axiom
  outside the three standard ones
* for each root, which P1Lean constants its *statement* depends on

The command `#p1ControlAudit` is used only by the negative controls of `reproduce-clean.sh`. They
generate a scratch module `NegControl` outside the library and a copy of this file that imports it
and ends with `#p1ControlAudit` instead of `#p1ClosureAudit`; the same functions then run on the
scratch module.
-/
import Lean
import P1Lean
import NegControl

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

def permittedAxioms : Array Name := #[``Classical.choice, ``Quot.sound, ``propext]

def defaultRoots : Array Name := #[
  `amir_shapira_tyomkyn_question, `amir_shapira_tyomkyn_quantitative,
  `ASTA_question, `ASTB_question,
  ``P1.theorem1_final, ``P1.corollary2_final, ``P1.corollary3_final, ``P1.lemma61_final,
  ``P1.lemma61_count_final, ``P1.theoremD_final, ``P1.theoremD_ramsey_final,
  ``P1.theoremD_ramseyR_final, ``P1.theoremC_final, ``P1.theoremC_littleO_final,
  ``P1.hb_le_final,
  -- Theorem D, part (D-v2), and Corollary D′ (StatementsV2/FinalV2/BridgeV2.lean)
  ``P1.theoremDv2_final, ``P1.theoremDv2_ramsey_final, ``P1.theoremDv2_ramseyR_final,
  ``P1.theoremDv2_power_final, ``P1.theoremDv2_power_nat_final,
  ``P1.theoremDv2_power_ramseyR_final,
  ``P1.BridgeV2.indep_iff_spec, ``P1.BridgeV2.indepR_iff_specR,
  ``P1.BridgeV2.indep_theoremDv2, ``P1.BridgeV2.indep_theoremDv2R,
  `amir_shapira_tyomkyn_explicit_v2, `amir_shapira_tyomkyn_quantitative_v2,
  `saveC_lt_v2_range, ``P1.admissible_mono]

/-- Roots: env var AUDIT_DECLS (space-separated full names) if set and non-empty, else the defaults. -/
def getRoots : IO (Array Name) := do
  match ← IO.getEnv "AUDIT_DECLS" with
  | some s =>
    let ws := (s.splitOn " ").filter (· ≠ "") |>.map String.toName
    return if ws.isEmpty then defaultRoots else ws.toArray
  | none => return defaultRoots

/-- Constants that must NOT be reachable from any root. -/
def forbidden : Array Name := #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat,
  `Lean.reduceBool, `Lean.reduceNat, `Lean.trustCompiler,
  `P1.Unproved.theoremB, `P1.Unproved.betaB_spec]

/-- Does the declaration's own type or value mention `sorryAx`? -/
def usesSorryDirectly (ci : ConstantInfo) : Bool :=
  let es := #[ci.type] ++ ((ci.value? (allowOpaque := true)).toArray)
  es.any (·.getUsedConstants.contains ``sorryAx)

/-- The axioms in a closure, sorted. -/
def closureAxioms (env : Environment) (s : NameSet) : Array Name :=
  sortNames (s.toArray.filter fun c => env.find? c matches some (.axiomInfo _))

/-- Report for one root; `reproduce-clean.sh` checks the key lines. -/
def auditOne (n : Name) (writeFiles : Bool := true) : CommandElabM Unit := do
  let env ← getEnv
  let s := fullClosure env #[n]
  let mut counts : Std.HashMap String Nat := {}
  let mut mods : Std.HashMap Name Nat := {}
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
    if ci matches .opaqueInfo _ then opaques := opaques.push c
    if ci.isPartial then partials := partials.push c
    if ci.isUnsafe then unsafes := unsafes.push c
    if isExtern env c then externs := externs.push c
    if (Compiler.implementedByAttr.getParam? env c).isSome then implBy := implBy.push c
    lines := lines.push s!"{c}\t{m}\t{pkg}"
  if writeFiles then
    let out := ((← IO.getEnv "AUDIT_OUT").getD ".")
    IO.FS.writeFile (System.FilePath.mk out / s!"closure-{n}.tsv") (String.intercalate "\n" lines.toList ++ "\n")
    let modLines := (mods.toList.toArray.qsort (·.1.toString < ·.1.toString)).map
      fun (m, k) => s!"{m}\t{pkgOf m}\t{k}"
    IO.FS.writeFile (System.FilePath.mk out / s!"modules-{n}.tsv") (String.intercalate "\n" modLines.toList ++ "\n")
  let axs := closureAxioms env s
  logInfo m!"closure of {n}: {s.size} constants in {mods.size} modules"
  for (k, v) in counts.toList.toArray.qsort (·.1 < ·.1) do
    let nm := (mods.toList.filter (fun (m, _) => pkgOf m == k)).length
    logInfo m!"  {k}: {v} constants, {nm} modules"
  let p1mods := (mods.toList.filter (fun (m, _) => pkgOf m == "P1Lean")).toArray.qsort (·.1.toString < ·.1.toString)
  logInfo m!"  P1Lean modules: {p1mods.map fun (m, k) => s!"{m}:{k}"}"
  let other := (mods.toList.filter (fun (m, _) => (pkgOf m).startsWith "OTHER")).toArray
  logInfo m!"  modules outside core/Mathlib(+deps)/P1Lean: {other.map (·.1)}"
  logInfo m!"axioms in closure: {axs}"
  logInfo m!"axioms exactly [Classical.choice, Quot.sound, propext]: {axs == permittedAxioms}"
  logInfo m!"unpermitted axioms in closure: {axs.filter (!permittedAxioms.contains ·)}"
  logInfo m!"forbidden constants present: {forbidden.filter s.contains}"
  logInfo m!"sorryAx in closure: {s.contains ``sorryAx}"
  logInfo m!"Lean.ofReduceBool/ofReduceNat (native_decide) in closure: {s.contains `Lean.ofReduceBool || s.contains `Lean.ofReduceNat}"
  logInfo m!"Lean.trustCompiler in closure: {s.contains `Lean.trustCompiler}"
  logInfo m!"P1Lean.Statements constants in closure: {(sortNames s.toArray).filter (fun c => modOf env c == `P1Lean.Statements)}"
  logInfo m!"P1Lean.Supplementary constants in closure: {(sortNames s.toArray).filter (fun c => (`P1Lean.Supplementary).isPrefixOf (modOf env c))}"
  logInfo m!"partial defs in closure ({partials.size}): {partials}"
  logInfo m!"unsafe constants in closure ({unsafes.size}): {unsafes}"
  logInfo m!"opaque constants in closure ({opaques.size}): {opaques}"
  logInfo m!"@[extern] constants in closure ({externs.size}): {externs}"
  logInfo m!"@[implemented_by] constants in closure ({implBy.size}): {implBy}"

/-- Scan every declaration of the modules selected by `inLib`: `axiom` declarations,
declarations whose own type or value mentions `sorryAx`, and the closure of all of them. -/
def libraryScan (label : String) (inLib : Name → Bool) (writeModules : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let mut mods : Array Name := #[]
  let mut decls : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if inLib m then
      mods := mods.push m
      decls := decls ++ env.header.moduleData[i]!.constNames
  let mut axiomDecls : Array Name := #[]
  let mut sorryDecls : Array Name := #[]
  for c in decls do
    let some ci := env.find? c | continue
    if ci matches .axiomInfo _ then axiomDecls := axiomDecls.push c
    if usesSorryDirectly ci then sorryDecls := sorryDecls.push c
  let cl := fullClosure env decls
  let axs := closureAxioms env cl
  if writeModules then
    let out := ((← IO.getEnv "AUDIT_OUT").getD ".")
    IO.FS.writeFile (System.FilePath.mk out / "library-modules.txt")
      (String.intercalate "\n" ((sortNames mods).map toString).toList ++ "\n")
  logInfo m!"{label}: {mods.size} modules, {decls.size} declarations: {sortNames mods}"
  logInfo m!"{label}: axiom declarations: {sortNames axiomDecls}"
  logInfo m!"{label}: declarations whose type or value uses sorryAx: {sortNames sorryDecls}"
  logInfo m!"{label}: closure of all declarations: {cl.size} constants"
  logInfo m!"{label}: axioms in closure: {axs}"
  logInfo m!"{label}: axioms in closure within [Classical.choice, Quot.sound, propext]: {axs.all permittedAxioms.contains}"
  logInfo m!"{label}: sorryAx in closure: {cl.contains ``sorryAx}"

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
  -- the whole library: every declaration of every P1Lean module
  libraryScan "whole library" (fun m => m.getRoot == `P1Lean) true
  -- specification check: P1.X_final is a theorem whose declared type is the constant P1.Spec.X
  for n in auditRoots do
    let s := n.getString!
    unless s.endsWith "_final" do continue
    let x := String.intercalate "_" (s.splitOn "_").dropLast
    let spec := Name.mkStr (Name.mkStr n.getPrefix "Spec") x
    match env.find? n, env.find? spec with
    | some a, some b =>
      let isThm := a matches .thmInfo _
      let isDefProp := (b matches .defnInfo _) && b.type == .sort .zero
      let sameType := a.type == mkConst spec (a.levelParams.map mkLevelParam) &&
        a.levelParams == b.levelParams
      logInfo m!"declared type of {n} is the constant {spec}: {isThm && sameType}"
      logInfo m!"{spec} is a def : Prop: {isDefProp}"
    | some _, none => logInfo m!"specification check {n}: MISSING {spec}"
    | _, _ => logInfo m!"specification check {n} vs {spec}: MISSING"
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

/-- Negative controls: the same functions applied to the scratch module `NegControl` generated by
`reproduce-clean.sh` (an `axiom`, a theorem using it, and a theorem proved by `sorry`). Each
`control:` line states the value that a working audit must print. -/
elab "#p1ControlAudit" : command => do
  let env ← getEnv
  for n in #[`NegControl.uses_bogus, `NegControl.uses_sorry] do
    unless env.contains n do throwError "control declaration {n} not found"
    auditOne n (writeFiles := false)
  let sB := fullClosure env #[`NegControl.uses_bogus]
  let sS := fullClosure env #[`NegControl.uses_sorry]
  logInfo m!"control: unpermitted axioms in closure of NegControl.uses_bogus (expect [NegControl.bogus]): {(closureAxioms env sB).filter (!permittedAxioms.contains ·)}"
  logInfo m!"control: axiom set of NegControl.uses_bogus accepted (expect false): {closureAxioms env sB == permittedAxioms}"
  logInfo m!"control: sorryAx in closure of NegControl.uses_sorry (expect true): {sS.contains ``sorryAx}"
  logInfo m!"control: axiom set of NegControl.uses_sorry accepted (expect false): {closureAxioms env sS == permittedAxioms}"
  libraryScan "control: scratch module NegControl" (fun m => m == `NegControl) false

#p1ControlAudit
#print axioms NegControl.uses_bogus
#print axioms NegControl.uses_sorry
