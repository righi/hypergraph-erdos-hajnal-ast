# Reproducing the Lean verification

This repository, https://github.com/righi/hypergraph-erdos-hajnal-ast, contains the Lean 4
formalization in `lean/` (Lake project, library `P1Lean`). Two ways to check it:

- **Quick check** (§1): build in your own checkout and print the axioms. A few minutes with the
  Mathlib cache.
- **Clean-room check** (§2): `reproduce-clean.sh` starts from nothing. It installs elan and the
  pinned toolchain into a fresh directory, clones the repository at the release tag, downloads
  the Mathlib cache, builds, scans the sources, audits every closure and the whole library,
  exports the main declarations, re-checks them with the independent kernel nanoda, and runs
  negative controls that every check must reject.

The paper builds with `make -C paper` (needs `latexmk` and a TeX distribution). It produces
`paper/entropy-defect-blowup-AST.pdf` and the supplementary note `paper/supplement-theorem-B.pdf`.

## 1. Quick check

Requires [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.37.0-rc1`)
is selected by `lean/lean-toolchain`.

```bash
git clone https://github.com/righi/hypergraph-erdos-hajnal-ast.git
cd hypergraph-erdos-hajnal-ast/lean
lake exe cache get              # Mathlib build cache (about 9,100 files)
lake build                      # ~18k jobs; only the 22 P1Lean modules are compiled
lake env lean P1Lean/AST.lean   # prints the #print axioms lines
```

Expected:
- `lake build` ends with `Build completed successfully` and prints **no**
  `declaration uses 'sorry'` warning. The remaining warnings are Mathlib's "consider adding
  `module`" notices and linter/deprecation warnings in `Lemma61.lean`.
- `lake env lean P1Lean/AST.lean` prints 23 lines, one per `#print axioms` command in the file:
  the top-level theorems `amir_shapira_tyomkyn_question` and `amir_shapira_tyomkyn_quantitative`,
  the `ASTA_*`/`ASTB_*` theorems and the bridge lemmas. Every line ends with
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- `lake env lean P1Lean/Final.lean` prints 11 such lines, one per `P1.*_final` theorem;
  `lake env lean P1Lean/FinalV2.lean` prints 6 (Theorem D, part (D-v2), and Corollary D′), and
  `lake env lean P1Lean/BridgeV2.lean` prints 8.
- From `lean/`, `lake env lean ../verification/Audit.lean` runs the closure audit (§3) of the 29
  main declarations, about one minute and 7.5 GB of memory.

## 2. Clean-room check

### 2.1 Prerequisites

| item | needed |
|---|---|
| OS | x86-64 Linux with glibc |
| tools | `bash`, `git`, `curl`, `tar`, `python3`, `flock`, `sha256sum`, GNU `/usr/bin/time`. The default memory capper also needs `systemd-run --user` |
| RAM | 16 GB is probably enough (not tested). Largest single process: 7.6 GB (the audit `lean`). Largest cgroup peak: 9.7 GB (`cache get`, mostly page cache) |
| disk | about 13 GB in `WORKDIR` |
| time | about 5 min wall on a 48-core machine. Most of it is downloads: toolchain about 1:05, Mathlib cache about 1:27 |
| network | GitHub (elan release, Lean release via elan, the Lake package clones pinned in `lake-manifest.json`) and `cache.mathlib.org`. Nothing else |

### 2.2 Commands

The script needs only itself and `Audit.lean` next to it; it clones everything else.

```bash
git clone https://github.com/righi/hypergraph-erdos-hajnal-ast.git
cd hypergraph-erdos-hajnal-ast/verification
WORKDIR=/var/tmp/aste-verify bash reproduce-clean.sh 2>&1 | tee /var/tmp/aste-verify.log
```

Defaults:
- `REPO_URL=https://github.com/righi/hypergraph-erdos-hajnal-ast.git`
- `REPO_REF=preprint-v2` (the annotated release tag). Step 0 records the tag object, the tagger,
  the commit, the root tree and the tree of `lean/` in `ref.txt`.
- `EXPECTED_LEAN_TREE=ef791a7b6dd89c6f85141b017da4a8205bfd2315`: the git tree hash of `lean/` in
  `preprint-v2` (`git rev-parse preprint-v2:lean`). The script stops if the checked-out `lean/`
  has another tree. This pins exactly the verified sources (every file under `lean/`, by
  content), independently of any commit hash, so it can be stored in the repository itself.
  Set `EXPECTED_LEAN_TREE=` (empty) to record the tree without checking it.
- `EXPECTED_COMMIT` (optional, empty by default): if set, the script also stops unless
  `REPO_REF` resolves to this commit. The release commit hash is deliberately not stored in the
  repository, since storing it would change the commit. It is published by the tag and recorded
  in the Zenodo archive (`MANIFEST.txt`, archive file name) and in the post-release run in
  `VERIFICATION.md`. To pin it yourself, e.g.
  `EXPECTED_COMMIT=$(git rev-parse 'preprint-v2^{commit}') WORKDIR=/var/tmp/aste-verify bash reproduce-clean.sh`.
  (The earlier tag `preprint-v1` = `1f1cfb81d971f5dccb86d6e9fe9dc5bf77306754` has only the first 15 declarations; to
  check it, use the version of this script in that tag.)
- `LEAN_SUBDIR=lean`, `EXPORT_MODULE=P1Lean` (the library root), and `EXPORT_DECLS` = the 29 main
  declarations:
  - `amir_shapira_tyomkyn_question`, `amir_shapira_tyomkyn_quantitative` (self-contained statements)
  - `ASTA_question`, `ASTB_question` (the two independent formalizations of the question, proved)
  - `P1.theorem1_final`, `P1.corollary2_final`, `P1.corollary3_final`, `P1.lemma61_final`,
    `P1.lemma61_count_final`, `P1.theoremD_final`, `P1.theoremD_ramsey_final`,
    `P1.theoremD_ramseyR_final`, `P1.theoremC_final`, `P1.theoremC_littleO_final`, `P1.hb_le_final`
  - Theorem D, part (D-v2), and Corollary D′: `P1.theoremDv2_final`, `P1.theoremDv2_ramsey_final`,
    `P1.theoremDv2_ramseyR_final`, `P1.theoremDv2_power_final`, `P1.theoremDv2_power_nat_final`,
    `P1.theoremDv2_power_ramseyR_final`
  - the second statement of (D-v2) and its equivalence: `P1.BridgeV2.indep_iff_spec`,
    `P1.BridgeV2.indepR_iff_specR`, `P1.BridgeV2.indep_theoremDv2`, `P1.BridgeV2.indep_theoremDv2R`
  - `amir_shapira_tyomkyn_explicit_v2`, `amir_shapira_tyomkyn_quantitative_v2` (self-contained
    statements of (D-v2) and Corollary D′), `saveC_lt_v2_range`, `P1.admissible_mono`

Other settings:
- To check another branch or commit: `REPO_REF=main` (or a commit hash), optionally with
  `EXPECTED_COMMIT` to pin it. The `EXPECTED_LEAN_TREE` check still applies, so any commit with
  the frozen `lean/` tree passes it.
- Memory capping: by default every heavy step runs in `systemd-run --user --scope` with
  `MemoryMax=$CAP_MEM` (default 32G), no swap, 16 cores, nice 10. Without systemd user scopes use
  `CAPPER=none` (no cap; `memory.peak` is then not measured) or `CAPPER=/path/to/wrapper`, which
  is called as `wrapper <mem> <cmd...>`.
- `SLOTS` (concurrent `lean` compilations, default 12), `NANODA_THREADS` (default 16).
- `INDEP_A_ORIG`, `INDEP_B_ORIG`: if you have the original `AST/Question.lean` files of the two
  independent formalizations, step c diffs them against `P1Lean/Independent/{A,B}.lean`.
- To check an additional theorem, add it to `EXPORT_DECLS` (`EXPORT_MODULE` must be a module that
  imports all declarations; the default `P1Lean` imports every module). The axiom check, closure audit, export, nanoda's
  `pp_declars` and the summary all use this list.

`WORKDIR` must be absent, empty, or a previous run of the script. The script resumes: each step
writes a stamp in `$WORKDIR/stamps/` and a re-run skips finished steps. To redo a step, delete its
stamp and those of all later steps.

### 2.3 Steps

Any failed check stops the script with `FAIL: …` and a nonzero exit status.

| step | action |
|---|---|
| 0 | `git clone $REPO_URL`, check out `$REPO_REF`; record tag object, commit and trees in `ref.txt`. Checks: tree of `lean/` = `$EXPECTED_LEAN_TREE` (if set); `HEAD = $EXPECTED_COMMIT` (if set); the clone has no `.lake`; `lean-toolchain` = `leanprover/lean4:v4.37.0-rc1`; the Mathlib pin in `lakefile.toml` = `31ce06ea…` |
| a | Download elan `v4.4.0` into a fresh `ELAN_HOME=$WORKDIR/elan`; `elan toolchain install leanprover/lean4:v4.37.0-rc1`; a throttled view of the toolchain in which `lean` is a flock-semaphore wrapper |
| b | `lake exe cache get`, `lake build` (default target `P1Lean`, which imports every module), `lake build $EXPORT_MODULE`. Fails on **any** `declaration uses 'sorry'` warning and on any change to the tracked tree |
| c | Source scan of every `.lean` file of the Lake project (tracked or not, excluding only `.lake/`). Comments, docstrings and string literals are blanked out first; then **any** of the tokens `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `skipKernelTC`, `implemented_by`, `extern`, `unsafe`, `addDecl` in code fails the run. No file is exempt. Also lists (informational) raw `grep` hits including comments, every `set_option`, and the hashes of `Independent/{A,B}.lean` |
| d | Generated `AxiomCheck.lean`: `#print axioms` and `#check` for each declaration; each must be exactly `[propext, Classical.choice, Quot.sound]`. Then `Audit.lean` (§3) and its required lines; the modules it scanned must be exactly the `P1Lean*.lean` files of the source tree |
| e | `lake env leanexport $EXPORT_MODULE -- $EXPORT_DECLS > p1.ndjson`; `nanoda_bin` with permitted axioms `propext`, `Classical.choice`, `Quot.sound`, **`unpermitted_axiom_hard_error: true`**, `pp_declars` = all `EXPORT_DECLS`. Requires exit status 0, the line `Checked N declarations with no errors`, and every declaration printed back as a `theorem` |
| n | Negative controls (§2.4) |
| h | sha256 of the export, `nanoda_bin`, `lean`, `lake`, `leanexport`, `libleanshared.so`, elan and its tarball, the audit and control inputs, every tracked source file, the P1Lean oleans; per git package: manifest revision, HEAD (asserted equal), tree hash, sha256 of `git ls-tree -r HEAD`, clean/dirty |
| s | `out/summary.txt`, `out/timings.tsv` (one row per step: wall, user, sys, max RSS, cgroup peak, exit status), `$WORKDIR/evidence/` with the files to archive, and its sanitized copy `$WORKDIR/evidence-sanitized/` |

**Isolation.** Every heavy command runs as
`CAPPER env -i HOME=$WORKDIR/home XDG_CACHE_HOME=… MATHLIB_CACHE_DIR=… ELAN_HOME=$WORKDIR/elan PATH=$WORKDIR/tc/bin:/usr/local/bin:/usr/bin:/bin …`,
so no user-level elan, Lake artifact cache, Mathlib cache or `LAKE_*` variable is read.

### 2.4 Negative controls (step n)

Step n writes a scratch module `$WORKDIR/controls/NegControl.lean`, outside the library:

```lean
/- Negative-control scratch module generated by reproduce-clean.sh; NOT part of the library.
   A `sorry` or an axiom mentioned in a comment, like this one, must not be reported. -/
namespace NegControl
axiom bogus : False
theorem uses_bogus : 1 = 2 := absurd bogus id
theorem uses_sorry : False := sorry
end NegControl
```

and runs each check on it. **Each control must be rejected; a control that passes fails the run.**

| control | required result |
|---|---|
| 1 build | compiling it prints exactly one `declaration uses 'sorry'` warning (the pattern step b checks for) |
| 2 source scan | exactly two hits, `axiom` at line 4 and `sorry` at line 6; the words in the comment are not reported |
| 3 audit | a copy of `Audit.lean` importing `NegControl` and ending with `#p1ControlAudit` (same closure and library-scan functions as step d) reports: unpermitted axiom `NegControl.bogus` in the closure of `uses_bogus`; `sorryAx` in the closure of `uses_sorry`; neither axiom set accepted; the module scan finds the axiom declaration `NegControl.bogus` and the sorry-using declaration `NegControl.uses_sorry`; `#print axioms` gives `[NegControl.bogus]` and `[sorryAx]` |
| 4 nanoda | `leanexport NegControl -- NegControl.uses_bogus` (and `-- NegControl.uses_sorry`), checked with the same nanoda configuration as step e: nonzero exit status, an error naming the axiom (`unpermitted axiom "NegControl.bogus"`, resp. `"sorryAx"`), no success line |

### 2.5 Outputs

- `$WORKDIR/logs/<step>.{log,time,peak}`: output, `/usr/bin/time -v`, cgroup `memory.peak`
  (bytes); `steps.log`.
- `$WORKDIR/out/`: `summary.txt`, `timings.tsv`, `hashes.txt`, `axioms.out`, `audit.out`,
  `audit/{closure,modules}-*.tsv`, `audit/library-modules.txt`, `export/p1.ndjson`,
  `nanoda/{nanoda.json,pp.txt}`, `controls.txt`, `build-report.txt`, `source-scan.txt`,
  `independent-copies.txt`.
- `$WORKDIR/evidence/`: the subset archived in `verification/` for a recorded run (everything
  except the 180 MB export; closure listings as `closures.tar.gz`).
- `$WORKDIR/evidence-sanitized/`: the same files with the absolute work directory written
  `$WORKDIR`, the script directory `$SCRIPT_DIR`, and a `file://` `REPO_URL` (local mirror)
  written `file://$MIRROR (local mirror of the repository)`; `closures.tar.gz` is unchanged.
  This is the copy to commit.

## 3. What each check establishes, and what it does not

- **Build (b).** Lean's kernel checks every P1Lean declaration from source on your machine, and
  no declaration uses `sorry`. *Not covered:* Mathlib and its dependencies come from the Mathlib
  cache as oleans; nanoda re-checks the part that is used.
- **Source scan (c).** No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`,
  `implemented_by`, … in the code of any `.lean` file. A syntactic check; the closure audit and
  nanoda are the semantic ones.
- **`#print axioms` (d).** Only the three standard axioms, so no `sorryAx`, no `ofReduceBool` and
  no custom axiom. *Trusts* the elaborator's environment.
- **Closure audit (d, `Audit.lean`).** Imports the whole library and traverses every constant
  reachable from each root's type and proof (definition values, theorem proofs, opaque values,
  inductive constructors and recursors' mutual blocks). For each root it reports the axioms
  (required: exactly the three), the forbidden constants (`sorryAx`, `ofReduce*`, `reduce*`,
  `trustCompiler`, and the unproved statements `P1.Unproved.theoremB`/`betaB_spec`), any constant
  of `P1Lean.Supplementary`, opaque/partial/unsafe/`@[extern]`/`@[implemented_by]` constants,
  counts per package and module, and the P1Lean constants its *statement* depends on. Further:
  - **Specification check.** Each `P1.X_final` is a theorem whose declared type is literally the
    constant `P1.Spec.X` (same universe parameters), and `P1.Spec.X` is a `def` of type `Prop`.
    So the kernel-checked type is the specification in `Statements.lean` or `StatementsV2.lean`,
    not a restatement.
  - **Whole-library scan.** Every declaration of every `P1Lean*` module, including the
    statement-only `Supplementary/TheoremBStatement.lean`: no `axiom` declaration, no
    declaration whose type or value mentions `sorryAx`, and the closure of all of them contains
    no `sorryAx` and no axiom besides the three.
  - **Negative controls (n).** The same functions flag an axiom and a `sorry` in a scratch module.
- **nanoda (e).** An independent type checker written in Rust. It re-checks every declaration
  of the exported closure, Mathlib included, with only the three axioms permitted (an
  unpermitted axiom is a hard error; see control 4), and prints the statements back from the
  export. *Trusts* the exporter (`leanexport`).
- **What none of this establishes.** That the definitions say what the paper means:
  - `Defs.lean`, `Statements.lean` and `StatementsV2.lean`: the mapping is documented in
    `lean/P1Lean/STATEMENTS.md`.
  - The `ASTA`/`ASTB` formalizations: reading notes in `docs/independent/` and the comparison
    in `lean/P1Lean/AST_AUDIT.md`.

  - The second statement of (D-v2), `ASTv2Indep.TheoremDv2` (`IndependentV2/Statement.lean`), is
    proved equivalent to the specification; the comparison is in `STATEMENTS.md` and `AST_AUDIT.md` §7.

  The four `amir_shapira_tyomkyn_*` statements use only Mathlib notions; read them in
  `nanoda-pp.txt` of the evidence.

## 4. Earlier runs

The recorded runs and their results are listed in `VERIFICATION.md`. Earlier runs on the
development tags used earlier versions of the script (with the Lake project at the repository
root); they are archived privately and available on request.

## Notes

- **Default settings.** The repository is public, so the defaults work as they are: `REPO_URL` is the GitHub https URL and `REPO_REF` is the tag `preprint-v2`. Add `EXPECTED_COMMIT=642e108b5c4fc044656cd40c0cc96f04aa746b89` (the commit of the tag) if you want the commit pinned as well.
- **Runs recorded before the public release.** These set `REPO_REF` to a commit, because the tag did not yet exist. The repository was still private, so they cloned from a local `git clone --mirror` passed as `REPO_URL=file://<mirror>`. An offline run can do the same.
- **Outer `env -i` with a systemd memory cap.** If you start the script itself under `env -i` and use the systemd memory cap, pass through `XDG_RUNTIME_DIR` and `DBUS_SESSION_BUS_ADDRESS`.
- **Evidence paths.** `$WORKDIR/evidence/` contains absolute paths; commit `$WORKDIR/evidence-sanitized/` instead (written by step s; earlier versions of the script lacked it, and `evidence-final/` and `evidence-v2-prerelease/` were sanitized by hand in the same way).
