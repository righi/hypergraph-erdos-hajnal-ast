# Reproducing the P1 Lean verification from a clean environment

This builds the P1 formalization (`P1Lean`) from public sources plus the P1Lean repository alone.
It then checks the main declarations independently.

**Default target: tag `p1-ast-toplevel-2026-12-02`** (`2ee1c9a68fe33dd6f01cf72d0480ea46d74619dd`), 15 declarations:
- the two self-contained top-level answers to the Amir–Shapira–Tyomkyn question:
  - `amir_shapira_tyomkyn_question`
  - `amir_shapira_tyomkyn_quantitative`
- the two independent formalizations of the question, proved:
  - `ASTA_question`
  - `ASTB_question`
- the 11 main results of `P1Lean/Final.lean`:
  - `P1.theorem1_final`, `P1.corollary2_final`, `P1.corollary3_final`
  - `P1.lemma61_final`, `P1.lemma61_count_final`
  - `P1.theoremD_final`, `P1.theoremD_ramsey_final`, `P1.theoremD_ramseyR_final`
  - `P1.theoremC_final`, `P1.theoremC_littleO_final`
  - `P1.hb_le_final`

**Earlier frozen tag `p1-formal-freeze-2026-12-02`** (`62cc979a6e184566469c7d1804ad789897040176`), the 11 results only. Run it with:
```bash
REPO_REF=p1-formal-freeze-2026-12-02 EXPECTED_COMMIT=62cc979a6e184566469c7d1804ad789897040176 \
EXPORT_MODULE=P1Lean.Final EXPORT_DECLS="P1.theorem1_final P1.corollary2_final P1.corollary3_final \
P1.lemma61_final P1.lemma61_count_final P1.theoremD_final P1.theoremD_ramsey_final \
P1.theoremD_ramseyR_final P1.theoremC_final P1.theoremC_littleO_final P1.hb_le_final" \
bash reproduce-clean.sh
```
The run recorded for that tag used the earlier versions of the two scripts, copied into
`evidence-freeze/`. The current `Audit.lean` only adds checks.

> **Repository.** By default the script clones `https://github.com/righi/hypergraph-erdos-hajnal-ast` at tag
> `preprint-2026-12-02` and builds the Lake project in its `lean/` directory. The Lean sources there match
> the development tag `p1-ast-toplevel-2026-12-02` used in the recorded runs; the only additions are
> documentation, a README section and path-neutral wording in `AST_AUDIT.md`. The recorded runs
> (`VERIFICATION.md`) cloned the development repository directly; see the script header for those settings.
> Set `EXPECTED_COMMIT` to pin the exact commit.

## 1. Prerequisites

| item | needed |
|---|---|
| OS | x86-64 Linux with glibc |
| tools | `bash`, `git`, `curl`, `tar`, `python3`, `flock`, `sha256sum`, GNU `/usr/bin/time`. The default capper also needs `systemd-run --user` |
| RAM | 16 GB is probably enough (not tested). Largest single process: 7.6 GB (the audit `lean`). Largest cgroup peak: 9.7 GB (`cache get`, mostly page cache) |
| disk | about 13 GB in `WORKDIR` (each recorded run used 12 GB) |
| time | about 4.5 min wall on a 48-core machine. Most of it is downloads: toolchain about 1:05, Mathlib cache about 1:27 |
| network | GitHub (elan release, Lean release via elan, the Lake package clones pinned in `lake-manifest.json`) and `cache.mathlib.org` (9,133 files). Nothing else |

## 2. Commands

Keep the two files `reproduce-clean.sh` and `Audit.lean` from this directory side by side. The
script clones everything else itself.

```bash
export WORKDIR=$WORKDIR            # empty or non-existent directory
export REPO_URL=<PUBLIC P1Lean URL — placeholder>
# optional: the originals of the two independent formalizations, to diff against the copies
# export INDEP_A_ORIG=<path to independent-A>/AST/Question.lean
# export INDEP_B_ORIG=<path to independent-B>/AST/Question.lean
# Default capper: systemd-run --user --scope (MemoryMax=$CAP_MEM, MemorySwapMax=0, 16 cores, nice 10).
# Without systemd user scopes, use CAPPER=none (no cap; memory.peak is then not measured), or
# CAPPER=/path/to/wrapper, called as  wrapper <mem> <cmd...>.
# export CAPPER=none
bash reproduce-clean.sh 2>&1 | tee run.out
```

Optional settings: `CAP_MEM` (default 32G), `SLOTS` (how many `lean` compilations run at once,
default 12), `NANODA_THREADS` (default 16).

**Adding a top-level theorem.** Two parameters control what is checked:
- `EXPORT_DECLS`: the space-separated list of declarations.
- `EXPORT_MODULE`: a module that imports all of them, for example `P1Lean`, the library root.

The axiom check, the closure audit (`AUDIT_DECLS` is set to `EXPORT_DECLS`), the export, nanoda's
`pp_declars` and the summary all use this list. For a new commit, also set `REPO_REF` and
`EXPECTED_COMMIT`.

The script can be resumed. Every step writes a stamp in `$WORKDIR/stamps/`, and a re-run skips
the finished steps. To redo a step, delete its stamp and the stamps of every later step.

| step | action |
|---|---|
| 0 | `git clone $REPO_URL`, check out `$REPO_REF`. Verify:<br>• `HEAD = $EXPECTED_COMMIT`<br>• the clone has no `.lake`<br>• `lean-toolchain` = `leanprover/lean4:v4.37.0-rc1`<br>• the Mathlib pin in `lakefile.toml` = `31ce06ea…` |
| a | Download elan `v4.4.0` into a fresh `ELAN_HOME=$WORKDIR/elan`. Run `elan toolchain install leanprover/lean4:v4.37.0-rc1`. Make a throttled view of the toolchain, in which `lean` is a flock semaphore wrapper |
| b | `lake exe cache get`, then `lake build` (default target `P1Lean`, which imports everything), then `lake build $EXPORT_MODULE`. Fails on:<br>• a `sorry` warning outside `P1Lean/Statements.lean`<br>• a change to the tracked tree |
| c | Source scan of the tracked `.lean` files. Fails on:<br>• `axiom` declarations, `native_decide`, `ofReduceBool`/`ofReduceNat`, `skipKernelTC`<br>• `implemented_by`, `@[extern`, `unsafe`, `addDecl`<br>Lists other hits: `sorry`, `admit`, `opaque`, `partial`, `#eval`, `elab`/`macro`, every `set_option`. Also hashes `Independent/{A,B}.lean` and diffs them against the originals if `INDEP_*_ORIG` is set |
| d | Generated `AxiomCheck.lean`: `#print axioms` and `#check` for each declaration. Each must be exactly `[propext, Classical.choice, Quot.sound]`. Then `Audit.lean`, the closure audit (§4) |
| e | `lake env leanexport $EXPORT_MODULE -- $EXPORT_DECLS > p1.ndjson`, then `nanoda_bin nanoda.json`:<br>• permitted axioms: the three only<br>• `pp_declars`: all `EXPORT_DECLS` |
| h | sha256 of:<br>• the export, `nanoda_bin`, `lean`, `lake`, `leanexport`, `libleanshared.so`, elan and its tarball<br>• the audit inputs<br>• every tracked source file<br>• the P1Lean oleans<br>Per git package: manifest revision, HEAD (asserted equal), tree hash, sha256 of `git ls-tree -r HEAD`, clean/dirty |
| s | `out/summary.txt`: key lines and timings |

**Isolation.** Every heavy command runs as
`CAPPER env -i HOME=$WORKDIR/home XDG_CACHE_HOME=… MATHLIB_CACHE_DIR=… ELAN_HOME=$WORKDIR/elan PATH=<throttled toolchain>:/usr/bin:/bin …`.
So no user-level elan, Lake artifact cache, Mathlib cache or `LAKE_*` variable is read.

**Outputs.**
- `$WORKDIR/logs/<step>.{log,time,peak}`: output, `/usr/bin/time -v`, and cgroup `memory.peak` (bytes).
- `$WORKDIR/out/`:
  - `axioms.out`, `audit.out`, `audit/closure-*.tsv`, `audit/modules-*.tsv`
  - `export/p1.ndjson`, `nanoda/{nanoda.json,pp.txt}`
  - `build-report.txt`, `source-scan.txt`, `independent-copies.txt`, `hashes.txt`, `summary.txt`

## 3. Expected outputs (default tag)

The figures below come from the recorded run. Copies of its outputs are in `evidence-ast/`.

**`axioms.out`.** 15 lines of the form
`'X' depends on axioms: [propext, Classical.choice, Quot.sound]`.

**`audit.out`, for each of the 15 roots:**
```
axioms exactly [Classical.choice, Quot.sound, propext]: true
forbidden constants present: []
sorryAx in closure: false
Lean.ofReduceBool/ofReduceNat (native_decide) in closure: false
partial defs in closure (0): []
unsafe constants in closure (0): []
modules outside core/Mathlib(+deps)/P1Lean: []
```

**`audit.out`, other lines:**
- `union closure of all 15 main declarations: 30741 constants`
- 11 lines `type of P1.X_final == type of P1.X (P1Lean.Statements): true`
- 3 negative-control lines ending `(expect true): true`
- for the two `amir_shapira_tyomkyn_*` theorems:
  ```
  statement of …: P1Lean constants used directly: []
  statement of …: modules outside core/Mathlib(+deps) reachable from the statement: []
  ```
  That is, their statements use only Mathlib and core.

**nanoda.** `Checked 31344 declarations with no errors`. `pp.txt` should equal
`evidence-ast/nanoda-pp.txt`.

**Export.** `export/p1.ndjson` is 180,345,468 bytes, sha256
`2e74e36dab1245a1383dc2dcd59b11169f23937934ef9288c6caa444cdccc6f6`. Exporting a second time from
the same oleans gave the same hash.

**Frozen tag.** For the frozen tag, see the values in `VERIFICATION.md` §A:
- nanoda: `Checked 31275 declarations with no errors`
- export sha256: `1875bcc2…`

## 4. What each check establishes, and what it does not

- **Build (b).** Lean's kernel elaborates and checks every P1Lean declaration from source, on
  your machine. *Not covered:* Mathlib and its dependencies come from the Mathlib cache as
  oleans. nanoda re-checks them.
- **`#print axioms` (d).** Only the three standard axioms are used, so there is no `sorryAx`, no
  `ofReduceBool` and no custom axiom. *Not covered:* this trusts the elaborator's environment.
- **Closure audit (d, `Audit.lean`).** Traverses every constant reachable from each root's type
  and proof, including inductive constructors and recursors' mutual blocks. It reports:
  - the axioms reached
  - forbidden constants: `sorryAx`, `ofReduce*`, `reduce*`, `trustCompiler`, and every sorry'd
    statement of `Statements.lean`, including `theoremB` and `betaB_spec`
  - opaque, partial, unsafe, `@[extern]` and `@[implemented_by]` constants
  - counts per package and per module
  - for each root, the P1Lean constants its *statement* depends on, directly and through
    definitions

  It also has two further checks:
  - **Statement identity.** Each `X_final` must have exactly the type of its target in
    `Statements.lean` (`Expr ==`).
  - **Negative control.** The traversal must find `sorryAx` from three sorry'd stubs.
- **nanoda (e).** An independent type checker written in Rust. It re-checks every declaration
  of the exported closure, Mathlib included, with only the three axioms permitted, and prints the
  statements back from the export. *It trusts the exporter* (`leanexport`).
- **What none of this establishes.** That the definitions say what the paper means:
  - P1's `Defs.lean`: the human-reviewed mapping is in `P1Lean/STATEMENTS.md`.
  - The `ASTA`/`ASTB` formalizations: their fidelity notes are in the original repositories'
    `READING.md`, and the comparison is in `P1Lean/AST_AUDIT.md`.

  The two `amir_shapira_tyomkyn_*` statements use only Mathlib notions. Read them directly in
  `nanoda-pp.txt`.
