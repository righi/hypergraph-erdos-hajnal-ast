# Verification record of the Lean formalization

This file records the clean-room verifications of the Lean formalization in `lean/` (library
`P1Lean`). How to reproduce them: `REPRODUCE.md`. What each check establishes, and what it does
not: `REPRODUCE.md` §3.

| run | commit (tag) | declarations | nanoda 0.4.31 | export sha256 | evidence |
|---|---|---|---|---|---|
| **preprint-v2, release tag from GitHub** (Part 0) | tag `preprint-v2` (`6726a97a…`) → `642e108b`; `lean/` tree `ef791a7b…` | 29 | Checked 31662 declarations with no errors | `7c49a247…` | `evidence-v2/` |
| preprint-v2, pre-release from GitHub (Part 0P) | `add07b2` (`main`; `lean/` tree `ef791a7…`, the same as the release tag `preprint-v2`) | 29 | Checked 31662 declarations with no errors | `7c49a247…` | `evidence-v2-prerelease/` (sanitized) |
| preprint-v2, release-preparation run (Part 0.2) | `7769757` (branch `release-prep`; same `lean/` tree; current script) | 29 | Checked 31662 declarations with no errors | `7c49a247…` | archived privately |
| preprint-v2, local clean room (Part 0.1) | `521c88d` (same `lean/` tree as the release) | 29 | Checked 31662 declarations with no errors | `7c49a247…` | archived privately |
| **Final** (Part 1) | `1f1cfb8` (`preprint-v1`) | 15 | Checked 31357 declarations with no errors | `dbc73f4e…` | `evidence-final/` |
| C (Part 2.1) | `7feee30` (`preprint-2026-12-02`, this repository) | 15 | Checked 31344 declarations with no errors | `2e74e36d…` (identical to B) | `evidence-github/` |
| B (Part 2.2) | `2ee1c9a` (development tag `p1-ast-toplevel-2026-12-02`) | 15 | Checked 31344 declarations with no errors | `2e74e36d…` | `evidence-ast/` |
| A (Part 2.3) | `62cc979` (development tag `p1-formal-freeze-2026-12-02`) | 11 | Checked 31275 declarations with no errors | `1875bcc2…` | archived privately |

Earlier runs on the development tags are archived privately and available on request. Their key
results are listed in Part 2.

Common to all runs: toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, identical `lakefile.toml`, `lake-manifest.json` and
`lean-toolchain`, identical package checkouts (Part 3.1) and identical toolchain binaries
(Part 3.2).

The 15 declarations of the earlier runs are the four theorems of `P1Lean/AST.lean` and the 11
`P1.*_final` theorems of `Final.lean`. From `preprint-v2` on, the script checks 29: these 15 and
the 14 of Theorem D, part (D-v2), and Corollary D′ (6 `P1.theoremDv2*_final` theorems of
`FinalV2.lean`, `P1.BridgeV2.indep_iff_spec`, `indepR_iff_specR`, `indep_theoremDv2`,
`indep_theoremDv2R`, `amir_shapira_tyomkyn_explicit_v2`, `amir_shapira_tyomkyn_quantitative_v2`,
`saveC_lt_v2_range` and `P1.admissible_mono`). Parts 1–2 below describe the runs of the first 15
declarations and the script as it was then.

## Checks performed by the current script

`reproduce-clean.sh` with `Audit.lean`, in a fresh `WORKDIR` (fresh elan, toolchain, clone and
Mathlib cache; every heavy command under `env -i`). Any failed check stops the run.

1. **Pins.** The clone is at `REPO_REF` (default: the tag `preprint-v2`).
   - **Checked by default:** `git rev-parse HEAD:lean` must equal `EXPECTED_LEAN_TREE` (default `ef791a7b6dd89c6f85141b017da4a8205bfd2315`).
   - **Optional:** `EXPECTED_COMMIT`. If it is set, HEAD must equal it. If it is not set, the commit is recorded in `ref.txt` but not checked.
   - The clone has no `.lake`, and it pins the toolchain and Mathlib above.
2. **Build.** `lake build` (every module) and `lake build $EXPORT_MODULE` (default `P1Lean`) succeed; **no**
   `declaration uses 'sorry'` warning anywhere; the tracked tree is unchanged.
3. **Source scan.** Every `.lean` file under `lean/` (comments, docstrings and strings blanked
   out): no `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `ofReduceNat`,
   `trustCompiler`, `skipKernelTC`, `implemented_by`, `extern`, `unsafe` or `addDecl` token. No
   file is exempt.
4. **`#print axioms`** of the 29 declarations: each exactly `[propext, Classical.choice, Quot.sound]`.
5. **Closure audit** (`Audit.lean`, importing the whole library). For each of the 29 roots:
   axioms exactly the three; no `sorryAx`, `ofReduce*`, `reduce*`, `trustCompiler`,
   `P1.Unproved.theoremB` or `P1.Unproved.betaB_spec`; no constant of `P1Lean.Supplementary`;
   0 partial and 0 unsafe constants; no module outside core, Mathlib (with its dependencies) and
   P1Lean. **Specification check:** each of the 17 `P1.X_final` is a theorem whose declared type is
   the constant `P1.Spec.X`, with the same universe parameters, and `P1.Spec.X` is a `def` of
   type `Prop`. **Whole library** (all 22 `P1Lean*` modules, matched against the source tree): no
   `axiom` declaration, no declaration whose type or value uses `sorryAx`, and the closure of all
   library declarations has no `sorryAx` and no other axiom than the three.
6. **Export and nanoda.** `leanexport P1Lean -- <the 29>`; nanoda with permitted axioms
   `propext`, `Classical.choice`, `Quot.sound` and **`unpermitted_axiom_hard_error: true`**: exit
   status 0, `Checked N declarations with no errors`, all 29 printed back as theorems.
7. **Negative controls** on a scratch module outside the library (`axiom bogus : False`,
   `theorem uses_bogus : 1 = 2 := absurd bogus id`, `theorem uses_sorry : False := sorry`):
   the build check, the source scan, the closure audit/library scan and nanoda must each reject
   it. A control that passes fails the run.
8. **Hashes** of the export, toolchain binaries, audit and control inputs, every tracked source
   file, oleans (informational) and package checkouts.

---

# Part 0: release run at tag `preprint-v2`

On 2026-12-04 the `reproduce-clean.sh` and `Audit.lean` of the tagged commit itself were run end to end
on the release tag `preprint-v2`, cloned from GitHub. Because the repository was still private, `REPO_URL`
pointed to a fresh `git clone --mirror` of https://github.com/righi/hypergraph-erdos-hajnal-ast made
immediately before the run; in that mirror `refs/tags/preprint-v2` was checked to be the annotated tag
object `6726a97a9a494299e360dee54a918b755b4f0ac2`, which peels to commit
`642e108b5c4fc044656cd40c0cc96f04aa746b89`. Fresh elan, toolchain and Mathlib cache in a new `WORKDIR`;
the script itself was started under `env -i`, and every heavy command runs under the script's own
`env -i`; systemd memory cap 32 GB. Evidence: [`evidence-v2/`](evidence-v2/) (sanitized; see its
`PROVENANCE.txt`).

Command (from a copy of `verification/` of the tagged commit):
`env -i HOME=… PATH=/usr/local/bin:/usr/bin:/bin XDG_RUNTIME_DIR=… DBUS_SESSION_BUS_ADDRESS=… WORKDIR=… REPO_URL=file://<mirror> REPO_REF=preprint-v2 EXPECTED_COMMIT=642e108b5c4fc044656cd40c0cc96f04aa746b89 bash reproduce-clean.sh`
(`EXPECTED_LEAN_TREE` at its default. `XDG_RUNTIME_DIR` and `DBUS_SESSION_BUS_ADDRESS` are passed only so
that the default `CAPPER=systemd` can reach the user systemd; they are not needed without the outer `env -i`.)

| field | value |
|---|---|
| tag | `preprint-v2`, annotated, tag object `6726a97a9a494299e360dee54a918b755b4f0ac2`, tagger Michael Amor Righi, 2026-12-04 |
| commit | `642e108b5c4fc044656cd40c0cc96f04aa746b89`, tree `83b37b645d3e806f0c4b95cf28f15f57677c70ba` |
| `lean/` tree | `ef791a7b6dd89c6f85141b017da4a8205bfd2315` = `EXPECTED_LEAN_TREE` (checked by the script) |
| `reproduce-clean.sh` / `Audit.lean` sha256 | `6a4d0e42541cbd53a7cb2c24cce4f5ecde118611598c68acce9cb5b234c2a4c3` / `52432a60442f591a30e79b1258204b9b100ea307138838a0191432b2f7e84ace` |
| start / end (UTC), machine | 2026-12-04T19:44:00Z / 19:49:06Z (5 min 6 s); x86-64 Linux, 48 cores, systemd memory cap 32 GB |
| toolchain | elan `v4.4.0` (tarball sha256 `0e8250aa…`), `leanprover/lean4:v4.37.0-rc1` (commit `0b77e129…`); binaries as in Part 3.2 (`nanoda_bin` `5c34d612…`, 0.4.31) |
| `lake build` | `Build completed successfully (18335 jobs)`, 0 sorry warnings, 0 error lines, 22 P1Lean modules compiled |
| source scan | `0 hit(s) in code, 22 file(s) scanned` |
| axioms (29 roots) | each `[propext, Classical.choice, Quot.sound]` (29/29) |
| closure audit | all per-root checks 29/29; specification check 17/17; union closure 31,055 constants (542 from P1Lean); whole library: 22 modules, 841 declarations, `axiom declarations: []`, `declarations whose type or value uses sorryAx: []`, closure 40,908 constants with axioms `[Classical.choice, Quot.sound, propext]` and no `sorryAx` |
| export | 185,485,950 bytes, sha256 `7c49a247c7e26693bdea178bfee78cbb967a2d3171f217d8cb47050eb74cc427` |
| nanoda (hard error on) | `Checked 31662 declarations with no errors`, exit status 0, all 29 printed back as theorems |
| negative controls | all 4 rejected as required; nanoda: `unpermitted axiom "NegControl.bogus"` and `"sorryAx"`, exit 1 |
| package checkouts | all 9 at their manifest revisions and clean (Part 3.1) |
| timings | toolchain 1:07, Mathlib cache 1:30, build 0:40, audit 1:13 (5.8 GB), export 0:13 (7.1 GB), nanoda 0:03 |

**Agreement with the pre-release run.** The pre-release run of commit `add07b2` (same `lean/` tree,
[`evidence-v2-prerelease/`](evidence-v2-prerelease/)) gave the same export sha256 and the same nanoda count;
`axioms.out`, `audit.out`, `nanoda-pp.txt`, `nanoda.log`, `source-scan.txt` and `controls.txt` of the two runs
are byte-identical, and so are the closure listings in `closures.tar.gz`.

**Sanitization of `evidence-v2/`.** It is the script's own `$WORKDIR/evidence-sanitized` (absolute paths
replaced by `$WORKDIR`, `$SCRIPT_DIR` and `file://$MIRROR`; hashes in `hashes.txt` are of the unsanitized
files). In addition `closures.tar.gz` was repacked with
`tar --owner=0 --group=0 --numeric-owner --mtime=@0 --sort=name` and `gzip -n` to drop local owner names and
timestamps from the tar headers; its extracted content is unchanged.

---

# Part 0P: pre-release runs of the same `lean/` tree (Theorem D, part (D-v2), and Corollary D′)

**How the release is identified.** The release is the annotated tag `preprint-v2`. The verified
Lean sources are pinned by the git tree hash of `lean/`,
`ef791a7b6dd89c6f85141b017da4a8205bfd2315` (`git rev-parse preprint-v2:lean`), which
`reproduce-clean.sh` checks by default (`EXPECTED_LEAN_TREE`). A tree hash depends only on the
content of `lean/`, not on the commit, so it can be stated here; the runs below were made on
earlier commits with the same `lean/` tree. The release commit hash itself is not written into
the repository (that would change the commit): it is resolved from the tag and recorded in the
Zenodo archive (`MANIFEST.txt`) and in the run at the tag, recorded in Part 0 and `evidence-v2/`, added in a commit after the tag.

On 2026-12-04 the then current `reproduce-clean.sh` (version of `add07b2`) ran end to end on the promoted commit, cloned from
GitHub. Because the repository was still private, `REPO_URL` pointed to a fresh `git clone --mirror`
of https://github.com/righi/hypergraph-erdos-hajnal-ast made immediately before the run. Fresh elan,
toolchain and Mathlib cache in a new `WORKDIR`, the script itself started under `env -i`, every heavy
command under the script's own `env -i`, systemd memory cap 32 GB.

Command (from a copy of `verification/` of the same commit):
`env -i HOME=… PATH=/usr/local/bin:/usr/bin:/bin XDG_RUNTIME_DIR=… DBUS_SESSION_BUS_ADDRESS=… WORKDIR=… REPO_URL=file://<mirror> REPO_REF=add07b20847a559d207d0206b2d5bef9e69ab0da EXPECTED_COMMIT=add07b20847a559d207d0206b2d5bef9e69ab0da bash reproduce-clean.sh`

| field | value |
|---|---|
| commit | `add07b20847a559d207d0206b2d5bef9e69ab0da` (branch `main`), tree `35e89159b8ff1e9b2623e28911f927a81edd18fd` |
| sha256(`git ls-tree -r HEAD`), whole repository at `add07b2` (not `lean/` only; the content pin is the `lean/` tree `ef791a7b…`) | `b62556d97c8c169e5332735d6d13ccde2da2eab71ffbecb0b387011a1201cc13` |
| `reproduce-clean.sh` / `Audit.lean` sha256 | `028775e17f151c8af65e9ad89a07f4d5fc7d0a233ac66a918a52c718312d07f7` / `52432a60442f591a30e79b1258204b9b100ea307138838a0191432b2f7e84ace` |
| start / end (UTC), machine | 2026-12-04T17:30:14Z / 17:35:20Z (5 min 7 s); x86-64 Linux, 48 cores, systemd memory cap 32 GB |
| toolchain | elan `v4.4.0` (tarball sha256 `0e8250aa…`), `leanprover/lean4:v4.37.0-rc1` (commit `0b77e129…`); binaries as in Part 3.2 (`nanoda_bin` `5c34d612…`, 0.4.31) |
| `lake build` | `Build completed successfully (18335 jobs)`, 0 sorry warnings, 0 error lines, 22 P1Lean modules compiled, no Mathlib module rebuilt; tracked tree unchanged |
| source scan | `0 hit(s) in code, 22 file(s) scanned` |
| axioms (29 roots) | each `[propext, Classical.choice, Quot.sound]` (29/29) |
| closure audit | all per-root checks 29/29; specification check 17/17; union closure 31,055 constants (542 from P1Lean); whole library: 22 modules, 841 declarations, `axiom declarations: []`, `declarations whose type or value uses sorryAx: []`, closure of all library declarations 40,908 constants with axioms `[Classical.choice, Quot.sound, propext]` and no `sorryAx` |
| export | 185,485,950 bytes, sha256 `7c49a247c7e26693bdea178bfee78cbb967a2d3171f217d8cb47050eb74cc427` (identical to Part 0.1) |
| nanoda (hard error on) | `Checked 31662 declarations with no errors`, exit status 0, all 29 printed back as theorems |
| negative controls | all 4 rejected as required; nanoda: `unpermitted axiom "NegControl.bogus"` and `"sorryAx"`, exit 1 |
| package checkouts | all 8 at their manifest revisions and clean (Part 3.1) |
| timings | toolchain 1:08, Mathlib cache 1:27, build 0:40, audit 1:17 (5.9 GB), export 0:13 (7.1 GB), nanoda 0:03 |

**Independent re-check.** A separate nanoda run with its own configuration (only `propext`,
`Classical.choice`, `Quot.sound` permitted, unpermitted axioms a hard error) on a separately produced
export of the same 29 roots (same sha256 `7c49a247…`) also reported `Checked 31662 declarations with no
errors`, and rejected both control exports.

**Unchanged first 15 declarations.** Against tag `preprint-v1.1` (`f005bcf5…`, same `lean/` tree as
`preprint-v1`): the only change to an existing Lean file is five added imports in `P1Lean.lean`. Built
at both commits, `#print`/`#check` of `P1.Spec.theoremD`, `P1.theoremD_final` and
`amir_shapira_tyomkyn_question`, also with `pp.all`, are byte-identical; the nanoda statements of all
15 roots equal those in `evidence-final/nanoda-pp.txt`, and their closure listings equal those in
`evidence-final/closures.tar.gz`.

**Paper and computations at the same commit.** `make -C paper` from a fresh clone: 0 errors, 0
undefined references or citations, 0 overfull or underfull boxes; the rebuilt PDFs have the same text
as the committed ones. `make -C paper computations`: every script reports ALL MATCH / ALL OK / ALL
CHECKS PASSED, and Table 2 is reproduced.

## 0.2 Release-preparation run with the current script

On 2026-12-04 the current `reproduce-clean.sh` (with the `lean/` tree check and the sanitized
evidence copy; sha256 `6a4d0e42541cbd53a7cb2c24cce4f5ecde118611598c68acce9cb5b234c2a4c3`,
`Audit.lean` unchanged, `52432a60…`) ran end to end on commit
`77697575c5a0e92b564706eeb4fb81e76ccd5ba5` (branch `release-prep`), from a `git clone --mirror`
of the local repository (`REPO_URL=file://<mirror>`, `REPO_REF=<that commit>`,
`EXPECTED_COMMIT` not set), the script started under `env -i`, fresh elan, toolchain and Mathlib
cache, systemd memory cap 32 GB.

| check | result |
|---|---|
| step 0 | `lean tree ef791a7b6dd89c6f85141b017da4a8205bfd2315` = `EXPECTED_LEAN_TREE`: ok |
| start / end (UTC) | 2026-12-04T17:53:35Z / 17:59:13Z (5 min 39 s); max RSS 6.95 GB (export) |
| `lake build` | `Build completed successfully (18335 jobs)`, 0 sorry warnings |
| source scan | `0 hit(s) in code, 22 file(s) scanned` |
| closure audit | 29/29 roots with axioms exactly `[Classical.choice, Quot.sound, propext]` |
| export | sha256 `7c49a247c7e26693bdea178bfee78cbb967a2d3171f217d8cb47050eb74cc427` (identical to Parts 0 and 0.1) |
| nanoda (hard error on) | `Checked 31662 declarations with no errors` |
| negative controls | all rejected as required |

A run of the same script with `REPO_REF=preprint-v1.1` (another `lean/` tree) stopped in step 0
with `tree of lean/ afacb431… != EXPECTED_LEAN_TREE ef791a7b…`, and recorded the annotated tag
object and tagger in `ref.txt`.

## 0.1 Local clean-room run of the same Lean tree (not the final evidence)

On 2026-12-04 the then current `reproduce-clean.sh` ran end to end with `REPO_URL` pointing to a local
clone and `REPO_REF=EXPECTED_COMMIT=521c88d7bb9331174d8da533da96807cf68af40f`, whose `lean/` and
`verification/` trees are identical to those of `add07b2` (the commits in between change only
the paper, the computations, CITATION.cff and documentation); its `lean/` tree is that of the
release. Fresh elan, toolchain and Mathlib
cache, every heavy command under `env -i`, systemd memory cap 32 GB.

| check | result |
|---|---|
| start / end (UTC) | 2026-12-04T17:21:48Z / 17:26:45Z (4 min 57 s) |
| `lake build` | `Build completed successfully (18335 jobs)`, 0 sorry warnings, 0 error lines, 22 P1Lean modules compiled, no Mathlib module rebuilt |
| source scan | `0 hit(s) in code, 22 file(s) scanned` |
| axioms (29 roots) | each `[propext, Classical.choice, Quot.sound]` (29/29) |
| closure audit | all per-root checks 29/29; specification check 17/17; union closure 31,055 constants (542 from P1Lean); whole library: 22 modules, 841 declarations, `axiom declarations: []`, `declarations whose type or value uses sorryAx: []`, closure of all library declarations 40,908 constants with axioms `[Classical.choice, Quot.sound, propext]` and no `sorryAx` |
| export | sha256 `7c49a247c7e26693bdea178bfee78cbb967a2d3171f217d8cb47050eb74cc427` |
| nanoda (hard error on) | `Checked 31662 declarations with no errors`, exit status 0, all 29 printed back as theorems |
| negative controls | all rejected as required; nanoda: `unpermitted axiom "NegControl.bogus"` and `"sorryAx"`, exit 1 |

**Unchanged first 15 declarations.** Adding part (D-v2) changed no existing Lean file except the
import list `P1Lean.lean`. The per-root closure listings of the 15 declarations of Part 1 are
byte-identical to those in `evidence-final/closures.tar.gz`, and their statements (`#check`, also
with `pp.all`) are unchanged.

---

# Part 1: final clean-room run (release tag `preprint-v1`)

*Recorded from the final clean-room run of tag `preprint-v1`; evidence in `verification/evidence-final/`.*

| field | value |
|---|---|
| tag / commit | `preprint-v1` = `1f1cfb81d971f5dccb86d6e9fe9dc5bf77306754`, cloned from https://github.com/righi/hypergraph-erdos-hajnal-ast |
| tree / sha256(`git ls-tree -r HEAD`) | `bc67c1779d8b7af8d529bd8e6b9f78cee4ea6824` / `b4c8866eba405b77da2c27082ecd79983a3c80d5935e785f9c269fe16191b05f` |
| `reproduce-clean.sh` / `Audit.lean` sha256 | `b3189c6cd5830c75340b535c8384eff58e3750f1bd05244f6511e390c22ddfac` / `90c63fbce45640f6d7810c87e6cb8b3879509eaeeeb0739ac86346cd6ec6962d` (as in tag `preprint-v1`) |
| start / end (UTC), machine | 2026-12-03T03:50:12Z / 03:54:30Z (4 min 18 s); x86-64 Linux, systemd memory cap 32 GB |
| `lake build` | `Build completed successfully (18325 jobs)`, 0 sorry warnings, 17 P1Lean modules compiled, no Mathlib module rebuilt |
| source scan | `0 hit(s) in code, 17 file(s) scanned` |
| axioms (15 roots) | each `[propext, Classical.choice, Quot.sound]` (15/15) |
| closure audit | union closure 30,757 constants (462 from P1Lean); specification check 11/11; whole library: no `axiom` declaration, no declaration using `sorryAx` |
| export | 180,368,843 bytes, sha256 `dbc73f4edf718b0e2f6278eb108753b12214271fc0a0226e8aa316a5a2b04136` (identical to the pre-release validation) |
| nanoda (hard error on) | `Checked 31357 declarations with no errors` |
| negative controls | all 4 rejected as required (`evidence-final/controls.txt`); nanoda: `unpermitted axiom "NegControl.bogus"` and `"sorryAx"`, exit 1 |
| timings | `evidence-final/timings.tsv` |

## 1.1 Pre-release validation of the current scripts (not the final evidence)

On 2026-12-03 the updated `reproduce-clean.sh` and `Audit.lean` were validated against the
current working tree of `lean/` (with the `P1.Spec.*` refactor; not yet committed or tagged):
- the audit, export, nanoda and controls were run directly in `lean/`, and
- the full script ran end-to-end with `REPO_URL` pointing to a local git snapshot of that working
  tree (`REPO_REF=HEAD`), with fresh elan, toolchain and Mathlib cache.

Results (identical in both):

| check | result |
|---|---|
| `lake build` | `Build completed successfully` (18325 jobs locally), **0** `declaration uses 'sorry'` warnings |
| source scan | 0 hits in code, 17 files |
| `#print axioms` | all 15: `[propext, Classical.choice, Quot.sound]` |
| closure audit | all 15 roots pass; union closure 30,757 constants (462 from P1Lean); specification check 11/11 `true`; whole library: 17 modules, 751 declarations, `axiom declarations: []`, `declarations whose type or value uses sorryAx: []`, closure of all library declarations 40,621 constants with axioms `[Classical.choice, Quot.sound, propext]` and no `sorryAx` |
| export | 180,368,843 bytes, 3,356,021 lines, sha256 `dbc73f4edf718b0e2f6278eb108753b12214271fc0a0226e8aa316a5a2b04136` |
| nanoda, `unpermitted_axiom_hard_error: true` | **`Checked 31357 declarations with no errors`**, exit status 0 |
| negative controls | all rejected (below) |

**Why the export differs from runs B and C.** Commit `7feee30` had 13 `sorry`'d theorem stubs in
`Statements.lean`, and each `X_final` restated the stub's type. In the refactor the stubs became
`Prop`-valued definitions `P1.Spec.X`, and each `X_final` now has the constant `P1.Spec.X` as its
type. The exported closure therefore contains the 11 `P1.Spec.*` definitions (plus 2 auxiliary
`P1.Spec.*._proof_1` terms), and the theorem types refer to them. Comparing the union closures
with run B: these 13 constants are new; in addition `hb_le_final` is now proved through the
lemma `P1.hb_le'` of `Theorem1.lean`, which brings in 4 Mathlib constants
(`AddGroup.toOrderedSub`, `Real.one_sub_inv_le_log_of_pos`, `mul_div_assoc'`,
`neg_le_sub_iff_le_add._simp_1`) and no longer reaches `P1Entropy.binEnt2_le_mul_logb`. Net
+16 constants in the closure (30,741 → 30,757) and +13 in nanoda's count (31,344 → 31,357; the
count also includes recursors). The supplementary Theorem B statement moved to
`Supplementary/TheoremBStatement.lean` and is in no closure.

**Negative controls (exact outputs).**

| control | output |
|---|---|
| 1 build | `` NegControl.lean:6:8: warning: declaration uses `sorry` `` (exactly 1) |
| 2 source scan | `NegControl.lean:4:axiom:axiom bogus : False` and `NegControl.lean:6:sorry:theorem uses_sorry : False := sorry`; the comment is not reported |
| 3 audit, `uses_bogus` | `axioms in closure: [NegControl.bogus]`, `axioms exactly [Classical.choice, Quot.sound, propext]: false`, `unpermitted axioms in closure: [NegControl.bogus]`; `'NegControl.uses_bogus' depends on axioms: [NegControl.bogus]` |
| 3 audit, `uses_sorry` | `axioms in closure: [sorryAx]`, `forbidden constants present: [sorryAx]`, `sorryAx in closure: true`; `'NegControl.uses_sorry' depends on axioms: [sorryAx]` |
| 3 library scan of the module | `axiom declarations: [NegControl.bogus]`, `declarations whose type or value uses sorryAx: [NegControl.uses_sorry]`, `axioms in closure within [Classical.choice, Quot.sound, propext]: false`, `sorryAx in closure: true` |
| 4 nanoda, `uses_bogus` | `Error: export file declares unpermitted axiom "NegControl.bogus"`, exit status 1 |
| 4 nanoda, `uses_sorry` | `Error: export file declares unpermitted axiom "sorryAx"`, exit status 1 |

**Mutation test of the hard-fail paths.** In the clean-room validation run, a line
`theorem p1_mutation_test : False := sorry` was appended to `P1Lean/Final.lean` of the clone (a
declaration outside the closure of all 15 roots) and steps b, c and d were re-run one at a time.
Each failed on its own: step b with `FAIL: the build reports 'declaration uses sorry'`; step c with
`1 hit(s) in code` and `FAIL: forbidden token in Lean code`; step d, although `#print axioms` of
the 15 roots was still clean, with `whole library: declarations whose type or value uses sorryAx:
[p1_mutation_test]` and `whole library: sorryAx in closure: true`, hence
`FAIL: audit: expected 1 line(s) 'whole library: declarations whose type or value uses sorryAx: []'`.

With `unpermitted_axiom_hard_error: false`, the setting of runs A–C, nanoda also rejects
`uses_bogus`, differently: it drops the axiom and then panics (`declaration
NegControl.uses_bogus depends on NegControl.bogus which was not found in the environment`, exit
status 101). So the earlier runs could not have accepted a proof that uses an unpermitted axiom;
with the hard error the rejection is explicit and happens before checking.

---

# Part 2: earlier runs

## 2.1 Run C: publication tag `preprint-2026-12-02` (`7feee30`), from GitHub

- **Command:** `EXPECTED_COMMIT=7feee3082963d83dde7f7488f66c56abe30116ce bash reproduce-clean.sh` in a fresh `WORKDIR`, with the then defaults `REPO_URL=https://github.com/righi/hypergraph-erdos-hajnal-ast.git`, `REPO_REF=preprint-2026-12-02`, `LEAN_SUBDIR=lean`. Script version: the one in commit `7feee30`.
- **Build:** `Build completed successfully (18323 jobs)`, 0 errors. Only the 16 P1Lean modules of that commit were compiled. The only sorry warnings were the 13 intended statement stubs in `Statements.lean` (since replaced by `P1.Spec.*` definitions).
- **Axioms:** all 15 declarations depend only on `[propext, Classical.choice, Quot.sound]`; the closure audit passed.
- **nanoda 0.4.31:** `Checked 31344 declarations with no errors`.
- **Export sha256:** `2e74e36dab1245a1383dc2dcd59b11169f23937934ef9288c6caa444cdccc6f6`, **byte-identical** to run B. The published repository reproduced exactly the kernel terms verified on the development tag.
- **Wall time:** about 4 min 20 s.
- **Evidence:** `evidence-github/` (`summary.txt` with the timings table, `hashes.txt`).

## 2.2 Run B: development tag `p1-ast-toplevel-2026-12-02` (`2ee1c9a`)

Child of A; adds `P1Lean/AST.lean`, `P1Lean/Independent/{A,B}.lean`, `P1Lean/AST_AUDIT.md` and 3
imports in `P1Lean.lean`. In that repository the Lake project was at the root. `Final.lean` is
byte-identical in A and B (sha256 `a2770da6…`).

### Setup

| parameter | value |
|---|---|
| tree | `33b2d2ec6f3f62ee169479c15e065bf57d940190`. sha256(`git ls-tree -r HEAD`) = `deedf6fb3da05adafafb73a5cdea19b0da2dfee365137517b595c8ef5b1e5fbd` |
| source listing | sha256 of (`sha256sum` of all 23 tracked files, sorted) = `73bbd0fa7f38907beb1568657ffa86f3283d2032fab0591519c4910f66b95bb9` |
| new files (sha256) | `AST.lean` `dfca85aac01864af5c30585adea2ee27bd29ba2758a0c03b61b291b0b695d636`<br>`Independent/A.lean` `280db3cdab08fb2159ee417ab1e9e97a6109a9dde9762afc2a584838e69577d8`<br>`Independent/B.lean` `bd523b4fcdbd97b6077fa15705c3a1c8799842bc725e0aad69936385a12c2042`<br>`AST_AUDIT.md` `e971a691…`<br>`P1Lean.lean` `65da2ada…` |
| script / audit (versions of that run, archived privately) | `reproduce-clean.sh` `e4244f7d1d12873cd39b5f6a446bbce08a606aa70571492f8326e229aa0665eb`<br>`Audit.lean` `85ce3eb931c5ad8cafd72bcf1641c0c9ba2ab1ab24259d1576cac8dde81b3f49` |
| parameters | `CAPPER=systemd`, `CAP_MEM=32G`, `SLOTS=12`, `NANODA_THREADS=16`, `EXPORT_MODULE=P1Lean.AST`, `EXPORT_DECLS` = the 15 declarations, `INDEP_A_ORIG`/`INDEP_B_ORIG` = the original `AST/Question.lean` of the two independent formalizations; fresh `WORKDIR` |
| start / end | 2026-12-03 02:45:42 / 02:50:11 UTC (4 min 29 s) |

### Steps (`evidence-ast/timings.tsv`)

| step | wall | user s | sys s | max RSS | cgroup peak | outcome |
|---|---|---|---|---|---|---|
| a toolchain install | 1:05 | 5 | 5 | 96 MB | – | ok |
| b `cache get` | 1:27 | 71 | 67 | 0.9 GB | 8.4 GB | `Decompressed 9133 file(s)` |
| b `lake build` | 0:41 | 83 | 37 | 5.2 GB | 3.0 GB | **Build completed successfully (18323 jobs)**: 0 errors; only the 16 P1Lean modules compiled; 13 sorry warnings, all from the statement stubs in `Statements.lean` (the design of that commit); tracked tree unchanged |
| b `lake build P1Lean.AST` | 0:05 | 7 | 3 | 0.9 GB | 0.5 GB | up to date |
| c source scan | 0 s | – | – | – | – | no hard-fail token; the new files contain no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `set_option`, `#eval` or `run_cmd`; their only `sorry` is comment text at `AST.lean:22` |
| d `#print axioms` ×15 | 0:04 | 2 | 2 | 4.8 GB | 0.5 GB | all `[propext, Classical.choice, Quot.sound]` |
| d `Audit.lean` | 0:49 | 43 | 3 | 7.5 GB | 2.5 GB | all checks pass |
| e `leanexport` | 0:12 | 9 | 2 | 6.9 GB | 1.0 GB | 180,345,468 bytes, 3,355,640 lines |
| e `nanoda_bin` | 0:03 | 19 | 0 | 0.3 GB | 0.3 GB | **Checked 31344 declarations with no errors** |

### Independent formalizations: the copies are verbatim

The script hashed each copy, hashed each original, and diffed them (`evidence-ast/independent-copies.txt`):

| file | original sha256 | copy sha256 | `diff original copy` |
|---|---|---|---|
| A | `3b2e3f9b4edfa5cc75d3866641fbc314fd33e4d233a421706f2e822cfd59b55b` | `280db3cd…` | only `15c15 namespace AST → namespace ASTA` and `194c194 end AST → end ASTA` |
| B | `a7351ad40527633c8dcda237830a15666915561f66bccaee8c0c6bed216d70af` | `bd523b4f…` | only `16c16 namespace AST → namespace ASTB` and `330c330 end AST → end ASTB` |

These hashes match the provenance table in `lean/P1Lean/AST_AUDIT.md` §1.

### Closure audit (`evidence-ast/audit.out`)

All 15 closures pass every check of that audit version:
- exactly `[Classical.choice, Quot.sound, propext]`
- no `sorryAx`; no `ofReduce*`, `reduce*` or `trustCompiler`
- none of the 13 sorry'd `Statements.lean` stubs (forbidden-constant check)
- 0 partial and 0 unsafe constants
- no module outside core, Mathlib (with its dependencies) and P1Lean
- the same 2 opaque constants as in run A (`Lean.opaqueId`, `String.Internal.append`)
- 73 distinct `@[extern]`/`@[implemented_by]` constants, all from Lean core

The statement-identity check of that version (type of each `X_final` `Expr`-equal to the type of
the stub `X`, same universe parameters) passed 11/11, and the negative control (the traversal finds
`sorryAx` from the stubs `P1.theorem1`, `P1.theoremD`, `P1.theoremB`) passed 3/3. Across the
whole library exactly the 13 stubs used `sorryAx` directly, and none was in the union closure.

| root | closure constants | modules |
|---|---|---|
| amir_shapira_tyomkyn_question | 30,643 | 1,130 |
| amir_shapira_tyomkyn_quantitative | 30,635 | 1,131 |
| ASTA_question | 30,677 | 1,131 |
| ASTB_question | 30,671 | 1,131 |
| the 11 `P1.*_final` | as in run A (Part 2.3) | |
| **union of all 15** | **30,741** (450 from P1Lean) | |

**Self-containedness of the statements.** For each root, the constants in the root's *type*, and
everything reachable from them through definitions, that come from P1Lean modules:

| root | P1Lean constants in the statement | modules reachable from the statement, other than core/Mathlib |
|---|---|---|
| `amir_shapira_tyomkyn_question` | none | none |
| `amir_shapira_tyomkyn_quantitative` | none | none |
| `ASTA_question` | `ASTA.ASTQuestion` (and 10 more `ASTA` definitions under it) | `P1Lean.Independent.A` only |
| `ASTB_question` | `ASTB.ASTQuestion` (and 10 more `ASTB` definitions under it) | `P1Lean.Independent.B` only |
| `P1.*_final` | `P1.*` definitions | `P1Lean.Defs` (theoremD family: also `P1Lean.Statements`, for `expB`/`saveC`) |

So the two `amir_shapira_tyomkyn_*` statements mention only Mathlib and core notions, and
`ASTA_question`/`ASTB_question` are stated purely in terms of the unmodified independent
definitions.

### Export and nanoda

```
command:  lake env leanexport P1Lean.AST -- amir_shapira_tyomkyn_question amir_shapira_tyomkyn_quantitative
            ASTA_question ASTB_question <the 11 P1.*_final>
export:   p1.ndjson  180,345,468 bytes
          sha256 2e74e36dab1245a1383dc2dcd59b11169f23937934ef9288c6caa444cdccc6f6
nanoda:   nanoda_bin 0.4.31, sha256 5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe
config:   evidence-ast/nanoda.json: permitted axioms [propext, Classical.choice, Quot.sound],
          unpermitted_axiom_hard_error false (see Part 1.1 for its effect), pp_declars = the 15
output:   Checked 31344 declarations with no errors
```

**Declaration count.** The export holds 31,344 declarations: thm 22,246, def 6,793, inductive
736, quot 4, axiom 3, opaque 2. That is exactly the 30,741-constant union closure plus 603
auto-generated `.rec` recursors (the export emits recursors; the closure traversal reaches them
only where used). Nothing is missing, every extra constant is a recursor, and the export's axioms
are exactly the three permitted ones.

**Determinism.** A second export from the same oleans gave the same sha256.

**Statements printed back.** nanoda printed both top-level statements back from the export
(`evidence-ast/nanoda-pp.txt`). They use only `Finset`, `Fin`, `Function.Embedding`,
`Finset.powersetCard`, `Finset.image`, `Pairwise`/`Disjoint`, `Real.logb`, real powers and
`Nat.choose`. Their hypothesis binders are anonymous (`a._@._internal._hyg.0`) because the source
writes them as `4 ≤ r → …`. They were compared by hand with the source in `AST.lean` and agree.
`amir_shapira_tyomkyn_question`, verbatim from nanoda:

```
theorem amir_shapira_tyomkyn_question (r : Nat) (a._@._internal._hyg.0 : LE.le (OfNat.ofNat 4) r)
  (f : Nat) (F : Finset (Finset (Fin f)))
  (a._@._internal._hyg.0 :
    (forall (e : Finset (Fin f)), Membership.mem F e → Eq (Finset.card e) r)) (ε : Real)
  (a._@._internal._hyg.0 : LT.lt (OfNat.ofNat 0) ε) :
  Exists
    (fun (t₀ : Nat) =>
    forall (t : Nat),
    LE.le t₀ t → (forall (n : Nat) (H : Finset (Finset (Fin n))),
    (forall (e : Finset (Fin n)), Membership.mem H e → Eq (Finset.card e) r) → Not
        (Exists
          (fun (φ : Function.Embedding (Fin f) (Fin n)) =>
          forall (e : Finset (Fin f)),
          Eq (Finset.card e) r → Iff (Membership.mem F e)
            (Membership.mem H (Finset.map φ e)))) →
    Not
        (Exists
          (fun (U : Fin r → Finset (Fin n)) =>
          And (Pairwise (fun (i j : Fin r) => Disjoint (U i) (U j)))
            (And (forall (i : Fin r), Eq (Finset.card (U i)) t)
              (forall (u : Fin r → Fin n),
              (forall (i : Fin r), Membership.mem (U i) (u i)) → Membership.mem H
                (Finset.image u Finset.univ))))) →
    Not
        (Exists
          (fun (U : Fin r → Finset (Fin n)) =>
          And (Pairwise (fun (i j : Fin r) => Disjoint (U i) (U j)))
            (And (forall (i : Fin r), Eq (Finset.card (U i)) t)
              (forall (u : Fin r → Fin n),
              (forall (i : Fin r), Membership.mem (U i) (u i)) → Membership.mem
                (SDiff.sdiff (Finset.powersetCard r Finset.univ) H)
                (Finset.image u Finset.univ))))) →
    LE.le (Nat.cast n)
      (HPow.hPow (OfNat.ofNat 2)
        (HMul.hMul ε (HPow.hPow (Nat.cast t) (HSub.hSub r (OfNat.ofNat 1))))))) :=
  _
```

In this Mathlib, `Membership.mem F e` means `e ∈ F` (collection first).

`amir_shapira_tyomkyn_quantitative` has the same hypotheses on `H`, with `2 ≤ r` and `r ≤ f`, and
concludes `∃ c, c = (r−1)/(4·C(f,r)·(r−1)+1) ∧ 0 < c ∧ ∃ t₀, ∀ t ≥ t₀, …` with
`Real.logb 2 n < (t+1)^(r−1−c)`. nanoda prints the other two declarations as
`theorem ASTA_question : ASTA.ASTQuestion` and `theorem ASTB_question : ASTB.ASTQuestion`; those
`Prop`s are defined in the verbatim copies.

### Hashes

`evidence-ast/hashes.txt` lists the export, the toolchain binaries, elan and its tarball, the
`lean --version` line, the audit inputs, all tracked files, the oleans and the packages. The
package table is identical to Part 3.1 (checked by diffing the package sections of the A and B
records), and the binaries match Part 3.2. Generated inputs: `AxiomCheck.lean`
`e0842f5a5afb926d2122f17a04dbaba51d54ec2c65265c952d36180071f71426`, `nanoda.json`
`e2b98767eea2656435d664487c07f954d8d00601ca9a223b4beada008986235e` (the archived copy in
`evidence-ast/` has `WORKDIR` paths neutralized).

## 2.3 Run A: development tag `p1-formal-freeze-2026-12-02` (`62cc979`)

The complete record of this run (outputs, logs, closure listings, and the script and audit
versions used) is archived privately and available on request. Key results:

| item | value |
|---|---|
| commit / tree | `62cc979a6e184566469c7d1804ad789897040176` / `64d8f022fae5cdf3fb1ec14ac163a0e145900324`; sha256(`git ls-tree -r HEAD`) `94fc078e05e9b5b4ebcc1086a5600595db793672f79b108c8ae84669227d0633`; source listing (19 tracked files) `03caec3ba0577e3a5c61aecd1db27cfa368d1413d6d13365a36f211772210be0` |
| script / audit | `reproduce-clean.sh` `6e2070ce27d7a25689cd8c455fac876686ab3af131f9b08e8a44c4e47fd9d36e`, `Audit.lean` `86cce79c9b2082b2ad8bc3bf59f5b4eb7fc7b1a11f1bb44d34cdbaefa0b6915f` |
| declarations | the 11 `P1.*_final` (module `P1Lean.Final`) |
| run | 2026-12-03 02:36:13–02:40:18 UTC (4 min 5 s), 48-core x86-64 Linux, `CAPPER=systemd`, 32G, `SLOTS=12` |
| build | `Build completed successfully (18317 jobs)`, 0 errors, 13 P1Lean modules compiled; 13 sorry warnings, all from the statement stubs of `Statements.lean` |
| source scan | no `native_decide`, `axiom`, `admit`, `ofReduce*`, `trustCompiler`, `skipKernelTC`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, `addDecl`, `#eval`, `run_cmd`, custom `elab`/`macro`; only `set_option`s: `linter.unusedSectionVars false` (6 files), `linter.unusedVariables false` (`Theorem1.lean`); `sorry` only in the 13 stubs and in comments |
| axioms | all 11 `[propext, Classical.choice, Quot.sound]` |
| closure audit | all 11 pass (axioms exactly the three; no `sorryAx`, `ofReduce*`, `reduce*`, `trustCompiler` or stub; 0 partial/unsafe; no foreign module); union 30,674 constants (384 from P1Lean); statement identity 11/11; negative control 3/3 |
| export | 179,943,961 bytes, 3,347,588 lines, sha256 `1875bcc22054341bcba39b6199d7119e03966e940e80791974b8245c34ccfc28`; a second export gave the same hash |
| nanoda 0.4.31 | **Checked 31275 declarations with no errors** (thm 22,206, def 6,770, inductive 734, quot 4, axiom 3, opaque 2 = the union closure plus 601 recursors) |

Per-root closures of the 11 `P1.*_final` in runs A and B:

| root | constants | modules | Mathlib | core | Batteries | P1Lean | other deps |
|---|---|---|---|---|---|---|---|
| theorem1_final | 19,168 | 727 | 12,581 | 6,225 | 112 | 250 | 0 |
| corollary2_final | 29,892 | 1,110 | 22,609 | 6,893 | 132 | 257 | 1 |
| corollary3_final | 29,899 | 1,110 | 22,612 | 6,893 | 132 | 261 | 1 |
| lemma61_final | 12,469 | 467 | 6,423 | 5,895 | 101 | 50 | 0 |
| lemma61_count_final | 12,458 | 467 | 6,415 | 5,895 | 101 | 47 | 0 |
| theoremD_final | 30,621 | 1,130 | 23,224 | 6,916 | 132 | 348 | 1 |
| theoremD_ramsey_final | 30,632 | 1,130 | 23,227 | 6,916 | 132 | 356 | 1 |
| theoremD_ramseyR_final | 30,649 | 1,131 | 23,240 | 6,916 | 132 | 360 | 1 |
| theoremC_final | 30,638 | 1,129 | 23,228 | 6,916 | 132 | 361 | 1 |
| theoremC_littleO_final | 30,655 | 1,130 | 23,241 | 6,916 | 132 | 365 | 1 |
| hb_le_final | 16,698 | 644 | 10,849 | 5,741 | 98 | 10 | 0 |

The publication tag `7feee30` (run C) reproduced run B's export `2e74e36d…` byte for byte.

---

# Part 3: environment and findings common to all runs

## 3.1 Package checkouts

After `lake exe cache get`, in every run the manifest revision equals the checked-out HEAD and
every work tree is clean.

| package | revision (manifest = HEAD) | tree | sha256(`git ls-tree -r HEAD`) |
|---|---|---|---|
| mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | `0b06beb838b2e8ba786cf72e71fccb33cad62c19` | `0bb59b0a466d9a5bb596a536cb9a125885bf496f71abbd484911cbf65e143146` |
| plausible | `0d8633efc105d6b15b59a8103614ae0291ee8827` | `9dec9e18f6cea062c44ea62c3a4cd476aa11542b` | `14a7012bc0961ccfffcaa30681406fef50a0c8ffb6c90711b9eae084fdd437e1` |
| LeanSearchClient | `146200e1ecbf7397e361475b5c0905adc5fe0670` | `f7472324d39140aff0e3f168cb12b1612eba3e20` | `836b6630f6b4018fd4feba658dbe79914e0d2c801721fbbedbb7eb29def1fbca` |
| importGraph | `cf947504529b8e2ee114e852133d13e4ac923e9b` | `2fdf0ec70b888b196b24522cb0a232d4652cd032` | `34818850cb021085570fb7fe162fb8a2c32565f4e39e29d4a4b596e4282ddd8d` |
| proofwidgets | `197b8bdfd8bbfea6dff6ac04170a710b231c3aaa` | `80f1174909467595c466cb12beef83aea5ebe20b` | `a8c0edc432efde6655346253d2527c2e9efcca1a37b5e1b12b09029bbf6459cb` |
| aesop | `637fdbb8689a3387a82568b07355231f892144d7` | `9f3bb209d26087657cbd3bf2599324366b38509d` | `bcd33d0a07109886e573a00c97773e6180712234f4fe105a1c4c7731cc9f7efc` |
| Qq | `ad0c9f87cfe7b41b93446472004724a1646a22f4` | `e61f9e4aa1c560fca53547d5024123ec68a7cd3b` | `e8084cd9446b91d6558819ffb6cbddcd38b6fd2aa40d5398290d906c4db35e2b` |
| batteries | `87486d547af639cb39c01f0d2f8025aa47d7dde1` | `3e9fbc08072d6e25c0060634a835804515084277` | `d289d01cd82ca7cd24e4bf665c7fed532a057b864c9592a03bf83947d8d7fa54` |
| Cli | `c830de39b67d5d447d854a4e390fff9bb0a9c897` | `73a0f2df3e4eab26c3b2a9421f282b809968b1fd` | `efb590cbbcc965ad32a636c4ae2a17baf55183ab781f4cacba261d2201f02431` |

## 3.2 Toolchain binaries (sha256)

| file | sha256 |
|---|---|
| `bin/nanoda_bin` (0.4.31) | `5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe` |
| `bin/lean` | `d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490` |
| `bin/lake` | `2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429` |
| `bin/leanexport` (lean4export 3.1.0) | `4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542` |
| `lib/lean/libleanshared.so` | `5ec16eaf15dec017177f8a5bb7e496588101fea78c45171729fee99d1a857fcd` |
| `elan` (v4.4.0) | `54238e7fc23ede3da0d3705830b1c81c86d1e6e3e4886395e2f9f16375ad0d9b` |
| elan tarball | `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2` |

`lean --version`: `Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)`.

## 3.3 Audit findings that hold in every run

- **"other deps" constant.** The single constant from a Mathlib dependency other than Batteries
  is `Aesop.BuiltinRules.not_intro`, a theorem.
- **Constants from `Statements.lean`.** The theoremD/theoremC closures (and
  `amir_shapira_tyomkyn_quantitative`) reach `P1.expB`, `P1.expB._proof_1` and `P1.saveC`, the
  exponent definitions of Theorem D: noncomputable real-valued `def`s, part of the statements.
  Since the refactor they also reach the `P1.Spec.*` definitions that are the types of the
  `X_final` theorems.
- **Opaque constants.** Exactly two in every closure: `Lean.opaqueId` and `String.Internal.append`.
- **`@[extern]` and `@[implemented_by]` constants.** 54–56 `@[extern]` (`Nat.add`, `Nat.gcd`,
  `Array.push`, …) and 15–17 `@[implemented_by]` (`ctorIdx` helpers, `Array.foldlM`,
  `List.attachWith`, `Nat.repr`, `Lean.Name.*`), all core Lean. These attributes affect only
  compiled code; the kernel uses the logical definitions; nothing reaches them through
  `ofReduceBool`; no P1Lean or Mathlib constant carries either attribute.
- **Statements printed back.** In every run nanoda printed the statements back from the export
  and they were compared by hand with the Lean source. In runs A–B the 5 roots stated as
  `type_of% @X` showed hygienic instance-binder names (e.g. `inst._@.P1Lean.Theorem1.…_hyg.4 :
  DecidableEq α`), a cosmetic difference.

## 3.4 Scope

- **Established.** From source at the commit, a fresh toolchain and a fresh Mathlib cache: Lean's
  kernel accepts every P1Lean declaration; the main results depend only on the three standard
  axioms; each `P1.X_final` proves exactly the specification `P1.Spec.X`; and an independent
  kernel (nanoda) re-checks the entire exported closure, Mathlib included, with only those axioms
  permitted.
- **Trusted.** `leanexport` and the olean loader (for nanoda); Lean's elaborator environment (for
  `#print axioms` and the audit); the Mathlib cache oleans as far as the Lean build is concerned
  (nanoda re-checks the part that is used).
- **Not established.** That the definitions in `Defs.lean` (`sigmaDens`, `etaDefect`, `hb`,
  `IsDense`, `RamseyWitness`, `ramseyR`, `ContainsK`, …), `expB`/`saveC` and the `P1.Spec.*`
  specifications capture the paper's notions: this is the human-checked mapping in
  `lean/P1Lean/STATEMENTS.md`, to be compared with the printed statements.
- **Not proved, by design.** Theorem B and the admissibility of β(k,K) (the k-uniform
  Rödl–Schacht part): statement-only definitions `P1.Unproved.theoremB` and
  `P1.Unproved.betaB_spec` in `Supplementary/TheoremBStatement.lean`. The audit confirms that no
  main result reaches them.
- **Not run.** `leanchecker` (Lean's own replay checker); nanoda covers the independent re-check.

## Files in this directory

| file | contents |
|---|---|
| `REPRODUCE.md` | how to run the quick check and the clean-room check |
| `VERIFICATION.md` | this record |
| `reproduce-clean.sh` | clean-room script (current version) |
| `Audit.lean` | closure audit, specification check, whole-library scan, control command (current version) |
| `evidence-v2/` | run of the release tag `preprint-v2` (tag object `6726a97a…`, commit `642e108b…`) from GitHub (Part 0), sanitized; see its `PROVENANCE.txt` |
| `evidence-v2-prerelease/` | run of `add07b2` from GitHub (Part 0P), sanitized (`$WORKDIR`, `file://$MIRROR`); see its `PROVENANCE.txt` |
| `evidence-final/` | final run of `preprint-v1` (Part 1) |
| `evidence-github/` | run C: `summary.txt` (key lines and timings table), `hashes.txt` |
| `evidence-ast/` | run B, listed below |

`evidence-ast/` holds `run.out` (full log), `steps.log`, `summary.txt`, `timings.tsv` (per-step
wall/user/sys/max RSS/cgroup peak, merged from the per-step `/usr/bin/time` and `memory.peak`
records), `hashes.txt` (all checksums, the commit, `lean --version` and the elan tarball hash, in
one file), `axioms.out`, `audit.out`, `closures.tar.gz` (per-root closure and module TSVs),
`nanoda.json`, `nanoda.log`, `nanoda-pp.txt`, `build-report.txt`, `source-scan.txt`,
`independent-copies.txt` and `AxiomCheck.lean`. The original per-step files and the full record
of run A are archived privately. The 180 MB exports were not copied.

### Manuscript checksums (tag `preprint-v1`)
| file | sha256 |
|---|---|
| `paper/entropy-defect-blowup-AST.pdf` | `e175c5250369415355cd8f6462990369cd6ae60f053baa6aec1fe5734a668b47` |
| `paper/supplement-theorem-B.pdf` | `7334141704686c7be796795d4b3e9eaf2ac217bbd2811e3b09449474f50dba82` |

These are the files as committed. A rebuild with `make -C paper` gives the same text, but the PDF bytes differ because pdfTeX embeds the build time and a document ID.
