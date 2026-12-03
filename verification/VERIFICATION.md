# Independent verification of the P1 Lean formalization (2026-12-03 UTC)

Two tagged commits were verified. Each went through:
- a fresh-environment rebuild
- a full-closure audit
- `#print axioms`
- leanexport plus nanoda, the independent Rust kernel

| | A. frozen tag | B. AST tag (current default of the script) |
|---|---|---|
| tag | `p1-formal-freeze-2026-12-02` | `p1-ast-toplevel-2026-12-02` |
| commit | `62cc979a6e184566469c7d1804ad789897040176` | `2ee1c9a68fe33dd6f01cf72d0480ea46d74619dd` (child of A; adds `P1Lean/AST.lean`, `P1Lean/Independent/{A,B}.lean`, `P1Lean/AST_AUDIT.md`, 3 imports in `P1Lean.lean`) |
| declarations | the 11 `P1.*_final` results | the same 11, plus `amir_shapira_tyomkyn_question`, `amir_shapira_tyomkyn_quantitative`, `ASTA_question`, `ASTB_question` |
| `lake build` | Build completed successfully (18317 jobs), 13 P1Lean modules | Build completed successfully (18323 jobs), 16 P1Lean modules |
| axioms (each root) | `[propext, Classical.choice, Quot.sound]` ×11 | `[propext, Classical.choice, Quot.sound]` ×15 |
| closure audit | all pass; union 30,674 constants | all pass; union 30,741 constants |
| nanoda 0.4.31 | **Checked 31275 declarations with no errors** | **Checked 31344 declarations with no errors** |
| export sha256 | `1875bcc22054341bcba39b6199d7119e03966e940e80791974b8245c34ccfc28` | `2e74e36dab1245a1383dc2dcd59b11169f23937934ef9288c6caa444cdccc6f6` |
| wall time | 4 min 5 s | 4 min 29 s |
| evidence | `evidence-freeze/` | `evidence-ast/` |

What both commits share:
- toolchain `leanprover/lean4:v4.37.0-rc1`
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- identical `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`
- identical package checkouts (table in §A.1)
- identical toolchain binary hashes (§A.4.4)

`Final.lean` is byte-identical in the two commits (sha256 `a2770da6…`).

How to reproduce: `REPRODUCE.md`.

---

# Part B: tag `p1-ast-toplevel-2026-12-02`

## B.1 Setup

| parameter | value |
|---|---|
| tree | `33b2d2ec6f3f62ee169479c15e065bf57d940190`. sha256(`git ls-tree -r HEAD`) = `deedf6fb3da05adafafb73a5cdea19b0da2dfee365137517b595c8ef5b1e5fbd` |
| source listing | sha256 of (`sha256sum` of all 23 tracked files, sorted) = `73bbd0fa7f38907beb1568657ffa86f3283d2032fab0591519c4910f66b95bb9` |
| new files (sha256) | `AST.lean` `dfca85aac01864af5c30585adea2ee27bd29ba2758a0c03b61b291b0b695d636`<br>`Independent/A.lean` `280db3cdab08fb2159ee417ab1e9e97a6109a9dde9762afc2a584838e69577d8`<br>`Independent/B.lean` `bd523b4fcdbd97b6077fa15705c3a1c8799842bc725e0aad69936385a12c2042`<br>`AST_AUDIT.md` `e971a691…`<br>`P1Lean.lean` `65da2ada…` |
| script / audit | `reproduce-clean.sh` `e4244f7d1d12873cd39b5f6a446bbce08a606aa70571492f8326e229aa0665eb`<br>`Audit.lean` `85ce3eb931c5ad8cafd72bcf1641c0c9ba2ab1ab24259d1576cac8dde81b3f49` |
| WORKDIR | `$WORKDIR` (new; fresh elan, toolchain, clone and Mathlib cache) |
| other parameters | `CAPPER=systemd`, `CAP_MEM=32G`, `SLOTS=12`, `NANODA_THREADS=16`<br>`EXPORT_MODULE=P1Lean.AST`, `EXPORT_DECLS` = the 15 declarations<br>`INDEP_A_ORIG`/`INDEP_B_ORIG` = the original `independent-{A,B}/AST/Question.lean` |
| start / end | 2026-12-03 02:45:42 / 02:50:11 UTC |

## B.2 Steps

| step | wall | user s | sys s | max RSS | cgroup peak | outcome |
|---|---|---|---|---|---|---|
| a toolchain install | 1:05 | 5 | 5 | 96 MB | – | ok |
| b `cache get` | 1:27 | 71 | 67 | 0.9 GB | 8.4 GB | `Decompressed 9133 file(s)` |
| b `lake build` | 0:41 | 83 | 37 | 5.2 GB | 3.0 GB | **Build completed successfully (18323 jobs)**:<br>• 0 errors<br>• only the 16 P1Lean modules compiled<br>• 13 sorry warnings, all in `Statements.lean`<br>• tracked tree unchanged |
| b `lake build P1Lean.AST` | 0:05 | 7 | 3 | 0.9 GB | 0.5 GB | up to date |
| c source scan | 0 s | – | – | – | – | no hard-fail token. The new files contain no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `set_option`, `#eval` or `run_cmd`. Their only `sorry` is comment text at `AST.lean:22` |
| d `#print axioms` ×15 | 0:04 | 2 | 2 | 4.8 GB | 0.5 GB | all `[propext, Classical.choice, Quot.sound]` |
| d `Audit.lean` | 0:49 | 43 | 3 | 7.5 GB | 2.5 GB | all checks pass |
| e `leanexport` | 0:12 | 9 | 2 | 6.9 GB | 1.0 GB | 180,345,468 bytes, 3,355,640 lines |
| e `nanoda_bin` | 0:03 | 19 | 0 | 0.3 GB | 0.3 GB | **Checked 31344 declarations with no errors** |

## B.3 Independent formalizations: the copies are verbatim

The script hashed each copy, hashed each original, and diffed them (`evidence-ast/independent-copies.txt`):

| file | original sha256 | copy sha256 | `diff original copy` |
|---|---|---|---|
| A | `3b2e3f9b4edfa5cc75d3866641fbc314fd33e4d233a421706f2e822cfd59b55b` | `280db3cd…` | only `15c15 namespace AST → namespace ASTA` and `194c194 end AST → end ASTA` |
| B | `a7351ad40527633c8dcda237830a15666915561f66bccaee8c0c6bed216d70af` | `bd523b4f…` | only `16c16 namespace AST → namespace ASTB` and `330c330 end AST → end ASTB` |

These hashes match the provenance table in `P1Lean/AST_AUDIT.md` §1.

## B.4 Closure audit (`evidence-ast/audit.out`)

All 15 closures pass every check:
- exactly `[Classical.choice, Quot.sound, propext]`
- no `sorryAx`
- no `ofReduce*`, `reduce*` or `trustCompiler`
- no sorry'd `Statements.lean` theorem
- 0 partial and 0 unsafe constants
- no module outside core, Mathlib (with its dependencies) and P1Lean
- the same 2 opaque constants as in Part A (`Lean.opaqueId`, `String.Internal.append`)
- 73 distinct `@[extern]`/`@[implemented_by]` constants, all from Lean core

The 11 `*_final` closures are identical in size to Part A. The statement-identity and
negative-control checks pass again (11/11 and 3/3).

| root | closure constants | modules |
|---|---|---|
| amir_shapira_tyomkyn_question | 30,643 | 1,130 |
| amir_shapira_tyomkyn_quantitative | 30,635 | 1,131 |
| ASTA_question | 30,677 | 1,131 |
| ASTB_question | 30,671 | 1,131 |
| (the 11 `P1.*_final`) | as in §A.4.2 | |
| **union of all 15** | **30,741** (450 from P1Lean) | |

**Self-containedness of the statements.** This check is new in this version of `Audit.lean`.
For each root it takes the constants in the root's *type*, and everything reachable from them
through definitions. It reports which of those come from P1Lean modules.

| root | P1Lean constants in the statement | modules reachable from the statement, other than core/Mathlib |
|---|---|---|
| `amir_shapira_tyomkyn_question` | none | none |
| `amir_shapira_tyomkyn_quantitative` | none | none |
| `ASTA_question` | `ASTA.ASTQuestion` (and 10 more `ASTA` definitions under it) | `P1Lean.Independent.A` only |
| `ASTB_question` | `ASTB.ASTQuestion` (and 10 more `ASTB` definitions under it) | `P1Lean.Independent.B` only |
| `P1.*_final` | `P1.*` definitions | `P1Lean.Defs` (theoremD family: also `P1Lean.Statements`, for `expB`/`saveC`) |

So:
- The two `amir_shapira_tyomkyn_*` statements mention only Mathlib and core notions, as their
  docstring says.
- `ASTA_question` and `ASTB_question` are stated purely in terms of the unmodified
  independent definitions. No P1 definition leaks into their statements.

## B.5 Export and nanoda

```
command:  lake env leanexport P1Lean.AST -- amir_shapira_tyomkyn_question amir_shapira_tyomkyn_quantitative
            ASTA_question ASTB_question <the 11 P1.*_final>
export:   p1.ndjson  180,345,468 bytes
          sha256 2e74e36dab1245a1383dc2dcd59b11169f23937934ef9288c6caa444cdccc6f6
nanoda:   nanoda_bin 0.4.31, sha256 5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe
config:   evidence-ast/nanoda.json: permitted axioms [propext, Classical.choice, Quot.sound], pp_declars = the 15
output:   Checked 31344 declarations with no errors
```

**Declaration count.** The export holds 31,344 declarations:

| kind | count |
|---|---|
| thm | 22,246 |
| def | 6,793 |
| inductive | 736 |
| quot | 4 |
| axiom | 3 |
| opaque | 2 |

That is exactly the 30,741-constant union closure plus 603 auto-generated `.rec` recursors.
Nothing is missing, and every extra constant is a recursor.

**Determinism.** A second export from the same oleans gave the same sha256.

**Statements printed back.** nanoda printed both top-level statements back from the export
(`evidence-ast/nanoda-pp.txt`). They use only `Finset`, `Fin`, `Function.Embedding`,
`Finset.powersetCard`, `Finset.image`, `Pairwise`/`Disjoint`, `Real.logb`, real powers and
`Nat.choose`. Their hypothesis binders are anonymous (`a._@._internal._hyg.0`) because the source
writes them as `4 ≤ r → …`. I compared them by hand with the source in `AST.lean` and they agree.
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

`amir_shapira_tyomkyn_quantitative` has the same hypotheses on `H`, with `2 ≤ r` and `r ≤ f`.
It concludes with:
- `∃ c, c = (r−1)/(4·C(f,r)·(r−1)+1) ∧ 0 < c ∧ ∃ t₀, ∀ t ≥ t₀, …`
- `Real.logb 2 n < (t+1)^(r−1−c)`

nanoda prints the other two declarations as `theorem ASTA_question : ASTA.ASTQuestion` and
`theorem ASTB_question : ASTB.ASTQuestion`. Those `Prop`s are defined in the verbatim copies.

## B.6 Hashes

- `evidence-ast/hashes.txt` lists all tracked files, the oleans and the packages.
- The package table is identical to §A.1. It was checked by diffing the two `hashes.txt` package
  sections.
- The toolchain, elan and nanoda binaries have the same hashes as in §A.4.4.
- Generated inputs:
  - `AxiomCheck.lean`: `e0842f5a5afb926d2122f17a04dbaba51d54ec2c65265c952d36180071f71426`
  - `nanoda.json`: `e2b98767eea2656435d664487c07f954d8d00601ca9a223b4beada008986235e`

---

# Part A: tag `p1-formal-freeze-2026-12-02`

This run used the earlier script and audit file, `evidence-freeze/reproduce-clean.sh`
(`6e2070ce…`) and `evidence-freeze/Audit.lean` (`86cce79c…`). The current versions differ in
three ways:
- different defaults (the AST tag)
- the optional independent-copy diff
- the statement self-containedness report

## A.1 What was checked

| item | value |
|---|---|
| repository | P1Lean (Lean 4 formalization of `attempts/P1/proof-v3.md`). `REPO_URL` = local repo (PLACEHOLDER for the public URL) |
| tag / commit | `p1-formal-freeze-2026-12-02` (lightweight) = `62cc979a6e184566469c7d1804ad789897040176` |
| tree | `64d8f022fae5cdf3fb1ec14ac163a0e145900324`. sha256(`git ls-tree -r HEAD`) = `94fc078e05e9b5b4ebcc1086a5600595db793672f79b108c8ae84669227d0633` |
| source listing | sha256 of (`sha256sum` of all 19 tracked files, sorted) = `03caec3ba0577e3a5c61aecd1db27cfa368d1413d6d13365a36f211772210be0` (the per-file table is in `evidence-freeze/hashes.txt`) |
| toolchain | `leanprover/lean4:v4.37.0-rc1`. `Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| main declarations (module `P1Lean.Final`) | `P1.theorem1_final`, `P1.corollary2_final`, `P1.corollary3_final`, `P1.lemma61_final`, `P1.lemma61_count_final`, `P1.theoremD_final`, `P1.theoremD_ramsey_final`, `P1.theoremD_ramseyR_final`, `P1.theoremC_final`, `P1.theoremC_littleO_final`, `P1.hb_le_final` |

Package revisions after `lake exe cache get` in the clean run. In every case the manifest revision
equals the checked-out HEAD, and every work tree is clean.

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

## A.2 Setup of the run

| parameter | value |
|---|---|
| script | `reproduce-clean.sh`, sha256 `6e2070ce27d7a25689cd8c455fac876686ab3af131f9b08e8a44c4e47fd9d36e` |
| audit script | `Audit.lean`, sha256 `86cce79c9b2082b2ad8bc3bf59f5b4eb7fc7b1a11f1bb44d34cdbaefa0b6915f` |
| WORKDIR | `$WORKDIR` (did not exist before the run) |
| CAPPER / CAP_MEM | `systemd` (built-in `systemd-run --user --scope`, MemoryMax 32G, 16-core quota) / `32G` |
| SLOTS / NANODA_THREADS | 12 / 16 |
| EXPORT_MODULE / EXPORT_DECLS | `P1Lean.Final` / the 11 declarations above |
| machine | x86-64 Linux, 48 cores, 123 GB RAM, shared with other jobs |
| start / end | 2026-12-03 02:36:13 UTC / 02:40:18 UTC |

**Isolation.**
- elan `v4.4.0` was installed fresh into `$WORKDIR/elan`. Tarball sha256:
  `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2`.
- The toolchain was installed by `elan toolchain install`.
- Every Lake and Lean command ran under `env -i` with `HOME=$WORKDIR/home`, so the user's elan,
  `~/.cache/mathlib` and any `LAKE_*` setting were not visible.
- The Mathlib cache (9,133 files) was downloaded into `$WORKDIR/home/.cache/mathlib`.
- Every Lake package was cloned fresh from GitHub at its manifest revision.
- P1Lean was a fresh `git clone` at the tag. No `.lake` or olean from the developer's checkout
  was used.
- `lake build` compiled only the 13 P1Lean modules. No Mathlib module was rebuilt.
- After the build, `git status` of the clone was empty.

## A.3 Steps, timings, results

| step | wall | user s | sys s | max RSS | cgroup peak | outcome |
|---|---|---|---|---|---|---|
| 0 clone + checks | 0.0 s | 0 | 0 | 5 MB | – | HEAD `62cc979a…`, toolchain and Mathlib pins as expected |
| a elan + `toolchain install` | 1:09 | 5 | 6 | 96 MB | – | ok |
| b `lake exe cache get` | 1:26 | 71 | 64 | 0.9 GB | 9.7 GB* | `Decompressed 9133 file(s)` |
| b `lake build` | 0:36 | 76 | 21 | 5.8 GB | 1.9 GB | **Build completed successfully (18317 jobs)**. 0 errors. 13 `declaration uses 'sorry'` warnings, all in `P1Lean/Statements.lean` (the intended target stubs) |
| b `lake build P1Lean.Final` | 0:05 | 7 | 3 | 0.9 GB | 0.6 GB | up to date |
| c source scan | 0 s | – | – | – | – | no hard-fail token (see §A.4.1) |
| d `#print axioms` ×11 | 0:03 | 2 | 2 | 5.1 GB | 0.5 GB | all `[propext, Classical.choice, Quot.sound]` |
| d `Audit.lean` | 0:29 | 24 | 3 | 7.6 GB | 2.1 GB | all checks pass (§A.4.2) |
| e `leanexport` | 0:12 | 9 | 2 | 7.1 GB | 1.1 GB | 179,943,961 bytes, 3,347,588 lines |
| e `nanoda_bin` | 0:03 | 17 | 0 | 0.3 GB | 0.3 GB | **Checked 31275 declarations with no errors** |
| total | **4:05** | ≈ 210 | ≈ 100 | | | |

\* The `cache get` peak is mostly page cache from writing the decompressed oleans.

## A.4 Findings

### A.4.1 Source scan (tracked `.lean` files at the tag)

- `native_decide`, `decide := true`, `ofReduceBool`/`ofReduceNat`, `trustCompiler`: no hits.
- `axiom` declarations, `admit`, `debug.*` / `skipKernelTC`: no hits.
- `implemented_by`, `@[extern]`, `unsafe`, `opaque`, `partial`, `addDecl`: no hits.
- `#eval`, `run_cmd`, custom `elab`/`macro`: no hits.
- The only `set_option`s are `linter.unusedSectionVars false` (6 files) and
  `linter.unusedVariables false` (`Theorem1.lean`).
- `sorry` appears only as:
  - the 13 statement stubs of `P1Lean/Statements.lean`: `hb_le`, `theorem1`, `corollary2`,
    `corollary3`, `betaB_spec`, `theoremB`, `lemma61`, `lemma61_count`, `theoremD`,
    `theoremD_ramsey`, `theoremD_ramseyR`, `theoremC`, `theoremC_littleO`
  - comment text in `Final.lean:9`, `Lemma61.lean:6` and `Statements.lean:4`

  No other non-comment `sorry` or `admit` occurs anywhere.

### A.4.2 Closure audit (`evidence-freeze/audit.out`)

The traversal follows, from each root:
- types
- definition values
- theorem proofs
- opaque values
- inductive constructors and mutual blocks
- recursors' mutual blocks

**Every one of the 11 closures has:**
- exactly the axioms `[Classical.choice, Quot.sound, propext]`
- `sorryAx` absent
- `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.reduceBool`, `Lean.reduceNat` and
  `Lean.trustCompiler` absent
- none of the 13 sorry'd `Statements.lean` theorems (`theoremB`, `betaB_spec`, …), as a forbidden-constant check
- 0 partial and 0 unsafe constants
- no module outside core, Mathlib (with its dependencies) and P1Lean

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
| **union of all 11** | **30,674** | | | | | 384 | |

Notes on the audit:
- **"other deps" constant.** The single constant is `Aesop.BuiltinRules.not_intro`, a theorem
  from Aesop.
- **Constants from `Statements.lean`.** The closures of the theoremD/theoremD_ramsey(R) roots
  reach three of them: `P1.expB`, `P1.expB._proof_1` and `P1.saveC`. These are the exponent
  definitions of Theorem D. They are noncomputable real-valued `def`s, sorry-free, and part of
  the statements. No sorry'd theorem of that file is reachable.
- **Opaque constants.** In every closure there are exactly two: `Lean.opaqueId` and
  `String.Internal.append`.
- **`@[extern]` and `@[implemented_by]` constants.** There are 54–56 `@[extern]` constants
  (`Nat.add`, `Nat.gcd`, `Array.push`, …) and 15–17 `@[implemented_by]` constants (`ctorIdx`
  helpers, `Array.foldlM`, `List.attachWith`, `Nat.repr`, `Lean.Name.*`). All of them are core
  Lean.
  - These attributes affect only compiled code. The kernel uses the logical definitions.
  - Nothing reaches them through `ofReduceBool`.
  - No P1Lean or Mathlib constant carries either attribute.
- **Statement identity.** The type of each `X_final` is `Expr`-equal to the type of the target
  `X` in `P1Lean/Statements.lean`, with the same universe parameters (11/11 `true`). This is
  stronger than the `example : type_of% @X := @X_final` defeq checks in `Final.lean`.
- **Negative control.** The same traversal finds `sorryAx` in the closures of `P1.theorem1`,
  `P1.theoremD` and `P1.theoremB` (the stubs). Across the whole library, exactly the 13 stub
  theorems use `sorryAx` directly, and none of them is in the union closure.

### A.4.3 Export and nanoda

```
leanexport meta: {"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},
                  "lean":{"githash":"0b77e12952ad39077d80d8bd6b66d601f225c321","version":"4.37.0-rc1"}}
command:         lake env leanexport P1Lean.Final -- <the 11 declarations>
export:          p1.ndjson  179,943,961 bytes
                 sha256 1875bcc22054341bcba39b6199d7119e03966e940e80791974b8245c34ccfc28
nanoda:          nanoda_bin 0.4.31 (embedded version string; the binary ships in the toolchain's bin/)
config:          evidence-freeze/nanoda.json: permitted_axioms [propext, Classical.choice, Quot.sound],
                 unpermitted_axiom_hard_error false, nat/string extensions on, pp_declars = the 11
output:          Checked 31275 declarations with no errors
```

**Declaration count.** The export holds 31,275 declarations:

| kind | count |
|---|---|
| thm | 22,206 |
| def | 6,770 |
| inductive | 734 |
| quot | 4 |
| axiom | 3 |
| opaque | 2 |

This is exactly the 30,674-constant union closure plus 601 auto-generated `.rec` recursors of
inductives in the closure. The export emits recursors, while the closure traversal reaches them
only where they are used. The reconciliation was done by parsing the export's name table: no
constant of the closure is missing, and every extra constant is a recursor. The export's axioms
are exactly the three permitted ones.

**Determinism.** A second `leanexport` from the same oleans gave the same sha256.

**Statements printed back.** nanoda printed each statement back from the export
(`evidence-freeze/nanoda-pp.txt`). I compared them by hand with `P1Lean/Statements.lean` and
`P1Lean/Final.lean`, and they agree. There is one cosmetic difference: the 5 roots stated as
`type_of% @X` show hygienic instance-binder names, e.g.
`inst._@.P1Lean.Theorem1.…_hyg.4 : DecidableEq α`. They state only the 11 theorems, followed by
the three axioms.

Example (`hb_le_final`, inequality (1.1)):
```
theorem P1.hb_le_final (η : Real) (h0 : LT.lt (OfNat.ofNat 0) η) (h1 : LE.le η (OfNat.ofNat 1)) :
  LE.le (P1.hb η)
    (HMul.hMul η (Real.logb (OfNat.ofNat 2) (HDiv.hDiv (Real.exp (OfNat.ofNat 1)) η))) :=
  _
```

### A.4.4 Binary and artefact checksums (sha256)

| file | sha256 |
|---|---|
| export `p1.ndjson` | `1875bcc22054341bcba39b6199d7119e03966e940e80791974b8245c34ccfc28` |
| `bin/nanoda_bin` (0.4.31) | `5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe` |
| `bin/lean` | `d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490` |
| `bin/lake` | `2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429` |
| `bin/leanexport` | `4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542` |
| `lib/lean/libleanshared.so` | `5ec16eaf15dec017177f8a5bb7e496588101fea78c45171729fee99d1a857fcd` |
| `elan` (v4.4.0) | `54238e7fc23ede3da0d3705830b1c81c86d1e6e3e4886395e2f9f16375ad0d9b` |
| elan tarball | `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2` |
| `Audit.lean` | `86cce79c9b2082b2ad8bc3bf59f5b4eb7fc7b1a11f1bb44d34cdbaefa0b6915f` |
| `AxiomCheck.lean` (generated) | `2da90e288c10211442e391b5967f5589a5b492fb27514709d4f3bc2a4d0208eb` |
| `nanoda.json` (generated, has WORKDIR paths) | `4986ea34982701aa28b777bb552c7fd65cbb67437c783f5638d1f356eb8f9c2c` |

The toolchain binary hashes (`nanoda_bin`, `lean`, `lake`, `leanexport`, `libleanshared.so`) are
identical to those recorded in the Erdős 820 clean run, which used the same toolchain.

`evidence-freeze/hashes.txt` also lists:
- every tracked source file (for example `Final.lean` `a2770da6…`, `Statements.lean` `bb3a4d1a…`)
- the P1Lean oleans. These are informational: oleans are not expected to be bit-reproducible
  across machines.

## A.5 Scope: what this does and does not establish

- **Established.** Starting from source at the tag, a fresh toolchain and a fresh Mathlib cache:
  - Lean's kernel accepts all P1Lean declarations.
  - The 11 main results depend only on the three standard axioms.
  - The 11 main results have the exact types of the target statements in `Statements.lean`.
  - An independent kernel (nanoda) re-checks the entire closure, Mathlib included, with only
    those axioms permitted.
- **Trusted.** `leanexport` and the olean loader (for nanoda). Lean's elaborator environment (for
  `#print axioms` and the audit). The Mathlib cache oleans, as far as the Lean build is
  concerned; nanoda re-checks them.
- **Not established.** That the definitions in `P1Lean/Defs.lean` (`sigmaDens`, `etaDefect`,
  `hb`, `IsDense`, `RamseyWitness`, `ramseyR`, `ContainsK`, …) and `expB`/`saveC` capture the
  paper's notions. This is the human-checked mapping in `P1Lean/STATEMENTS.md`. Compare it with
  the printed statements.
- **Not proved, by design.** `theoremB` and `betaB_spec` (the k-uniform Rödl–Schacht part). The
  audit confirms that none of the 11 results depends on them.
- **Not run.** `leanchecker` (Lean's own replay checker). It was not needed, because nanoda
  covers the independent re-check.

## Files

All paths are relative to this directory.

| file | contents |
|---|---|
| `Audit.lean` | closure audit (current version; roots from `AUDIT_DECLS`, default the 11 `*_final`) |
| `reproduce-clean.sh` | clean-room script (current version; default: AST tag, 15 declarations) |
| `REPRODUCE.md` | instructions |
| `VERIFICATION.md` | this record |
| `evidence-ast/` | Part B outputs, listed below |
| `evidence-freeze/` | Part A outputs, plus the script versions used: `Audit.lean`, `reproduce-clean.sh` |

Each `evidence-*` directory holds:
- `run.out`, `summary.txt`, `axioms.out`, `audit.out`
- `closures.tar.gz` (per-root closure and module TSVs)
- `nanoda.json`, `nanoda.log`, `nanoda-pp.txt`, `export.sha256`
- `hashes.txt`, `build-report.txt`, `source-scan.txt`, `sorry-outside-statements.txt` (empty)
- `AxiomCheck.lean`, `lean-version.txt`, `p1-commit.txt`, `elan-tarball.sha256`
- `logs/`
- in `evidence-ast/` only: `independent-copies.txt`

The exports themselves (180 MB each) were not copied. They are at
`$WORKDIR/out/export/p1.ndjson` (A) and `$WORKDIR/out/export/p1.ndjson` (B).

**Developer checkout.** It now sits at `2ee1c9a` with a clean tree. Neither verification wrote to
tracked files there; both cloned the tag fresh.

## Part C: clean-room run from the published repository (2026-12-03 UTC)

- **Command:** `WORKDIR=<fresh> EXPECTED_COMMIT=7feee3082963d83dde7f7488f66c56abe30116ce bash reproduce-clean.sh`, using the script defaults: `REPO_URL=https://github.com/righi/hypergraph-erdos-hajnal-ast.git`, `REPO_REF=preprint-2026-12-02` and `LEAN_SUBDIR=lean`.
- **Build:** `Build completed successfully (18323 jobs)`, with 0 errors. Only the 16 P1Lean modules were compiled. The only sorry warnings are the 13 intended stubs in `Statements.lean`.
- **Axioms:** all 15 declarations depend only on `[propext, Classical.choice, Quot.sound]`, and the closure audit passed.
- **nanoda 0.4.31:** `Checked 31344 declarations with no errors`.
- **Export sha256:** `2e74e36dab1245a1383dc2dcd59b11169f23937934ef9288c6caa444cdccc6f6`. This is **byte-identical** to the Part B export from the development tag `p1-ast-toplevel-2026-12-02`, so the published repository reproduces exactly the verified kernel terms.
- **Wall time:** about 4 min 20 s.
- **Evidence:** `evidence-github/`.
