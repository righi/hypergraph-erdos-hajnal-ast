#!/bin/bash
# Clean-room reproduction and independent check of the P1 Lean formalization (P1Lean):
# fresh elan + pinned toolchain, fresh clone at the frozen tag, fresh Mathlib cache, build,
# axiom/closure audit, leanexport of the main declarations, nanoda re-check, sha256 records.
#
# Steps (each leaves a stamp in $WORKDIR/stamps; re-running resumes after the last completed
# step; delete a stamp, and those after it, to redo a step):
#   0  clone REPO_URL, check out REPO_REF, verify it is EXPECTED_COMMIT
#   a  fresh ELAN_HOME, install the pinned toolchain (throttled view: lean = flock semaphore)
#   b  `lake exe cache get`, `lake build` (default target) and `lake build $EXPORT_MODULE`
#   c  source scan (grep) of the clone for native_decide / axiom / sorry / unsafe / ... tokens
#   d  standalone `#print axioms` + `#check` of EXPORT_DECLS; Audit.lean (closure audit)
#   e  leanexport of EXPORT_DECLS; nanoda_bin on the export
#   h  sha256 of export, binaries, source tree, audit inputs; pinned package revisions
#   s  summary of key lines
#
# Parameters (environment variables):
#   WORKDIR         work directory (default $WORKDIR); must be empty, absent, or ours
#   REPO_URL        git URL (default https://github.com/righi/hypergraph-erdos-hajnal-ast.git)
#   REPO_REF        tag/commit to check out (default preprint-2026-12-02)
#   EXPECTED_COMMIT optional full commit hash that REPO_REF must resolve to
#   LEAN_SUBDIR     Lake project directory inside the clone (default lean)
#   The recorded runs (VERIFICATION.md) used the development repository, in which the Lake
#   project is at the root: REPO_REF=p1-ast-toplevel-2026-12-02, LEAN_SUBDIR=.,
#   EXPECTED_COMMIT=2ee1c9a68fe33dd6f01cf72d0480ea46d74619dd.
#   EXPORT_MODULE   module that imports all EXPORT_DECLS (default P1Lean.AST)
#   EXPORT_DECLS    space-separated top-level declarations to audit, export and check
#                   (default: the 4 AST theorems of P1Lean/AST.lean + the 11 main results of
#                   P1Lean/Final.lean). Add later theorems here (and set EXPORT_MODULE to a
#                   module importing them, e.g. P1Lean).
#                   The frozen tag is checked with
#                     REPO_REF=p1-formal-freeze-2026-12-02
#                     EXPECTED_COMMIT=62cc979a6e184566469c7d1804ad789897040176
#                     EXPORT_MODULE=P1Lean.Final  EXPORT_DECLS="<the 11 P1.*_final>"
#   INDEP_A_ORIG, INDEP_B_ORIG  optional: original files of the two independent formalizations;
#                   if set, step c diffs them against P1Lean/Independent/{A,B}.lean.
#   AUDIT_LEAN      the closure-audit script (default: Audit.lean next to this script)
#   CAP_MEM         memory cap for heavy steps (default 32G)
#   CAPPER          systemd (default: systemd-run --user --scope, MemoryMax=CAP_MEM, 16 cores),
#                   none (uncapped; memory.peak then not measured), or a path to a wrapper
#                   called as  CAPPER <mem> <cmd...>
#   SLOTS           max concurrent `lean` compilations (default 12)
#   NANODA_THREADS  (default 16)
#
# Network: GitHub (elan release, Lean toolchain, Lake package clones) and cache.mathlib.org.
#
# Every heavy command runs under `env -i` with HOME, XDG_CACHE_HOME and MATHLIB_CACHE_DIR inside
# WORKDIR, so no user-level elan, Lake artifact cache, Mathlib cache or LAKE_* variable is used.
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
WORKDIR=${WORKDIR:-$WORKDIR}
REPO_URL=${REPO_URL:-https://github.com/righi/hypergraph-erdos-hajnal-ast.git}
REPO_REF=${REPO_REF:-preprint-2026-12-02}
EXPECTED_COMMIT=${EXPECTED_COMMIT:-}   # optional: full commit hash REPO_REF must resolve to
LEAN_SUBDIR=${LEAN_SUBDIR:-lean}       # Lake project directory inside the clone ("." if at root)
EXPORT_MODULE=${EXPORT_MODULE:-P1Lean.AST}
EXPORT_DECLS=${EXPORT_DECLS:-"amir_shapira_tyomkyn_question amir_shapira_tyomkyn_quantitative ASTA_question ASTB_question P1.theorem1_final P1.corollary2_final P1.corollary3_final P1.lemma61_final P1.lemma61_count_final P1.theoremD_final P1.theoremD_ramsey_final P1.theoremD_ramseyR_final P1.theoremC_final P1.theoremC_littleO_final P1.hb_le_final"}
AUDIT_LEAN=${AUDIT_LEAN:-$SCRIPT_DIR/Audit.lean}
CAP_MEM=${CAP_MEM:-32G}
CAPPER=${CAPPER:-systemd}
SLOTS=${SLOTS:-12}
NANODA_THREADS=${NANODA_THREADS:-16}

ELAN_VERSION=v4.4.0
ELAN_URL=https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz
EXPECTED_TOOLCHAIN=leanprover/lean4:v4.37.0-rc1
EXPECTED_MATHLIB=31ce06eaadf4a200c0e1407c5f10953cf606b8f8

CLONE=$WORKDIR/src
REPO=$CLONE/$LEAN_SUBDIR
H=$WORKDIR/home
export ELAN_HOME=$WORKDIR/elan
LOGS=$WORKDIR/logs
OUT=$WORKDIR/out
STAMPS=$WORKDIR/stamps
mkdir -p "$WORKDIR" "$H/.cache" "$LOGS" "$OUT" "$STAMPS"

tcname() { sed -e 's#/#--#' -e 's#:#---#' <<<"$1"; }
LEAN_TC=$ELAN_HOME/toolchains/$(tcname "$EXPECTED_TOOLCHAIN")
TC=$WORKDIR/tc

log() { echo "[$(date -u +%FT%TZ)] $*" | tee -a "$LOGS/steps.log"; }

light() {  # light NAME CMD...: uncapped, timed
  local n=$1; shift
  /usr/bin/time -v -o "$LOGS/$n.time" "$@" >"$LOGS/$n.log" 2>&1
}

# capped NAME CMD...: memory-capped scope, clean environment; output -> $LOGS/NAME.log,
# rusage -> NAME.time, cgroup memory.peak (bytes) -> NAME.peak
capped() {
  local n=$1; shift
  local wrap=()
  case $CAPPER in
    none) ;;
    systemd) wrap=(systemd-run --user --scope --quiet --unit="p1clean-$n-$(date +%s%N)"
                   -p MemoryMax="$CAP_MEM" -p MemorySwapMax=0 -p CPUQuota=1600% nice -n 10);;
    *) wrap=("$CAPPER" "$CAP_MEM");;
  esac
  /usr/bin/time -v -o "$LOGS/$n.time" "${wrap[@]}" \
    env -i HOME="$H" XDG_CACHE_HOME="$H/.cache" MATHLIB_CACHE_DIR="$H/.cache/mathlib" \
      ELAN_HOME="$ELAN_HOME" PATH="$TC/bin:/usr/local/bin:/usr/bin:/bin" LANG=C.UTF-8 \
      AUDIT_OUT="$OUT/audit" AUDIT_DECLS="$EXPORT_DECLS" \
    /bin/bash -c 'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); "${@:2}"; rc=$?
                  cat "/sys/fs/cgroup$cg/memory.peak" > "$1" 2>/dev/null || true; exit $rc' \
      _ "$LOGS/$n.peak" "$@" >"$LOGS/$n.log" 2>&1
}

step() {  # step ID FUNCTION
  local id=$1 fn=$2
  if [ -e "$STAMPS/$id" ]; then log "skip $id ($fn): done"; return; fi
  log "start $id ($fn)"
  local t0=$SECONDS
  "$fn"
  touch "$STAMPS/$id"
  log "done  $id ($fn) in $((SECONDS - t0)) s"
}

# ---------------------------------------------------------------------------------------------
s0_clone() {
  rm -rf "$CLONE"
  light 0-clone git clone -q "$REPO_URL" "$CLONE"
  git -C "$CLONE" checkout -q --detach "$REPO_REF"
  local head; head=$(git -C "$CLONE" rev-parse HEAD)
  echo "$head" | tee "$OUT/p1-commit.txt"
  if [ -n "$EXPECTED_COMMIT" ]; then
    [ "$head" = "$EXPECTED_COMMIT" ] || { echo "HEAD $head != EXPECTED_COMMIT $EXPECTED_COMMIT"; exit 1; }
  fi
  [ ! -e "$REPO/.lake" ] || { echo "fresh clone unexpectedly has .lake"; exit 1; }
  [ "$(tr -d '[:space:]' < "$REPO/lean-toolchain")" = "$EXPECTED_TOOLCHAIN" ] || { echo "toolchain pin differs"; exit 1; }
  grep -q "rev = \"$EXPECTED_MATHLIB\"" "$REPO/lakefile.toml" || { echo "Mathlib pin differs"; exit 1; }
}

sa_toolchain() {
  rm -rf "$ELAN_HOME" "$WORKDIR/elan-dl"; mkdir -p "$WORKDIR/elan-dl"
  light a-elan-download curl -fsSL -o "$WORKDIR/elan-dl/elan.tar.gz" "$ELAN_URL"
  sha256sum "$WORKDIR/elan-dl/elan.tar.gz" | tee "$OUT/elan-tarball.sha256"
  tar -C "$WORKDIR/elan-dl" -xzf "$WORKDIR/elan-dl/elan.tar.gz"
  env -i HOME="$H" ELAN_HOME="$ELAN_HOME" PATH=/usr/bin:/bin \
    "$WORKDIR/elan-dl/elan-init" -y --no-modify-path --default-toolchain none >"$LOGS/a-elan-init.log" 2>&1
  light a-toolchain-install env -i HOME="$H" ELAN_HOME="$ELAN_HOME" PATH=/usr/bin:/bin \
    "$ELAN_HOME/bin/elan" toolchain install "$EXPECTED_TOOLCHAIN"
  "$LEAN_TC/bin/lean" --version | tee "$OUT/lean-version.txt"
  # throttled toolchain view: symlink farm; `lake` copied so that it resolves `lean` to the wrapper
  rm -rf "$TC"; mkdir -p "$TC/bin" "$WORKDIR/sem"; echo "$SLOTS" > "$WORKDIR/slots"
  for f in "$LEAN_TC"/*; do [ "$(basename "$f")" = bin ] || ln -sfn "$f" "$TC/$(basename "$f")"; done
  for f in "$LEAN_TC"/bin/*; do
    case $(basename "$f") in lake) cp -a "$f" "$TC/bin/";; lean) ;; *) ln -sfn "$f" "$TC/bin/";; esac
  done
  cat > "$TC/bin/lean" <<EOF
#!/bin/bash
real=$LEAN_TC/bin/lean
N=\$(cat $WORKDIR/slots 2>/dev/null || echo 4)
case " \$* " in *.lean\ *) ;; *) exec "\$real" "\$@";; esac
while :; do
  for i in \$(seq 1 \$N); do
    exec 9>$WORKDIR/sem/\$i
    if flock -n 9; then "\$real" "\$@"; exit \$?; fi
    exec 9>&-
  done
  sleep 0.5
done
EOF
  chmod +x "$TC/bin/lean"
}

sb_build() {
  cd "$REPO"
  capped b-cache-get "$TC/bin/lake" exe cache get
  tail -3 "$LOGS/b-cache-get.log"
  capped b-build "$TC/bin/lake" build --no-ansi
  tail -2 "$LOGS/b-build.log"
  capped b-build-export-module "$TC/bin/lake" build --no-ansi "$EXPORT_MODULE"
  tail -1 "$LOGS/b-build-export-module.log"
  {
    echo "modules compiled from source in b-build (lake 'Built' lines), by package:"
    grep -oE 'Built [A-Za-z0-9_]+' "$LOGS/b-build.log" | sort | uniq -c || true
    echo "sorry warnings (file:line), expected only in P1Lean/Statements.lean:"
    grep -E "declaration uses .sorry." "$LOGS/b-build.log" | grep -oE '[A-Za-z0-9_/]+\.lean:[0-9]+:[0-9]+' | sort -u || true
    echo "error lines: $(grep -cE '(^| )error' "$LOGS/b-build.log" || true)"
  } | tee "$OUT/build-report.txt"
  if grep -E "declaration uses .sorry." "$LOGS/b-build.log" | grep -v 'P1Lean/Statements.lean' | grep -q .; then
    echo "sorry outside Statements.lean"; exit 1; fi
  git -C "$REPO" status --porcelain | tee "$OUT/status-after-build.txt"
  [ ! -s "$OUT/status-after-build.txt" ] || { echo "build modified the tracked tree"; exit 1; }
}

sc_scan() {
  cd "$REPO"
  # word-level tokens that could weaken the kernel check or inject unproved facts
  local pat='native_decide|decide[[:space:]]*:=[[:space:]]*true|Decidable\.decide.*rfl|ofReduceBool|ofReduceNat|trustCompiler|^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]|\bsorry\b|\badmit\b|skipKernelTC|debug\.|implemented_by|@\[extern|\bunsafe\b|\bopaque\b|\bpartial\b|run_cmd|run_tac|#eval|addDecl|elab_rules|^[[:space:]]*elab[[:space:]]|^[[:space:]]*macro[[:space:]]|set_option[[:space:]]+(maxHeartbeats|maxRecDepth|backward|pp|trace|debug|Elab|compiler)'
  {
    echo "# grep -nE over tracked .lean files of the clone"
    echo "# pattern: $pat"
    git ls-files '*.lean' | xargs grep -nE "$pat" || true
    echo "# all set_option lines"
    git ls-files '*.lean' | xargs grep -n "set_option" || true
  } > "$OUT/source-scan.txt"
  cat "$OUT/source-scan.txt"
  # hard checks: no axiom declarations, no native_decide/ofReduce*, no kernel skips, no unsafe/extern/implemented_by
  if git ls-files '*.lean' | xargs grep -nE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]|native_decide|ofReduceBool|ofReduceNat|skipKernelTC|implemented_by|@\[extern|\bunsafe\b|addDecl'; then
    echo "forbidden token found"; exit 1; fi
  # every `sorry` token must be in Statements.lean or in a comment/docstring line
  git ls-files '*.lean' | xargs grep -nwE 'sorry|admit' | grep -v '^P1Lean/Statements.lean:' \
    | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/-|.*`sorry`|.*sorry-free|.*no `sorry`)' > "$OUT/sorry-outside-statements.txt" || true
  echo "non-comment sorry/admit outside Statements.lean: $(wc -l < "$OUT/sorry-outside-statements.txt")"
  cat "$OUT/sorry-outside-statements.txt"
  # independent formalizations: hashes, and diff against the originals if given
  {
    for x in A B; do
      f=P1Lean/Independent/$x.lean
      [ -e "$f" ] || continue
      sha256sum "$f"
      v=INDEP_${x}_ORIG; orig=${!v:-}
      if [ -n "$orig" ]; then
        echo "original: $(sha256sum "$orig" | cut -d' ' -f1)  (INDEP_${x}_ORIG)"
        echo "diff original copy:"; diff "$orig" "$f" || true
      fi
    done
  } | tee "$OUT/independent-copies.txt"
}

sd_audit() {
  cd "$REPO"; mkdir -p "$OUT/audit"
  {
    for d in $EXPORT_DECLS; do echo "import $EXPORT_MODULE"; break; done
    for d in $EXPORT_DECLS; do echo "#print axioms $d"; done
    for d in $EXPORT_DECLS; do echo "#check @$d"; done
  } > "$WORKDIR/AxiomCheck.lean"
  capped d-axioms "$TC/bin/lake" env "$LEAN_TC/bin/lean" "$WORKDIR/AxiomCheck.lean"
  cp "$LOGS/d-axioms.log" "$OUT/axioms.out"
  for d in $EXPORT_DECLS; do
    grep -qx "'$d' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/axioms.out" \
      || { echo "unexpected axioms for $d"; exit 1; }
  done
  grep "depends on axioms" "$OUT/axioms.out"
  # closure audit; the import line is rewritten to EXPORT_MODULE
  sed -e "s#^import P1Lean.Final\$#import $EXPORT_MODULE#" "$AUDIT_LEAN" > "$WORKDIR/AuditRun.lean"
  cp "$AUDIT_LEAN" "$OUT/Audit.lean"
  capped d-audit "$TC/bin/lake" env "$LEAN_TC/bin/lean" "$WORKDIR/AuditRun.lean"
  cp "$LOGS/d-audit.log" "$OUT/audit.out"
  if grep -E "(^|: )error" "$OUT/audit.out"; then echo "audit errors"; exit 1; fi
  local nroots; nroots=$(wc -w <<<"$EXPORT_DECLS")
  [ "$(grep -c '^axioms exactly \[Classical.choice, Quot.sound, propext\]: true' "$OUT/audit.out")" = "$nroots" ] || { echo "axiom set check failed"; exit 1; }
  [ "$(grep -c '^sorryAx in closure: false' "$OUT/audit.out")" = "$nroots" ] || { echo "sorryAx check failed"; exit 1; }
  [ "$(grep -c '^forbidden constants present: \[\]' "$OUT/audit.out")" = "$nroots" ] || { echo "forbidden constants"; exit 1; }
  [ "$(grep -c '^  modules outside core/Mathlib(+deps)/P1Lean: \[\]' "$OUT/audit.out")" = "$nroots" ] || { echo "foreign modules"; exit 1; }
  [ "$(grep -c 'expect true): true' "$OUT/audit.out")" = 3 ] || { echo "negative control failed"; exit 1; }
  grep -E "^closure of|axioms in closure|sorryAx in closure|ofReduceBool|trustCompiler|forbidden|outside core|partial defs|unsafe constants|opaque constants|^union|type of|negative control|whole library" "$OUT/audit.out"
}

se_export_nanoda() {
  cd "$REPO"; mkdir -p "$OUT/export" "$OUT/nanoda"
  capped e-export /bin/bash -c "'$TC/bin/lake' env '$LEAN_TC/bin/leanexport' $EXPORT_MODULE -- $EXPORT_DECLS > '$OUT/export/p1.ndjson'"
  ls -l "$OUT/export/p1.ndjson"
  head -c 300 "$OUT/export/p1.ndjson"; echo
  : > "$OUT/nanoda/pp.txt"   # nanoda requires pp_output_path to exist
  local ppd; ppd=$(for d in $EXPORT_DECLS; do printf '"%s",' "$d"; done); ppd=${ppd%,}
  cat > "$OUT/nanoda/nanoda.json" <<EOF
{
 "export_file_path": "$OUT/export/p1.ndjson",
 "use_stdin": false,
 "num_threads": $NANODA_THREADS,
 "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error": false,
 "nat_extension": true,
 "string_extension": true,
 "pp_declars": [$ppd],
 "pp_output_path": "$OUT/nanoda/pp.txt",
 "pp_to_stdout": false,
 "pp_options": {"all": false,"explicit": false,"universes": false,"notation": true,"proofs": false,"indent": 2,"width": 100,"declar_sep": "\n\n"},
 "print_success_message": true
}
EOF
  capped e-nanoda "$LEAN_TC/bin/nanoda_bin" "$OUT/nanoda/nanoda.json"
  cat "$LOGS/e-nanoda.log"
  grep -E "^Checked [0-9]+ declarations with no errors" "$LOGS/e-nanoda.log"
  # every pp'd main declaration must be a theorem in the nanoda output
  for d in $EXPORT_DECLS; do grep -q "^theorem $d" "$OUT/nanoda/pp.txt" || { echo "$d missing from nanoda pp"; exit 1; }; done
}

sh_hashes() {
  {
    echo "# sha256 of artefacts"
    sha256sum "$OUT/export/p1.ndjson"
    echo "export bytes: $(stat -c %s "$OUT/export/p1.ndjson")"
    echo "export lines: $(wc -l < "$OUT/export/p1.ndjson")"
    sha256sum "$LEAN_TC/bin/nanoda_bin" "$LEAN_TC/bin/lean" "$LEAN_TC/bin/lake" \
      "$LEAN_TC/bin/leanexport" "$LEAN_TC/lib/lean/libleanshared.so" "$ELAN_HOME/bin/elan"
    cat "$OUT/elan-tarball.sha256"
    echo "nanoda version string: $(grep -aoE 'nanoda_bin [0-9]+\.[0-9]+\.[0-9]+' "$LEAN_TC/bin/nanoda_bin" | head -1)"
    echo "leanexport meta: $("$LEAN_TC/bin/leanexport" --help 2>&1 | head -1)"
    echo "# audit inputs"
    sha256sum "$OUT/Audit.lean" "$WORKDIR/AxiomCheck.lean" "$OUT/nanoda/nanoda.json"
    echo "# lean --version"; cat "$OUT/lean-version.txt"
    echo "# P1Lean source tree"
    echo "commit $(git -C "$REPO" rev-parse HEAD)  tree $(git -C "$REPO" rev-parse 'HEAD^{tree}')  sha256(git ls-tree -r HEAD) $(git -C "$REPO" ls-tree -r HEAD | sha256sum | cut -d' ' -f1)"
    echo "sha256 of 'sha256sum <tracked files>' listing: $(cd "$REPO" && git ls-files -z | sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)"
    (cd "$REPO" && git ls-files -z | sort -z | xargs -0 sha256sum)
    echo "# P1Lean build outputs (.olean; informational, not expected to be bit-reproducible)"
    (cd "$REPO" && find .lake/build/lib -name '*.olean' -print0 | sort -z | xargs -0 sha256sum)
    echo "# git packages: name  manifest-rev  HEAD  tree  sha256(git ls-tree -r HEAD)"
    python3 -I - "$REPO/lake-manifest.json" "$REPO/.lake/packages" <<'EOF'
import json, subprocess, sys, hashlib
for p in json.load(open(sys.argv[1]))["packages"]:
    if p["type"] != "git": continue
    d = f"{sys.argv[2]}/{p['name']}"
    g = lambda *a: subprocess.check_output(["git", "-C", d, *a])
    head = g("rev-parse", "HEAD").decode().strip()
    tree = g("rev-parse", "HEAD^{tree}").decode().strip()
    lst = hashlib.sha256(g("ls-tree", "-r", "HEAD")).hexdigest()
    dirty = g("status", "--porcelain", "--untracked-files=no").decode().strip()
    assert head == p["rev"], (p["name"], head, p["rev"])
    print(p["name"], p["rev"], head, tree, lst, "clean" if not dirty else "DIRTY")
EOF
  } | tee "$OUT/hashes.txt"
}

ss_summary() {
  {
    echo "== commit"; cat "$OUT/p1-commit.txt"
    echo "== build"; tail -1 "$LOGS/b-build.log"; cat "$OUT/build-report.txt"
    echo "== axioms (standalone)"; grep "depends on axioms" "$OUT/axioms.out"
    echo "== audit key lines"
    grep -E "^statement of|^closure of|^  [A-Za-z].*: [0-9]+ constants|axioms in closure|sorryAx in closure|ofReduceBool|trustCompiler|forbidden|outside core|partial defs|unsafe constants|opaque constants|@\[extern\]|@\[implemented_by\]|Statements constants|^union|P1Lean constants|type of|negative control|whole library|of which" "$OUT/audit.out"
    echo "== nanoda"; grep -E "^Checked" "$LOGS/e-nanoda.log"
    echo "== export sha256"; sha256sum "$OUT/export/p1.ndjson"
    echo "== timings (wall clock, max RSS kB, cgroup peak bytes)"
    for t in "$LOGS"/*.time; do
      n=$(basename "$t" .time)
      printf '%-24s %12s %10s %14s\n' "$n" \
        "$(sed -n 's/.*Elapsed (wall clock) time (h:mm:ss or m:ss): //p' "$t")" \
        "$(sed -n 's/.*Maximum resident set size (kbytes): //p' "$t")" \
        "$(cat "$LOGS/$n.peak" 2>/dev/null || echo -)"
    done
    echo "== steps"; grep -E "done|ALL" "$LOGS/steps.log"
  } | tee "$OUT/summary.txt"
}

log "WORKDIR=$WORKDIR REPO_URL=$REPO_URL REPO_REF=$REPO_REF EXPORT_MODULE=$EXPORT_MODULE CAP_MEM=$CAP_MEM CAPPER=$CAPPER SLOTS=$SLOTS"
log "EXPORT_DECLS=$EXPORT_DECLS"
step 0 s0_clone
step a sa_toolchain
step b sb_build
step c sc_scan
step d sd_audit
step e se_export_nanoda
step h sh_hashes
step s ss_summary
log "ALL STEPS DONE"
