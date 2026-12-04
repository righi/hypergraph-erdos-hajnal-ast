#!/bin/bash
# Clean-room reproduction and independent check of the Lean formalization (Lake project lean/,
# library P1Lean) of https://github.com/righi/hypergraph-erdos-hajnal-ast:
# fresh elan + pinned toolchain, fresh clone at the release tag, fresh Mathlib cache, build,
# source scan, axiom/closure/library audit, leanexport of the main declarations, nanoda re-check
# (unpermitted axioms are a hard error), negative controls, sha256 records.
#
# Usage (see REPRODUCE.md):
#   WORKDIR=/var/tmp/aste-verify bash reproduce-clean.sh 2>&1 | tee aste-verify.log
#
# Steps (each leaves a stamp in $WORKDIR/stamps; re-running resumes after the last completed
# step; delete a stamp, and those after it, to redo a step):
#   0  clone REPO_URL, check out REPO_REF (default: the annotated release tag preprint-v2),
#      record the tag object and commit, verify that the git tree of LEAN_SUBDIR/ is
#      EXPECTED_LEAN_TREE and (if set) that the commit is EXPECTED_COMMIT, check pins
#   a  fresh ELAN_HOME, install the pinned toolchain (throttled view: lean = flock semaphore)
#   b  `lake exe cache get`, `lake build`, `lake build $EXPORT_MODULE`; fails on ANY
#      `declaration uses 'sorry'` warning and on any change to the tracked tree
#   c  source scan of every .lean file under the Lake project: comment- and string-aware; fails
#      on ANY sorry/admit/axiom/native_decide/... token in code (no file is exempt)
#   d  `#print axioms` + `#check` of EXPORT_DECLS; Audit.lean (closure audit, specification
#      check, whole-library scan)
#   e  leanexport of EXPORT_DECLS; nanoda_bin on the export (unpermitted_axiom_hard_error: true)
#   n  negative controls on a generated scratch module outside the library (an axiom, a theorem
#      using it, a theorem proved by `sorry`): the build, source-scan, audit and nanoda checks
#      must each REJECT it; a control that passes is a failure
#   h  sha256 of export, binaries, source tree, audit inputs; pinned package revisions
#   s  summary, timings table, the evidence directory $WORKDIR/evidence, and a sanitized copy
#      $WORKDIR/evidence-sanitized (WORKDIR and script paths replaced by placeholders) to archive
#
# Parameters (environment variables):
#   WORKDIR         work directory (default /var/tmp/aste-verify); must be absent, empty, or a
#                   previous run of this script (resume)
#   REPO_URL        git URL (default https://github.com/righi/hypergraph-erdos-hajnal-ast.git)
#   REPO_REF        tag/commit to check out (default: the annotated release tag preprint-v2)
#   EXPECTED_LEAN_TREE  git tree hash of LEAN_SUBDIR/ at REPO_REF (`git rev-parse <ref>:lean`).
#                   It pins the verified content independently of any commit hash, so it can be
#                   recorded in the repository itself. Default: the frozen lean/ tree of
#                   preprint-v2, ef791a7b6dd89c6f85141b017da4a8205bfd2315. The run stops if the
#                   tree differs. Set it to the empty string to record the tree without checking.
#   EXPECTED_COMMIT optional full commit hash that REPO_REF must resolve to; empty (default)
#                   means "recorded but not checked". No commit hash of the release is stored in
#                   the repository (it would change the commit); it is published by the tag and
#                   recorded in the archive MANIFEST and the post-release verification record.
#   LEAN_SUBDIR     Lake project directory inside the clone (default lean)
#   EXPORT_MODULE   module that imports all EXPORT_DECLS (default P1Lean, the library root)
#   EXPORT_DECLS    space-separated top-level declarations to audit, export and check
#                   (default: 29 roots: the 4 theorems of P1Lean/AST.lean + the 11 P1.*_final
#                   theorems of P1Lean/Final.lean, as in version 1.1, and the 14 roots of
#                   Theorem D, part (D-v2), and Corollary D' (6 P1.theoremDv2*_final theorems of
#                   P1Lean/FinalV2.lean, 4 P1.BridgeV2.* and 3 top-level theorems of
#                   P1Lean/BridgeV2.lean, and P1.admissible_mono of P1Lean/TheoremDv2.lean))
#   INDEP_A_ORIG, INDEP_B_ORIG  optional: original files of the two independent formalizations;
#                   if set, step c diffs them against P1Lean/Independent/{A,B}.lean
#   AUDIT_LEAN      the closure-audit script (default: Audit.lean next to this script)
#   CAP_MEM         memory cap for heavy steps (default 32G)
#   CAPPER          systemd (default: systemd-run --user --scope, MemoryMax=CAP_MEM, 16 cores),
#                   none (uncapped; memory.peak then not measured), or a path to a wrapper
#                   called as  CAPPER <mem> <cmd...>
#   SLOTS           max concurrent `lean` compilations (default 12)
#   NANODA_THREADS  (default 16)
#
# Historical note: the runs archived privately (development tags p1-formal-freeze-2026-12-02 and
# p1-ast-toplevel-2026-12-02, and publication tag preprint-2026-12-02) used earlier versions of
# this script; see VERIFICATION.md.
#
# Network: GitHub (elan release, Lean toolchain, Lake package clones) and cache.mathlib.org.
#
# Every heavy command runs under `env -i` with HOME, XDG_CACHE_HOME and MATHLIB_CACHE_DIR inside
# WORKDIR, so no user-level elan, Lake artifact cache, Mathlib cache or LAKE_* variable is used.
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
SCRIPT_PATH=$SCRIPT_DIR/$(basename "${BASH_SOURCE[0]}")
WORKDIR=${WORKDIR:-/var/tmp/aste-verify}
REPO_URL=${REPO_URL:-https://github.com/righi/hypergraph-erdos-hajnal-ast.git}
REPO_REF=${REPO_REF:-preprint-v2}
LEAN_TREE_V2=ef791a7b6dd89c6f85141b017da4a8205bfd2315   # git tree of lean/ in preprint-v2 (frozen)
EXPECTED_LEAN_TREE=${EXPECTED_LEAN_TREE-$LEAN_TREE_V2}
EXPECTED_COMMIT=${EXPECTED_COMMIT-}
LEAN_SUBDIR=${LEAN_SUBDIR:-lean}
EXPORT_MODULE=${EXPORT_MODULE:-P1Lean}
EXPORT_DECLS=${EXPORT_DECLS:-"amir_shapira_tyomkyn_question amir_shapira_tyomkyn_quantitative ASTA_question ASTB_question P1.theorem1_final P1.corollary2_final P1.corollary3_final P1.lemma61_final P1.lemma61_count_final P1.theoremD_final P1.theoremD_ramsey_final P1.theoremD_ramseyR_final P1.theoremC_final P1.theoremC_littleO_final P1.hb_le_final P1.theoremDv2_final P1.theoremDv2_ramsey_final P1.theoremDv2_ramseyR_final P1.theoremDv2_power_final P1.theoremDv2_power_nat_final P1.theoremDv2_power_ramseyR_final P1.BridgeV2.indep_iff_spec P1.BridgeV2.indepR_iff_specR P1.BridgeV2.indep_theoremDv2 P1.BridgeV2.indep_theoremDv2R amir_shapira_tyomkyn_explicit_v2 amir_shapira_tyomkyn_quantitative_v2 saveC_lt_v2_range P1.admissible_mono"}
AUDIT_LEAN=${AUDIT_LEAN:-$SCRIPT_DIR/Audit.lean}
CAP_MEM=${CAP_MEM:-32G}
CAPPER=${CAPPER:-systemd}
SLOTS=${SLOTS:-12}
NANODA_THREADS=${NANODA_THREADS:-16}

ELAN_VERSION=v4.4.0
ELAN_URL=https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz
EXPECTED_TOOLCHAIN=leanprover/lean4:v4.37.0-rc1
EXPECTED_MATHLIB=31ce06eaadf4a200c0e1407c5f10953cf606b8f8
PERMITTED_AXIOMS='[propext, Classical.choice, Quot.sound]'

if [ -d "$WORKDIR" ] && [ -n "$(ls -A "$WORKDIR")" ] && [ ! -d "$WORKDIR/stamps" ]; then
  echo "WORKDIR $WORKDIR exists, is not empty and is not a previous run of this script"; exit 1
fi

CLONE=$WORKDIR/src
REPO=$CLONE/$LEAN_SUBDIR
H=$WORKDIR/home
export ELAN_HOME=$WORKDIR/elan
LOGS=$WORKDIR/logs
OUT=$WORKDIR/out
CTRL=$WORKDIR/controls
STAMPS=$WORKDIR/stamps
mkdir -p "$WORKDIR" "$H/.cache" "$LOGS" "$OUT" "$STAMPS"

tcname() { sed -e 's#/#--#' -e 's#:#---#' <<<"$1"; }
LEAN_TC=$ELAN_HOME/toolchains/$(tcname "$EXPECTED_TOOLCHAIN")
TC=$WORKDIR/tc

log() { echo "[$(date -u +%FT%TZ)] $*" | tee -a "$LOGS/steps.log"; }
fail() { echo "FAIL: $*" | tee -a "$LOGS/steps.log"; exit 1; }

light() {  # light NAME CMD...: uncapped, timed
  local n=$1; shift
  /usr/bin/time -v -o "$LOGS/$n.time" "$@" >"$LOGS/$n.log" 2>&1
}

# capped NAME CMD...: memory-capped scope, clean environment; output -> $LOGS/NAME.log,
# rusage -> NAME.time, cgroup memory.peak (bytes) -> NAME.peak. Returns the command's status.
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

# Comment- and string-aware scanner for Lean sources (used by steps c and n).
write_scanner() {
  cat > "$WORKDIR/leanscan.py" <<'EOF'
# usage: python3 -I leanscan.py FILE...  -> FILE:LINE:TOKEN:source-line for every hit in code
# (block comments /- ... -/ incl. docstrings, nested; line comments --; string and char
# literals are blanked out first; identifiers such as `sorryAx` or `axioms` do not match)
import re, sys
TOKENS = ["sorry", "admit", "axiom", "native_decide", "ofReduceBool", "ofReduceNat",
          "trustCompiler", "skipKernelTC", "implemented_by", "extern", "unsafe", "addDecl"]
TOK = re.compile(r"(?<![\w'])(" + "|".join(TOKENS) + r")(?![\w'!?])")
def strip(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i): depth += 1; out.append("  "); i += 2
            elif src.startswith("-/", i): depth -= 1; out.append("  "); i += 2
            else: out.append("\n" if c == "\n" else " "); i += 1
        elif src.startswith("/-", i): depth = 1; out.append("  "); i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(re.sub(r"[^\n]", " ", src[i:j + 1])); i = j + 1
        elif c == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_'!?.")):
            m = re.match(r"'(\\.[^']*|[^\\'])'", src[i:])
            if m: out.append(" " * len(m.group(0))); i += len(m.group(0))
            else: out.append(c); i += 1
        else: out.append(c); i += 1
    return "".join(out)
hits = 0
for f in sys.argv[1:]:
    src = open(f, encoding="utf-8").read()
    code, raw = strip(src).split("\n"), src.split("\n")
    for k, line in enumerate(code, 1):
        for m in TOK.finditer(line):
            hits += 1; print(f"{f}:{k}:{m.group(1)}:{raw[k-1].strip()}")
print(f"# {hits} hit(s) in code, {len(sys.argv) - 1} file(s) scanned", file=sys.stderr)
EOF
}

# nanoda_cfg CONFIG EXPORT PP_OUT DECLS...: nanoda configuration; unpermitted axioms are a hard error
nanoda_cfg() {
  local cfg=$1 exp=$2 pp=$3; shift 3
  local ppd; ppd=$(for d in "$@"; do printf '"%s",' "$d"; done); ppd=${ppd%,}
  : > "$pp"   # nanoda requires pp_output_path to exist
  cat > "$cfg" <<EOF
{
 "export_file_path": "$exp",
 "use_stdin": false,
 "num_threads": $NANODA_THREADS,
 "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error": true,
 "nat_extension": true,
 "string_extension": true,
 "pp_declars": [$ppd],
 "pp_output_path": "$pp",
 "pp_to_stdout": false,
 "pp_options": {"all": false,"explicit": false,"universes": false,"notation": true,"proofs": false,"indent": 2,"width": 100,"declar_sep": "\n\n"},
 "print_success_message": true
}
EOF
}

# ---------------------------------------------------------------------------------------------
s0_clone() {
  rm -rf "$CLONE"
  light 0-clone git clone -q "$REPO_URL" "$CLONE"
  git -C "$CLONE" checkout -q --detach "$REPO_REF"
  local head; head=$(git -C "$CLONE" rev-parse HEAD)
  echo "$head" | tee "$OUT/commit.txt"
  local lt; lt=$(git -C "$CLONE" rev-parse "HEAD:$LEAN_SUBDIR")
  {
    echo "ref $REPO_REF"
    if git -C "$CLONE" rev-parse -q --verify "refs/tags/$REPO_REF" >/dev/null; then
      local tobj ttype; tobj=$(git -C "$CLONE" rev-parse "refs/tags/$REPO_REF")
      ttype=$(git -C "$CLONE" cat-file -t "$tobj")
      echo "tag $REPO_REF  object $tobj  type $ttype"
      if [ "$ttype" = tag ]; then
        git -C "$CLONE" cat-file tag "$tobj" | sed '/^$/q' | grep -E '^(object|type|tag|tagger) ' || true
      fi
    else
      echo "ref is not a tag"
    fi
    echo "commit $head"
    echo "lean tree $lt  (EXPECTED_LEAN_TREE ${EXPECTED_LEAN_TREE:-<not set>})"
    echo "root tree $(git -C "$CLONE" rev-parse 'HEAD^{tree}')"
    echo "git describe $(git -C "$CLONE" describe --tags --always HEAD)"
  } | tee "$OUT/ref.txt"
  if [ -n "$EXPECTED_LEAN_TREE" ]; then
    [ "$lt" = "$EXPECTED_LEAN_TREE" ] || fail "tree of $LEAN_SUBDIR/ $lt != EXPECTED_LEAN_TREE $EXPECTED_LEAN_TREE"
    echo "tree of $LEAN_SUBDIR/ = EXPECTED_LEAN_TREE: ok"
  else
    echo "EXPECTED_LEAN_TREE not set: the tree of $LEAN_SUBDIR/ is recorded but not checked"
  fi
  if [ -n "$EXPECTED_COMMIT" ]; then
    [ "$head" = "$EXPECTED_COMMIT" ] || fail "HEAD $head != EXPECTED_COMMIT $EXPECTED_COMMIT"
  else
    echo "EXPECTED_COMMIT not set: the commit is recorded but not checked"
  fi
  [ ! -e "$REPO/.lake" ] || fail "fresh clone unexpectedly has .lake"
  [ "$(tr -d '[:space:]' < "$REPO/lean-toolchain")" = "$EXPECTED_TOOLCHAIN" ] || fail "toolchain pin differs"
  grep -q "rev = \"$EXPECTED_MATHLIB\"" "$REPO/lakefile.toml" || fail "Mathlib pin differs"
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
  local nsorry
  nsorry=$(cat "$LOGS/b-build.log" "$LOGS/b-build-export-module.log" | { grep -cE "declaration uses .sorry." || true; })
  {
    echo "modules compiled from source in b-build (lake 'Built' lines), by package:"
    grep -oE 'Built [A-Za-z0-9_]+' "$LOGS/b-build.log" | sort | uniq -c || true
    echo "'declaration uses sorry' warnings (required: 0): $nsorry"
    grep -E "declaration uses .sorry." "$LOGS/b-build.log" || true
    echo "error lines: $(grep -cE '(^| )error' "$LOGS/b-build.log" || true)"
  } | tee "$OUT/build-report.txt"
  [ "$nsorry" = 0 ] || fail "the build reports 'declaration uses sorry'"
  git -C "$REPO" status --porcelain | tee "$OUT/status-after-build.txt"
  [ ! -s "$OUT/status-after-build.txt" ] || fail "build modified the tracked tree"
}

sc_scan() {
  cd "$REPO"; write_scanner
  # every .lean file of the Lake project (tracked or not), excluding only the .lake package/build dir
  find . -path ./.lake -prune -o -name '*.lean' -print | sed 's#^\./##' | LC_ALL=C sort > "$OUT/lean-files.txt"
  # hard check: comment- and string-aware token scan, no exemptions
  xargs -a "$OUT/lean-files.txt" -d '\n' python3 -I "$WORKDIR/leanscan.py" > "$OUT/forbidden-tokens.txt" 2> "$OUT/forbidden-tokens.count"
  {
    echo "# files scanned: $(wc -l < "$OUT/lean-files.txt") (.lean files under $LEAN_SUBDIR/, excluding .lake/)"
    echo "# hard check (comment/string-aware; any hit fails): sorry admit axiom native_decide"
    echo "#   ofReduceBool ofReduceNat trustCompiler skipKernelTC implemented_by extern unsafe addDecl"
    cat "$OUT/forbidden-tokens.count"; cat "$OUT/forbidden-tokens.txt"
    # informational raw grep (comments included)
    local pat='native_decide|decide[[:space:]]*:=[[:space:]]*true|ofReduceBool|ofReduceNat|trustCompiler|\baxiom\b|\bsorry\b|\badmit\b|skipKernelTC|debug\.|implemented_by|@\[extern|\bunsafe\b|\bopaque\b|\bpartial\b|run_cmd|run_tac|#eval|addDecl|elab_rules|^[[:space:]]*elab[[:space:]]|^[[:space:]]*macro[[:space:]]'
    echo "# informational: raw grep -nE (comments and docstrings included)"
    echo "# pattern: $pat"
    xargs -a "$OUT/lean-files.txt" -d '\n' grep -nE "$pat" || true
    echo "# all set_option lines"
    xargs -a "$OUT/lean-files.txt" -d '\n' grep -n "set_option" || true
  } > "$OUT/source-scan.txt"
  cat "$OUT/source-scan.txt"
  [ ! -s "$OUT/forbidden-tokens.txt" ] || fail "forbidden token in Lean code (see source-scan.txt)"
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
    echo "import $EXPORT_MODULE"
    for d in $EXPORT_DECLS; do echo "#print axioms $d"; done
    for d in $EXPORT_DECLS; do echo "#check @$d"; done
  } > "$OUT/AxiomCheck.lean"
  capped d-axioms "$TC/bin/lake" env "$LEAN_TC/bin/lean" "$OUT/AxiomCheck.lean"
  cp "$LOGS/d-axioms.log" "$OUT/axioms.out"
  for d in $EXPORT_DECLS; do
    grep -qxF "'$d' depends on axioms: $PERMITTED_AXIOMS" "$OUT/axioms.out" \
      || fail "unexpected axioms for $d"
  done
  grep "depends on axioms" "$OUT/axioms.out"
  # closure audit (Audit.lean imports the library root P1Lean, i.e. every module)
  cp "$AUDIT_LEAN" "$OUT/Audit.lean"
  capped d-audit "$TC/bin/lake" env "$LEAN_TC/bin/lean" "$OUT/Audit.lean"
  cp "$LOGS/d-audit.log" "$OUT/audit.out"
  local A=$OUT/audit.out
  if grep -E "(^|: )error" "$A"; then fail "audit errors"; fi
  cnt() { grep -cxF "$1" "$A" || true; }
  need() { [ "$(cnt "$1")" = "$2" ] || fail "audit: expected $2 line(s) '$1', found $(cnt "$1")"; }
  local nroots nfinal; nroots=$(wc -w <<<"$EXPORT_DECLS")
  nfinal=$(tr ' ' '\n' <<<"$EXPORT_DECLS" | grep -c '_final$' || true)
  # per root
  need 'axioms exactly [Classical.choice, Quot.sound, propext]: true' "$nroots"
  need 'unpermitted axioms in closure: []' "$nroots"
  need 'sorryAx in closure: false' "$nroots"
  need 'forbidden constants present: []' "$nroots"
  need 'Lean.ofReduceBool/ofReduceNat (native_decide) in closure: false' "$nroots"
  need 'Lean.trustCompiler in closure: false' "$nroots"
  need 'P1Lean.Supplementary constants in closure: []' "$nroots"
  need 'partial defs in closure (0): []' "$nroots"
  need 'unsafe constants in closure (0): []' "$nroots"
  need '  modules outside core/Mathlib(+deps)/P1Lean: []' "$nroots"
  # specification check: each P1.X_final is a theorem whose declared type is the constant P1.Spec.X
  for d in $EXPORT_DECLS; do
    case $d in P1.*_final) x=${d#P1.}; x=${x%_final}
      need "declared type of $d is the constant P1.Spec.$x: true" 1
      need "P1.Spec.$x is a def : Prop: true" 1;;
    esac
  done
  [ "$(grep -c '^declared type of .*: true$' "$A")" = "$nfinal" ] || fail "specification check count"
  # whole library: every declaration of every P1Lean module
  need 'whole library: axiom declarations: []' 1
  need 'whole library: declarations whose type or value uses sorryAx: []' 1
  need 'whole library: axioms in closure within [Classical.choice, Quot.sound, propext]: true' 1
  need 'whole library: sorryAx in closure: false' 1
  # the scanned library modules must be exactly the modules of the source tree
  sed -e 's#\.lean$##' -e 's#/#.#g' "$OUT/lean-files.txt" | grep -E '^P1Lean(\.|$)' | LC_ALL=C sort > "$OUT/source-modules.txt"
  LC_ALL=C sort "$OUT/audit/library-modules.txt" > "$OUT/library-modules.sorted"
  diff "$OUT/source-modules.txt" "$OUT/library-modules.sorted" || fail "audited library modules differ from the source tree"
  echo "library modules audited: $(wc -l < "$OUT/source-modules.txt") (= all P1Lean*.lean source files)"
  grep -E "^closure of|axioms in closure|sorryAx in closure|forbidden|outside core|partial defs|unsafe constants|opaque constants|^union|declared type|is a def : Prop|whole library" "$A"
}

se_export_nanoda() {
  cd "$REPO"; mkdir -p "$OUT/export" "$OUT/nanoda"
  capped e-export /bin/bash -c "'$TC/bin/lake' env '$LEAN_TC/bin/leanexport' $EXPORT_MODULE -- $EXPORT_DECLS > '$OUT/export/p1.ndjson'"
  ls -l "$OUT/export/p1.ndjson"
  head -c 300 "$OUT/export/p1.ndjson"; echo
  # shellcheck disable=SC2086
  nanoda_cfg "$OUT/nanoda/nanoda.json" "$OUT/export/p1.ndjson" "$OUT/nanoda/pp.txt" $EXPORT_DECLS
  capped e-nanoda "$LEAN_TC/bin/nanoda_bin" "$OUT/nanoda/nanoda.json" || fail "nanoda exited with status $?"
  cat "$LOGS/e-nanoda.log"
  grep -qE "^Checked [0-9]+ declarations with no errors" "$LOGS/e-nanoda.log" || fail "no nanoda success line"
  # every pp'd main declaration must be a theorem in the nanoda output
  for d in $EXPORT_DECLS; do grep -q "^theorem $d" "$OUT/nanoda/pp.txt" || fail "$d missing from nanoda pp"; done
}

sn_controls() {
  cd "$REPO"; write_scanner
  rm -rf "$CTRL"; mkdir -p "$CTRL"
  cat > "$CTRL/NegControl.lean" <<'EOF'
/- Negative-control scratch module generated by reproduce-clean.sh; NOT part of the library.
   A `sorry` or an axiom mentioned in a comment, like this one, must not be reported. -/
namespace NegControl
axiom bogus : False
theorem uses_bogus : 1 = 2 := absurd bogus id
theorem uses_sorry : False := sorry
end NegControl
EOF
  local R=$OUT/controls.txt; : > "$R"
  rec() { echo "$*" | tee -a "$R"; }
  # (1) build check: compiling the scratch module must give a `declaration uses sorry` warning
  capped n-compile /bin/bash -c "cd '$CTRL' && '$LEAN_TC/bin/lean' -o '$CTRL/NegControl.olean' NegControl.lean" \
    || fail "control module does not compile"
  rec "== control 1: build sorry-warning detection (expect 1 warning)"; cat "$LOGS/n-compile.log" | tee -a "$R"
  [ "$(grep -cE "declaration uses .sorry." "$LOGS/n-compile.log")" = 1 ] || fail "CONTROL PASSED: sorry warning not detected"
  # (2) source scan: exactly the axiom (line 4) and the sorry (line 6), not the comment
  rec "== control 2: source scan (expect 2 hits: axiom at line 4, sorry at line 6)"
  (cd "$CTRL" && python3 -I "$WORKDIR/leanscan.py" NegControl.lean) > "$CTRL/scan.txt" 2>&1 || true
  tee -a "$R" < "$CTRL/scan.txt"
  grep -qxF 'NegControl.lean:4:axiom:axiom bogus : False' "$CTRL/scan.txt" || fail "CONTROL PASSED: scan missed the axiom"
  grep -qxF 'NegControl.lean:6:sorry:theorem uses_sorry : False := sorry' "$CTRL/scan.txt" || fail "CONTROL PASSED: scan missed the sorry"
  [ "$(grep -c '^NegControl.lean:' "$CTRL/scan.txt")" = 2 ] || fail "control scan: unexpected hits"
  # (3) closure audit and library scan, same code as step d (Audit.lean importing the module)
  sed -e 's/^import P1Lean$/import P1Lean\nimport NegControl/' \
      -e 's/^#p1ClosureAudit$/#p1ControlAudit\n#print axioms NegControl.uses_bogus\n#print axioms NegControl.uses_sorry/' \
      "$AUDIT_LEAN" > "$CTRL/AuditControl.lean"
  grep -qx 'import NegControl' "$CTRL/AuditControl.lean" && grep -qx '#p1ControlAudit' "$CTRL/AuditControl.lean" \
    || fail "could not generate AuditControl.lean"
  capped n-audit "$TC/bin/lake" env /bin/bash -c "LEAN_PATH='$CTRL':\$LEAN_PATH '$LEAN_TC/bin/lean' '$CTRL/AuditControl.lean'" \
    || fail "control audit did not run"
  rec "== control 3: closure audit / library scan of the scratch module"
  grep -E "^control:|depends on axioms|^axioms exactly|^unpermitted axioms|^sorryAx in closure|^closure of" "$LOGS/n-audit.log" | tee -a "$R"
  local C=$LOGS/n-audit.log
  for l in \
    'control: unpermitted axioms in closure of NegControl.uses_bogus (expect [NegControl.bogus]): [NegControl.bogus]' \
    'control: axiom set of NegControl.uses_bogus accepted (expect false): false' \
    'control: sorryAx in closure of NegControl.uses_sorry (expect true): true' \
    'control: axiom set of NegControl.uses_sorry accepted (expect false): false' \
    'control: scratch module NegControl: axiom declarations: [NegControl.bogus]' \
    'control: scratch module NegControl: declarations whose type or value uses sorryAx: [NegControl.uses_sorry]' \
    'control: scratch module NegControl: axioms in closure within [Classical.choice, Quot.sound, propext]: false' \
    'control: scratch module NegControl: sorryAx in closure: true' \
    "'NegControl.uses_bogus' depends on axioms: [NegControl.bogus]" \
    "'NegControl.uses_sorry' depends on axioms: [sorryAx]"; do
    grep -qxF "$l" "$C" || fail "CONTROL PASSED (audit): missing line: $l"
  done
  # (4) nanoda with unpermitted_axiom_hard_error: each control export must be REJECTED
  for c in bogus sorry; do
    capped "n-export-$c" /bin/bash -c "'$TC/bin/lake' env /bin/bash -c \"LEAN_PATH='$CTRL':\\\$LEAN_PATH '$LEAN_TC/bin/leanexport' NegControl -- NegControl.uses_$c\" > '$CTRL/ctrl-$c.ndjson'" \
      || fail "control export $c failed"
    [ -s "$CTRL/ctrl-$c.ndjson" ] || fail "control export $c is empty"
    nanoda_cfg "$CTRL/nanoda-$c.json" "$CTRL/ctrl-$c.ndjson" "$CTRL/pp-$c.txt" "NegControl.uses_$c"
    local rc=0; capped "n-nanoda-$c" "$LEAN_TC/bin/nanoda_bin" "$CTRL/nanoda-$c.json" || rc=$?
    local ax; [ "$c" = bogus ] && ax=NegControl.bogus || ax=sorryAx
    rec "== control 4-$c: nanoda (hard_error) on the export of NegControl.uses_$c (expect rejection naming $ax)"
    rec "exit status: $rc"; tee -a "$R" < "$LOGS/n-nanoda-$c.log"
    [ "$rc" != 0 ] || fail "CONTROL PASSED: nanoda accepted NegControl.uses_$c"
    grep -qF "unpermitted axiom \"$ax\"" "$LOGS/n-nanoda-$c.log" || fail "control nanoda-$c: rejection does not name $ax"
    if grep -q "^Checked" "$LOGS/n-nanoda-$c.log"; then fail "CONTROL PASSED: nanoda printed a success line for $c"; fi
  done
  rec "== all negative controls rejected as required"
}

sh_hashes() {
  {
    echo "# run"
    echo "repo $REPO_URL  ref $REPO_REF  commit $(cat "$OUT/commit.txt")  EXPECTED_COMMIT ${EXPECTED_COMMIT:-<not set>}"
    cat "$OUT/ref.txt"
    echo "# export"
    sha256sum "$OUT/export/p1.ndjson"
    echo "export bytes: $(stat -c %s "$OUT/export/p1.ndjson")"
    echo "export lines: $(wc -l < "$OUT/export/p1.ndjson")"
    echo "# toolchain"
    echo "lean --version: $(cat "$OUT/lean-version.txt")"
    echo "nanoda version string: $(grep -aoE 'nanoda_bin [0-9]+\.[0-9]+\.[0-9]+' "$LEAN_TC/bin/nanoda_bin" | head -1)"
    echo "leanexport meta: $(head -1 "$OUT/export/p1.ndjson")"
    sha256sum "$LEAN_TC/bin/nanoda_bin" "$LEAN_TC/bin/lean" "$LEAN_TC/bin/lake" \
      "$LEAN_TC/bin/leanexport" "$LEAN_TC/lib/lean/libleanshared.so" "$ELAN_HOME/bin/elan"
    echo "elan tarball ($ELAN_VERSION): $(cat "$OUT/elan-tarball.sha256")"
    echo "# audit inputs (generated files contain WORKDIR paths)"
    sha256sum "$OUT/Audit.lean" "$OUT/AxiomCheck.lean" "$OUT/nanoda/nanoda.json" "$SCRIPT_PATH"
    echo "# negative-control inputs"
    sha256sum "$CTRL/NegControl.lean" "$CTRL/AuditControl.lean" "$CTRL"/ctrl-*.ndjson
    echo "# source tree ($LEAN_SUBDIR/ of the clone)"
    echo "commit $(git -C "$CLONE" rev-parse HEAD)  tree $(git -C "$CLONE" rev-parse 'HEAD^{tree}')  sha256(git ls-tree -r HEAD) $(git -C "$CLONE" ls-tree -r HEAD | sha256sum | cut -d' ' -f1)"
    echo "sha256 of 'sha256sum <tracked files of $LEAN_SUBDIR/>' listing: $(cd "$REPO" && git ls-files -z | sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)"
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
  # one timings table for all steps: /usr/bin/time -v and cgroup memory.peak
  {
    printf 'step\twall\tuser_s\tsys_s\tmax_rss_kB\tcgroup_peak_bytes\texit_status\n'
    for t in "$LOGS"/*.time; do
      n=$(basename "$t" .time)
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$n" \
        "$(sed -n 's/.*Elapsed (wall clock) time (h:mm:ss or m:ss): //p' "$t")" \
        "$(sed -n 's/.*User time (seconds): //p' "$t")" \
        "$(sed -n 's/.*System time (seconds): //p' "$t")" \
        "$(sed -n 's/.*Maximum resident set size (kbytes): //p' "$t")" \
        "$(cat "$LOGS/$n.peak" 2>/dev/null || echo -)" \
        "$(sed -n 's/.*Exit status: //p' "$t")"
    done
  } > "$OUT/timings.tsv"
  {
    echo "== commit"; cat "$OUT/commit.txt"
    echo "== ref"; cat "$OUT/ref.txt"
    echo "== build"; tail -1 "$LOGS/b-build.log"; cat "$OUT/build-report.txt"
    echo "== source scan"; cat "$OUT/forbidden-tokens.count"
    echo "== axioms (standalone)"; grep "depends on axioms" "$OUT/axioms.out"
    echo "== audit key lines"
    grep -E "^statement of|^closure of|^  [A-Za-z].*: [0-9]+ constants|axioms in closure|sorryAx in closure|ofReduceBool|trustCompiler|forbidden|outside core|partial defs|unsafe constants|opaque constants|@\[extern\]|@\[implemented_by\]|Statements constants|Supplementary constants|^union|P1Lean constants|declared type|is a def : Prop|whole library" "$OUT/audit.out"
    echo "== nanoda (unpermitted_axiom_hard_error: true)"; grep -E "^Checked" "$LOGS/e-nanoda.log"
    echo "== export sha256"; sha256sum "$OUT/export/p1.ndjson"
    echo "== negative controls"; grep -E "^== |^exit status|^Error|^control:" "$OUT/controls.txt"
    echo "== timings"; column -t -s $'\t' "$OUT/timings.tsv" 2>/dev/null || cat "$OUT/timings.tsv"
    echo "== steps"; grep -E "done|ALL" "$LOGS/steps.log"
  } | tee "$OUT/summary.txt"
  # evidence directory: the files to archive for this run (no 180 MB export)
  local E=$WORKDIR/evidence; rm -rf "$E"; mkdir -p "$E/controls" "$E/logs"
  cp "$OUT"/{summary.txt,timings.tsv,hashes.txt,commit.txt,ref.txt,build-report.txt,source-scan.txt,independent-copies.txt,axioms.out,audit.out,controls.txt,AxiomCheck.lean} "$E/"
  cp "$OUT/nanoda/nanoda.json" "$E/nanoda.json"; cp "$OUT/nanoda/pp.txt" "$E/nanoda-pp.txt"; cp "$LOGS/e-nanoda.log" "$E/nanoda.log"
  cp "$CTRL"/{NegControl.lean,AuditControl.lean,nanoda-bogus.json,nanoda-sorry.json} "$E/controls/"
  cp "$LOGS"/n-*.log "$E/controls/"
  cp "$LOGS/steps.log" "$LOGS/b-build.log" "$LOGS/d-audit.log" "$E/logs/"
  tar -C "$OUT" -czf "$E/closures.tar.gz" audit
  # sanitized copy for archiving: a file:// REPO_URL (local mirror) is replaced by a note, the
  # absolute WORKDIR and script directory by the placeholders $WORKDIR and $SCRIPT_DIR
  local P=$WORKDIR/evidence-sanitized; rm -rf "$P"; cp -a "$E" "$P"
  python3 -I -c '
import os, sys
root, wd, sd, url = sys.argv[1:5]
note = "file://$MIRROR (local mirror of the repository)" if url.startswith("file://") else url
for d, _, fs in os.walk(root):
    for n in fs:
        if n.endswith(".tar.gz"):
            continue
        f = os.path.join(d, n); b = open(f, "rb").read()
        for old, new in ((url, note), (wd, "$WORKDIR"), (sd, "$SCRIPT_DIR")):
            b = b.replace(old.encode(), new.encode())
        open(f, "wb").write(b)
' "$P" "$WORKDIR" "$SCRIPT_DIR" "$REPO_URL"
  echo "evidence: $E   sanitized copy: $P"
}

log "WORKDIR=$WORKDIR REPO_URL=$REPO_URL REPO_REF=$REPO_REF EXPECTED_LEAN_TREE=${EXPECTED_LEAN_TREE:-<not set>} EXPECTED_COMMIT=${EXPECTED_COMMIT:-<not set>} LEAN_SUBDIR=$LEAN_SUBDIR EXPORT_MODULE=$EXPORT_MODULE CAP_MEM=$CAP_MEM CAPPER=$CAPPER SLOTS=$SLOTS"
log "EXPORT_DECLS=$EXPORT_DECLS"
step 0 s0_clone
step a sa_toolchain
step b sb_build
step c sc_scan
step d sd_audit
step e se_export_nanoda
step n sn_controls
step h sh_hashes
step s ss_summary
log "ALL STEPS DONE"
