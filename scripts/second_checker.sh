#!/usr/bin/env bash
# second_checker.sh - check a result again with a proof checker that is not Lean's own.
#
#   scripts/second_checker.sh <folder> [<folder> ...]     or   scripts/second_checker.sh --all
#
# tools/check_lean.sh, the judge of this repository, uses Lean's kernel. This script hands
# the same proof to nanoda (github.com/ammkrn/nanoda_lib), a separate checker written in
# Rust by other people, which shares no code with Lean's kernel. It re-checks `result`
# together with every definition and theorem it uses, those of Mathlib included, and allows
# only the axioms propext, Classical.choice and Quot.sound. A mistake in Lean's kernel, or
# in the compiled Mathlib, would have to be repeated in nanoda to go unnoticed.
#
# Both tools come with the pinned Lean toolchain. Run ./setup.sh first. It is slower than
# the judge for proofs that are large computations, and it does not replace it: the judge
# also looks at how the files are written.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
[[ $# -gt 0 ]] || { sed -n '2,5p' "$0" | sed 's/^# \{0,1\}//'; exit 2; }
if [[ "$1" == --all ]]; then
  set -- $(for f in conjectures/*/Statement.lean; do basename "$(dirname "$f")"; done)
fi
bin="$(dirname "$(elan which lean)")"
[[ -x "$bin/nanoda_bin" && -x "$bin/leanexport" ]] || { echo "SETUP ERROR: this Lean toolchain has no nanoda_bin or leanexport"; exit 2; }
version="$("$bin/nanoda_bin" --help 2>/dev/null | head -1)"
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
failed=0
for s in "$@"; do
  [[ "$s" =~ ^[A-Za-z][A-Za-z0-9_]*$ && -f "conjectures/$s/Proof.lean" ]] || { echo "FAILED  $s: no such result"; failed=1; continue; }
  if ! lake build "conjectures.$s.Proof" > "$work/log" 2>&1; then
    echo "FAILED  $s: does not build"; tail -5 "$work/log"; failed=1; continue
  fi
  if ! lake env "$bin/leanexport" "conjectures.$s.Proof" -- result > "$work/export" 2> "$work/log"; then
    echo "FAILED  $s: could not be exported"; tail -5 "$work/log"; failed=1; continue
  fi
  cat > "$work/config" <<J
{"export_file_path": "$work/export", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "num_threads": $(nproc 2>/dev/null || echo 2),
 "pp_declars": ["Claim", "result"], "pp_to_stdout": true, "print_success_message": true}
J
  "$bin/nanoda_bin" "$work/config" > "$work/out" 2>&1; rc=$?
  n="$(sed -n 's/^Checked \([0-9]*\) declarations with no errors$/\1/p' "$work/out")"
  if [[ $rc -eq 0 && -n "$n" ]] && grep -q '^theorem result : Claim := ' "$work/out"; then
    echo "OK      $s: result : Claim, $n declarations re-checked by $version  " \
         "statement sha256: $(sha256sum "conjectures/$s/Statement.lean" | cut -c1-16)   proof sha256: $(sha256sum "conjectures/$s/Proof.lean" | cut -c1-16)"
  else
    echo "FAILED  $s:"; tail -5 "$work/out" | cut -c1-400; failed=1
  fi
done
exit "$failed"
