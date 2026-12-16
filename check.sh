#!/bin/sh
set -eu
cd "$(dirname "$0")"

lake=lake
if [ -x .lake/toolchain/bin/lake ]; then
  lake=.lake/toolchain/bin/lake
fi

if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' CreditCache.lean Audit.lean; then
  printf '%s\n' 'Unexpected proof escape or extra axiom in the Lean sources.' >&2
  exit 1
fi

"$lake" build CreditCache
audit=$("$lake" env lean Audit.lean)
printf '%s\n' "$audit"
if [ "$audit" != "$(cat AXIOMS.txt)" ]; then
  printf '%s\n' 'The Lean axiom audit differs from AXIOMS.txt.' >&2
  exit 1
fi
python3 replay.py --trials 1500 --length 24
