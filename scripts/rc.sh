#!/usr/bin/env bash
# compile one file of theories/, errors only (with the error's location)
export PATH=$HOME/.local/bin:$PATH; eval $(opam env --switch=rocq)
cd "$(dirname "$0")/.."
out=$(timeout ${T:-600} rocq c -w -notation-overridden -w -deprecated -Q theories Mertens "$@" 2>&1); rc=$?
echo "$out" | grep -v "renamed 'rw'" | grep -B6 -A25 "Error" | grep -v "^\[" | head -${N:-40}
[ $rc = 124 ] && echo "TIMEOUT"
exit 0
