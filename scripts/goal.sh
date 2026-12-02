#!/usr/bin/env bash
# scripts/goal.sh FILE LINE : print the proof state after line LINE of FILE (theories/ only)
export PATH=$HOME/.local/bin:$PATH; eval $(opam env --switch=rocq)
cd "$(dirname "$0")/.."
t=$(mktemp -d); f=$t/$(basename $1)
head -n $2 $1 > $f; printf '\nShow.\n' >> $f
rocq c -Q theories Mertens $f 2>&1 | tail -n 60
rm -rf $t
