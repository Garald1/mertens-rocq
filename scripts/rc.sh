#!/usr/bin/env bash
# compile one file of theories/, errors only
export PATH=$HOME/.local/bin:$PATH; eval $(opam env --switch=rocq)
cd "$(dirname "$0")/.."
timeout ${T:-600} rocq c -w -notation-overridden -w -deprecated -Q theories Mertens "$@" 2>&1 | grep -v "renamed 'rw'\|^File.*characters.*:$" | grep -B3 -A25 "Error" | head -${N:-40}
