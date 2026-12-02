#!/usr/bin/env bash
# Compile the block files of one directory: scripts/run_blocks.sh blocks1e11 (resumable: rerun).
cd "$(dirname "$0")/.."
export PATH=$HOME/.local/bin:$PATH; eval $(opam env --switch=rocq)
d=$1; T0=$(date +%s)
echo "start $(date -Is)"
make -f Makefile.coq -k -j 7 TIMED=1 $(ls $d/*.v | sed 's/\.v$/.vo/')
echo "make exit $? at $(date -Is), $(( $(date +%s)-T0 )) s wall"
