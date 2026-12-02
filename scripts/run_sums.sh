#!/usr/bin/env bash
# Block sums with the C helper, 6 at a time, into blocks/sums.raw (unordered), then blocks/sums.tsv.
cd "$(dirname "$0")/.."
T0=$(date +%s)
awk '{print $1, $2, $3, $4}' blocks/list.txt | xargs -P 6 -L 1 sh -c 'r=$(cref/block_sums $1 $2 $3) && echo "$0 $r"' > blocks/sums.raw
sort blocks/sums.raw > blocks/sums.tsv
echo "sums done in $(( $(date +%s)-T0 )) s wall"
