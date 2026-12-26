#!/bin/sh
set -eu
cd "$(dirname "$0")"
results=$(python3 -B check.py)
printf '%s\n' "$results"
printf '%s\n' "$results" | diff -u expected.txt -
proofs=$(lean -j1 Equality.lean) || { printf '%s\n' "$proofs"; exit 1; }
printf '%s\n' "$proofs"
case "$proofs" in *sorry*) echo 'unfinished proof' >&2; exit 1;; esac
