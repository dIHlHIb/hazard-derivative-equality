#!/bin/sh
set -eu
cd "$(dirname "$0")"
results=$(python3 -B check.py)
printf '%s\n' "$results"
printf '%s\n' "$results" | diff -u expected.txt -
sh check-lean.sh
