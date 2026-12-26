#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ./*.lean "$work/"
cd "$work"
printf 'leanprover/lean4:v4.19.0\n' > lean-toolchain
"${LEAN:-lean}" --version | grep -F 'version 4.19.0,' ||
  { echo 'Lean 4.19.0 is required' >&2; exit 1; }
export LEAN_PATH=.
for name in Equality Realize Signs Count Minima; do
  "${LEAN:-lean}" -j1 -o "$name.olean" "$name.lean" > "$name.log" 2>&1 ||
    { cat "$name.log"; exit 1; }
  cat "$name.log"
  if grep -E 'sorry|warning:|error:' "$name.log"; then exit 1; fi
done
