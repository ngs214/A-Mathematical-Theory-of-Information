#!/usr/bin/env bash
set -eo pipefail
cd "$(dirname "$0")/.."
if [[ -f "$HOME/.cache/rsforest-lean419/env.sh" && -z "${LIBPATH:-}" ]]; then
  source "$HOME/.cache/rsforest-lean419/env.sh"
  LIBPATH="$MATH/.lake/build/lib/lean"
  for i in "$MATH"/.lake/packages/*/; do
    LIBPATH="$LIBPATH:${i}.lake/build/lib/lean"
  done
fi
set -u
out="${OUT:-.check}"
export LEAN_PATH="$out:$LIBPATH"
mkdir -p "$out/Information" logs
for src in "$@"; do
  lean -j2 -o "$out/${src%.lean}.olean" "$src" 2>&1 | tee "logs/$(basename "$src" .lean).log"
done
