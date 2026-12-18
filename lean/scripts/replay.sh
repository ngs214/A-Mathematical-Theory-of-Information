#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tag="$1"
mkdir -p logs
[[ "$tag" =~ ^[[:alnum:]]+$ ]]
test -f "releases/$tag.zip"
run=$(mktemp -d)
python3 -m zipfile -e "releases/$tag.zip" "$run"
(cd "$run" && python3 scripts/rebuild.py "$tag") | tee "logs/replay-$tag.log"
cp -r "$run/logs/rebuild-$tag" logs/
echo "Checked extraction at $run"
