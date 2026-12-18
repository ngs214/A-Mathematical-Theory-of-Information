#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs/direct
if [[ -f "$HOME/.cache/rsforest-lean419/env.sh" && -z "${LIBPATH:-}" ]]; then
  source "$HOME/.cache/rsforest-lean419/env.sh"
  LIBPATH="$MATH/.lake/build/lib/lean"
  for i in "$MATH"/.lake/packages/*/; do
    LIBPATH="$LIBPATH:${i}.lake/build/lib/lean"
  done
fi
if [[ -n "${LIBPATH:-}" ]]; then
  export LEAN_PATH="${OUT:-.check}:$LIBPATH"
  lean -j2 -o "${OUT:-.check}/Information.olean" Information.lean
else
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
export AUDIT_SLICES=${JOBS:-3}
pids=()
for ((i=0; i<AUDIT_SLICES; i++)); do
  AUDIT_SLICE=$i lean -j1 scripts/Direct.lean > "logs/direct/$i.jsonl" &
  pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
python3 - "$AUDIT_SLICES" <<'PY'
import pathlib, json,sys
p=pathlib.Path('logs/direct')
data=[json.loads(x) for i in range(int(sys.argv[1])) for x in (p/(str(i)+'.jsonl')).read_text().splitlines()]
assert len(data)==len({(a['module'],a['name']) for a in data})>0
(p/'all.jsonl').write_text(''.join(json.dumps(x,ensure_ascii=False)+'\n' for x in data))
print('Independent collectAxioms:',len(data),'records')
PY
