#!/usr/bin/env bash
# Run from a source checkout. Supply a writable report directory if desired.
set -euo pipefail
cd "$(dirname "$0")/.."
reports="${1:-.lake/verification}"
mkdir -p "$reports"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build > "$reports/build.log" 2>&1 || { tail -60 "$reports/build.log"; exit 1; }
tail -1 "$reports/build.log"
for module in Audit SharpStatement PlainModel Comparison BernoulliAudit CaptureAudit; do
    lake env lean -DautoImplicit=false -DwarningAsError=true \
      -o ".lake/build/lib/lean/$module.olean" "$module.lean" > "$reports/$module.log" 2>&1 \
      || { cat "$reports/$module.log"; exit 1; }
    cat "$reports/$module.log"
done
python3 - "$reports" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
direct=(p/'SharpStatement.log').read_text()
names=re.findall(r'^#print axioms (\w+)$',Path('SharpStatement.lean').read_text(),re.M)
assert len(set(names))==13 and 'sublinear_nullity' in names
expected={f"'{ns}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for ns in ['SharpStatement'] for name in names}
assert set(direct.splitlines())==expected
assert (p/'Comparison.log').read_text().replace("'Comparison.","'SharpStatement.")==direct
assert 'Axiom audit passed:' in (p/'Audit.log').read_text()
for k in ('CaptureAudit','BernoulliAudit'):
    assert (p/(k+'.log')).read_text().strip().endswith('depends on axioms: [propext, Classical.choice, Quot.sound]')
print('All 13 direct statements matched. The library and supplementary axiom checks passed.')
PY
LEAN_NUM_THREADS=1 lake env leanchecker --verbose SharpStatement PlainModel Comparison \
  BernoulliAudit CaptureAudit > "$reports/replay.log" 2>&1 || { cat "$reports/replay.log"; exit 1; }
printf 'Exit status 0\n' >> "$reports/replay.log"
cat "$reports/replay.log"
