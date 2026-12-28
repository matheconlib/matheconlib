#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for d in before after; do
  mkdir "$t/$d"
  cp "../tests/fixtures/review-evidence/$d/Probe.lean" "$t/$d/"
  (cd "$t/$d"; lean -o Probe.olean Probe.lean
   LEAN_PATH="$PWD:${LEAN_PATH:-}" python3 "$root/review.py" scan --local "$d" "../$d.json" Probe > "../$d.id")
done
a=$(cat "$t/before.id")
b=$(cat "$t/after.id")
python3 review.py diff "$t/before.json" "$a" "$t/after.json" "$b" "$t/report"
python3 -B - "$t/report.json" <<'PY'
import json,sys
from review import report

# A project's new dependency must survive a long list of implicit references.
uses = ['A'+str(i) for i in range(8)] + [
    'MathEconLibTest.test', 'MathEconLibExamples.example', 'MathEconLib.lemma']
entry = dict(module='Probe', kind='theorem', signature='sig', extraAxioms=[],
             typeUses=[], bodyUses=uses)
row = dict(name='consumer', changes=['added'], before=None, after=entry, callersAfter=[])
lines = list(report(dict(base='a', head='b', lean='test', baseModules={},
                         headModules={}, rows=[row])))
line = next(x for x in lines if 'bodyUses added' in x)
assert line.endswith('MathEconLib.lemma, MathEconLibExamples.example, MathEconLibTest.test, A0, A1, A2')
assert len(entry['bodyUses']) == 11
print('PASS project references first, six shown, full list preserved')
r={d['name']:d for d in json.load(open(sys.argv[1]))['rows']}
assert set(r)=={'consumer','changed','removed','source','unused'},r.keys()
assert 'signature' in r['changed']['changes']
assert 'signature' not in r['consumer']['changes']
assert r['source']['callersAfter']==[['consumer','bodyUses']]
assert r['unused']['callersAfter']==[] and 'added' in r['unused']['changes']
assert 'removed' in r['removed']['changes']
print('PASS signature, rename, body edge, namespace, comment, unused, removal')
PY
if python3 review.py diff "$t/before.json" "$b" "$t/after.json" "$b" "$t/x" 2>"$t/err"; then exit 1; fi
grep -q "snapshot receipt mismatch" "$t/err"
if LEAN_PATH="$t:${LEAN_PATH:-}" python3 review.py scan --local missing "$t/x" NoSuchModuleForReview 2>"$t/err"; then exit 1; fi
grep -q "unknown module prefix" "$t/err"
echo 'PASS changed receipt and missing artifact rejected'
