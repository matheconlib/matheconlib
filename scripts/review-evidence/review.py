"""Offline review evidence for trusted, already built Lean projects."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def encode(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def snapshot(lines, label, requested):
    """Reduce one Lean process's output to a deterministic, path-free snapshot."""
    modules, ds, versions = ({}, {}, set())
    for line in lines:
        m = json.loads(line)
        name = m['module']
        versions.add(m['lean'])
        require(name not in modules, 'duplicate module')
        file = Path(m['path'])
        hashes = {}
        for ext in ['', '.server', '.private']:
            p = Path(str(file) + ext)
            if p.is_file():
                hashes['olean' + ext] = digest(p.read_bytes())
        require('olean' in hashes, 'missing artifact ' + name)
        modules[name] = dict(imports=sorted(m['imports']), files=hashes)
        for d in m['decls']:
            n = d.pop('name')
            require(n not in ds, 'ambiguous declaration ' + n)
            d['module'] = name
            d['signature'] = digest(encode(d.pop('type')))
            d['extraAxioms'] = sorted(set(d['axioms']) - ALLOWED)
            ds[n] = d
    require(set(requested) == set(modules) and modules, 'incomplete module set')
    require(len(versions) == 1, 'inconsistent Lean versions')
    return dict(schema=1, revision=label, lean=versions.pop(), modules=modules, declarations=ds)


def read(path, receipt):
    b = Path(path).read_bytes()
    require(digest(b) == receipt, 'snapshot receipt mismatch')
    obj = json.loads(b)
    require(obj['schema'] == 1, 'unknown schema')
    return obj


def callers(s):
    index = {}
    for n, d in s['declarations'].items():
        for k in ('typeUses', 'bodyUses'):
            for ref in d[k] or []:
                if ref != n:
                    index.setdefault(ref, []).append([n, k])
    return {k: sorted(v) for k, v in index.items()}


def compare(a, b):
    """Separate changes to an API from changes to its observed callers."""
    require(a['lean'] == b['lean'], 'toolchain mismatch')
    ca, cb = (callers(a), callers(b))
    x, y = (a['declarations'], b['declarations'])
    rows = []
    for n in sorted(set(x) | set(y)):
        left, right = (x.get(n), y.get(n))
        changes = ['added'] if not left else ['removed'] if not right else [k for k in left if left[k] != right[k]]
        if ca.get(n, []) != cb.get(n, []):
            changes.append('callers')
        if changes:
            rows.append(dict(name=n, changes=sorted(changes), before=left, after=right, callersBefore=ca.get(n, []), callersAfter=cb.get(n, [])))
    return dict(base=a['revision'], head=b['revision'], lean=a['lean'], rows=rows, baseModules=a['modules'], headModules=b['modules'])


def preview(delta):
    """Show MEL references first without dropping the other references from JSON."""
    ordered = sorted(delta, key=lambda n: (not n.startswith(
        ('MathEconLib.', 'MathEconLibTest.', 'MathEconLibExamples.')), n))
    return ', '.join(ordered[:6])


def report(r):
    yield '# Lean review evidence'
    yield f"\n{r['base']} → {r['head']} · Lean {r['lean']} · {len(r['rows'])} rows\n"
    yield 'Scope is limited to the selected modules. A body hash is a hint. Axiom collection and kernel replay are separate.\n'
    for side in ('baseModules', 'headModules'):
        yield (f'**{side}** · ' + ', '.join(sorted(r[side])) + '\n')
    if set(r['baseModules']) != set(r['headModules']):
        yield '**Scope differs.** Added or removed declarations may reflect module selection.\n'
    for m in sorted(set(r['baseModules']) & set(r['headModules'])):
        if r['baseModules'][m]['imports'] != r['headModules'][m]['imports']:
            yield f'Direct imports changed in {m}. See JSON for both lists.\n'
    for row in r['rows']:
        yield ('### ' + row['name'] + '\n')
        yield (', '.join(row['changes']) + '\n')
        for k in ['before', 'after']:
            d = row[k]
            if not d:
                continue
            yield f"- {k} · {d['module']} · {d['kind']} · signature {d['signature'][:16]} · extra axioms {d['extraAxioms']}"
        for k in ['typeUses', 'bodyUses']:
            old, new = [(row[s] or {}).get(k, []) for s in ['before', 'after']]
            if old is None or new is None:
                yield ('- ' + k + ' unavailable on at least one side')
                continue
            for label, delta in [('added', set(new) - set(old)), ('lost', set(old) - set(new))]:
                if delta:
                    yield (f'- {k} {label} ({len(delta)}) · ' + preview(delta))
        yield ('- Direct head callers in scope · ' + (', '.join((n + ' (' + k + ')' for n, k in row['callersAfter'][:6])) or 'none observed') + '\n')


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(required=True, dest='action')
    s = sub.add_parser('scan')
    s.add_argument('out')
    s.add_argument('modules', nargs='+')
    s.add_argument('--local', help='explicit local label instead of clean Git revision')
    d = sub.add_parser('diff')
    for k in ['base', 'baseReceipt', 'head', 'headReceipt', 'output']:
        d.add_argument(k)
    args = p.parse_args()
    if args.action == 'scan':
        require(len(set(args.modules)) == len(args.modules), 'duplicate module')
        require(all((re.fullmatch('[A-Za-z_]\\w*(?:\\.[A-Za-z_]\\w*)*', m) for m in args.modules)), 'invalid module')

        def revision():
            if args.local:
                require(re.fullmatch('[A-Za-z0-9_.-]+', args.local), 'invalid label')
                return 'local-' + args.local
            require(not subprocess.check_output(['git', 'status', '--porcelain']), 'dirty worktree')
            return subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
        rev = revision()
        raw = subprocess.check_output(['lean', '--run', str(ROOT.parent / 'ReviewEvidence.lean'), *args.modules], text=True)
        obj = snapshot(raw.splitlines(), rev, args.modules)
        require(revision() == rev, 'revision moved')
        data = encode(obj)
        Path(args.out).write_bytes(data)
        print(digest(data))
    else:
        r = compare(read(args.base, args.baseReceipt), read(args.head, args.headReceipt))
        r['receipts'] = [args.baseReceipt, args.headReceipt]
        Path(args.output + '.json').write_bytes(encode(r))
        md = '\n'.join(report(r)) + '\n'
        Path(args.output + '.md').write_text(md.replace('<', '&lt;'), encoding='utf-8')
if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as e:
        sys.exit('Evidence unavailable: ' + str(e))
