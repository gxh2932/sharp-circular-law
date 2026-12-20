#!/usr/bin/env python3
"""Check local release integrity, references and the saved formal proof reports."""
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
F = ROOT / 'formalization'
D = ROOT / 'research/divergent'
V = ROOT / 'verification'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read(p):
    return p.read_text(encoding='utf-8')


def validate_manifest():
    files = set()
    for record in read(ROOT / 'SHA256SUMS').splitlines():
        digest, name = record.split('  ', 1)
        file = (ROOT / name).resolve()
        check(ROOT in file.parents and file not in files, 'Unexpected path ' + name)
        check(sha256(file.read_bytes()).hexdigest() == digest, 'Hash mismatch for ' + name)
        files.add(file)
    print(len(files), 'distributed files match SHA256SUMS.')
    return files


def validate_library(files):
    graph = {}
    for p in [F/'CircularLaw.lean', *(F/'CircularLaw').glob('*.lean')]:
        check(p in files, 'Unlisted library input ' + str(p))
        name = '.'.join(p.relative_to(F).with_suffix('').parts)
        graph[name] = set(re.findall(r'^import (CircularLaw(?:\.\w+)*)\s*$', read(p), re.M))
    seen, stack = set(), ['CircularLaw']
    while stack:
        name = stack.pop()
        if name not in seen:
            check(name in graph, 'Missing module ' + name)
            seen.add(name)
            stack.extend(graph[name])
    check(seen == set(graph) and len(seen) == 1130, 'Unexpected library scope')
    for name in ('SharpCriterion', 'LossCriterion', 'IteratedLogExamples', 'SparseCriterion', 'SublinearNullity'):
        check('CircularLaw.' + name in seen, 'Missing proof target ' + name)
    print(len(seen)-1, 'library modules are reachable from CircularLaw.lean.')
    plain = read(F/'PlainModel.lean')
    check(re.findall(r'^import (.+)$', plain, re.M) == ['Mathlib'], 'Model imports other libraries')
    names = set(re.findall(r'^def (\w+) : Prop :=', plain, re.M))
    direct = read(F/'SharpStatement.lean')
    check(names == set(re.findall(r'^#print axioms (\w+)$', direct, re.M)) and
          'sublinear_nullity' in names and len(names) == 13,
          'Direct proposition list changed')
    expected = {f'theorem {x} : PlainModel.{x} := @SharpStatement.{x}' for x in names}
    check(set(re.findall(r'^theorem .+$', read(F/'Comparison.lean'), re.M)) == expected,
          'Proof assignments changed')
    for ns in ('Comparison', 'SharpStatement'):
        report = set(read(V/(ns+'.log')).splitlines())
        expected = {f"'{ns}.{x}' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in names}
        check(report == expected, 'Unexpected axiom report for ' + ns)
    for file, marker in [('build', 'Build completed successfully'), ('Audit', 'Axiom audit passed:'),
                         ('project-replay', 'Project replay passed.'), ('replay', 'Exit status 0'),
                         ('CaptureAudit', "'CaptureAudit.capture' depends on axioms: [propext, Classical.choice, Quot.sound]"),
                         ('BernoulliAudit', "'BernoulliAudit.fixed_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]")]:
        check(marker in read(V/(file+'.log')), 'Incomplete report ' + file)
    check("'CircularLaw.sublinear_nullity' depends on axioms: [propext, Classical.choice, Quot.sound]"
          in read(V/'Audit.log').splitlines(), 'Missing nullity axiom check')
    print('All 13 proof assignments, recorded axiom lists and verification reports match.')


def validate_manuscript(files):
    included = set(re.findall(r'\\input\{([^}]+)\}', read(D/'divergent.tex')))
    check(included | {'divergent'} == {p.stem for p in D.glob('*.tex')}, 'Unexpected TeX inputs')
    statements = {(p.name, i) for p in D.glob('*.tex')
                  for i, line in enumerate(read(p).splitlines(), 1)
                  if re.match(r'^\\begin\{(theorem|lem|cor|prop)\}', line)}
    index = read(D/'REVIEW_MAP.md')
    mapped = [(p, int(line)) for p, line in re.findall(r'\]\((\w+\.tex)#L(\d+)\)', index)]
    check(len(mapped) == len(statements) == 20 and set(mapped) == statements,
          'Stale statement index')
    links = re.findall(r'\[`([^`\n]+)`\]\(([^)\n]+\.lean)#L(\d+)\)', index)
    check(len(links) == 70, 'Incomplete list of proof links')
    for label, path, line in links:
        target = (D/path).resolve()
        check(target in files and F in target.parents, 'Proof link outside package')
        declaration = read(target).splitlines()[int(line)-1].split()
        check(declaration[:2] == ['theorem', label.split('SharpStatement.')[-1]], 'Stale link ' + label)
    count = 0
    for doc in files:
        if doc.suffix != '.md':
            continue
        for link in re.findall(r'\]\(([^()\s]+)\)', read(doc)):
            url = link.split('#')[0]
            if not url or '://' in url or url.startswith('mailto:'):
                continue
            check((doc.parent/url).resolve() in files | {ROOT/'SHA256SUMS'}, f'Missing file linked from {doc.name}: {url}')
            count += 1
    print(f'{len(mapped)} statements, {len(links)} Lean anchors and {count} local document links verified.')


if __name__ == '__main__':
    members = validate_manifest()
    validate_library(members)
    validate_manuscript(members)
    print('Snapshot checks passed. For a Lean run, follow formalization/README.md.')
