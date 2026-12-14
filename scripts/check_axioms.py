#!/usr/bin/env python3
"""Fail closed if any expected theorem is missing or depends on a nonstandard axiom."""
import argparse
import re
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument('audit_source', type=Path)
p.add_argument('audit_log', type=Path)
a = p.parse_args()
expected = set(re.findall(r'^\s*#print axioms\s+([^\s]+)', a.audit_source.read_text(), re.M))
raw = a.audit_log.read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
found = {}
for match in re.finditer(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", raw, re.S):
    name, items = match.groups()
    found[name] = {x.strip() for x in (items or '').split(',') if x.strip()}
errors = []
if not expected:
    errors.append('no expected declarations')
for name in sorted(expected):
    if name not in found:
        errors.append(f'{name}: missing axiom report')
    elif found[name] - allowed:
        errors.append(f'{name}: forbidden axioms {sorted(found[name] - allowed)}')
    else:
        print(f'{name}: {sorted(found[name])}')
if errors:
    raise SystemExit('\n'.join(errors))
print(f'PASS: {len(expected)} expected declarations; standard axioms only.')
