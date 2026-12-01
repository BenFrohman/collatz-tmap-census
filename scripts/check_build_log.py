#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Scan the full `lake build` log.

Fails on any error, any `sorry`, `admit`, `native_decide` or `Lean.ofReduceBool`, and unless the
build reports success.  With `--print-axioms OUT`, also writes the `#print axioms` lines of the
log to OUT and fails unless there is at least one and each lists only propext,
Classical.choice and Quot.sound.

Usage: python3 scripts/check_build_log.py build.log [--print-axioms OUT]"""
import re, sys
log = open(sys.argv[1], encoding='utf-8', errors='replace').read().splitlines()
fail = False
if '--print-axioms' in sys.argv:
    out = sys.argv[sys.argv.index('--print-axioms') + 1]
    ok = {'propext', 'Classical.choice', 'Quot.sound'}
    text = '\n'.join(log)
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    none = re.findall(r"'([^']+)' does not depend on any axioms", text)
    lines = []
    for name, ax in rows:
        axs = {a.strip() for a in ax.replace('\n', ' ').split(',') if a.strip()}
        flag = '' if axs <= ok else '   <-- NONSTANDARD'
        fail |= not axs <= ok
        lines.append(f"'{name}' depends on axioms: [{', '.join(sorted(axs))}]{flag}")
    lines += [f"'{n}' does not depend on any axioms" for n in none]
    if not lines:
        lines.append('NO #print axioms OUTPUT FOUND'); fail = True
    lines.append('RESULT: FAIL' if fail else f'RESULT: {len(lines)} headline theorems, standard axioms only')
    open(out, 'w').write('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    sys.exit(1 if fail else 0)
bad = [l for l in log if re.search(r"\berror\b|\bsorry\b|\badmit\b|native_decide|ofReduceBool", l)]
ok = any('Build completed successfully' in l for l in log)
print(f'Scanned {len(log)} lines of the build log.')
for l in bad:
    print(f'HIT: {l}')
if not ok:
    print('BUILD DID NOT REPORT SUCCESS')
print('RESULT: 0 hits' if not bad and ok else 'RESULT: FAIL')
sys.exit(0 if (ok and not bad) else 1)
