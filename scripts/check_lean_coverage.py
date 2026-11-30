#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Fail unless every tracked .lean module (other than lakefile.lean) is imported by the
library root CollatzCensus.lean or is the root itself, so that `lake build` builds every
.lean file in the repository.  No skip lists."""
import re, subprocess, sys
files = subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
root = open('CollatzCensus.lean', encoding='utf-8').read()
imported = set(re.findall(r'^import\s+(\S+)', root, re.M))
missing = []
for f in files:
    if f in ('lakefile.lean', 'CollatzCensus.lean'):
        continue
    mod = f[:-5].replace('/', '.')
    if mod not in imported:
        missing.append(f)
print(f'{len(files)} tracked .lean files; {len(imported)} modules imported by CollatzCensus.lean')
for m in missing:
    print(f'NOT BUILT: {m}')
sys.exit(1 if missing else 0)
