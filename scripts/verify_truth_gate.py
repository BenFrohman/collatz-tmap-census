#!/usr/bin/env python3
"""Verify truth-gate.lock.json against the repository.

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.

Checks: the paper files hash to the locked sha256 values; Semantics.lean names those hashes;
every locked Lean theorem exists; `intended_correspondence` is not closed by `Iff.rfl`;
`paper_claim` never mentions `formal_claim`. Prints the approval status. With
`--require-approved` it also fails unless the lock says approved: true.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
lock = json.loads((root / "truth-gate.lock.json").read_text())
errors = []

sem = (root / lock["lock_file"]).read_text()
for rel, want in lock["paper"]["files"].items():
    got = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    if got != want:
        errors.append(f"{rel}: sha256 {got} != locked {want}")
    if want not in sem:
        errors.append(f"{rel}: locked sha256 not named in {lock['lock_file']}")

lean_text = "\n".join(p.read_text() for p in (root / "CollatzCensus").glob("*.lean"))
lean_text += "\n" + "\n".join(p.read_text() for p in (root / "CollatzCensus").rglob("*.lean"))
for label, names in lock["locked_statements"].items():
    for name in [n.strip() for n in names.split(",")]:
        if not re.search(r"\btheorem\s+" + re.escape(name) + r"\b", lean_text):
            errors.append(f"{label}: theorem {name} not found")

m = re.search(r"def paper_claim : Prop :=(.*?)\n/-- What the development proves", sem, re.S)
if not m:
    errors.append("paper_claim block not found")
elif "formal_claim" in m.group(1):
    errors.append("paper_claim mentions formal_claim")
c = re.search(r"theorem intended_correspondence[^\n]*:=\s*by(.*?)\n\n", sem, re.S)
if not c:
    errors.append("intended_correspondence not found")
elif "Iff.rfl" in c.group(1) or re.search(r"\bexact\s+Iff\.rfl|\bby\s+rfl\b", c.group(1)):
    errors.append("intended_correspondence is closed by Iff.rfl")

for e in errors:
    print("FAIL:", e)
status = "APPROVED" if lock.get("approved") is True else "UNAPPROVED (awaiting the author)"
print("truth gate status:", status)
if errors:
    sys.exit(1)
if "--require-approved" in sys.argv and lock.get("approved") is not True:
    print("FAIL: lock is not approved")
    sys.exit(1)
print("truth gate consistency: OK")
