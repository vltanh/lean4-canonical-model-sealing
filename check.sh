#!/usr/bin/env bash
set -euo pipefail
lake build
if grep -nE '(^|[[:space:]])(sorry|admit|axiom|unsafe|native_decide)([[:space:]]|$)' Canonical.lean Canonical/*.lean; then
  echo "Unexpected proof escape or new axiom" >&2
  exit 1
fi
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re, sys
from pathlib import Path
expected = Path("Audit.lean").read_text().count("#print axioms")
report = Path(sys.argv[1]).read_text()
checked = 0
for line in report.splitlines():
    if "does not depend on any axioms" in line:
        checked += 1
    elif "depends on axioms:" in line:
        names = re.search(r"\[([^\]]+)\]", line)
        if names is None or set(names.group(1).split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
            sys.exit("Unexpected dependency in " + line)
        checked += 1
if not expected or expected != checked:
    sys.exit(f"Incomplete audit, got {checked} of {expected} reports")
print(f"Checked {checked} declarations")
PY
