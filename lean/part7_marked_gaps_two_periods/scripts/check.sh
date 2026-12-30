#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00 - Check frozen statements, build all three targets and audit the mapped declarations.
# Author Dave Goel
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

case "$#" in
    0) ;;
    1) case "$1" in
           --test|--scan) exec python3 -B scripts/audit.py "$1" ;;
           -h|--help) echo 'Usage: scripts/check.sh [--test | --scan]'; exit 0 ;;
           *) echo "Unknown argument: $1" >&2; exit 2 ;;
       esac ;;
    *) echo 'Usage: scripts/check.sh [--test | --scan]' >&2; exit 2 ;;
esac

for file in lean-toolchain lakefile.toml lake-manifest.json MarkedGaps.lean \
            RegistrySolution.lean RegistryChallenge.lean comparator.json \
            PrintAxioms.lean CLAIM_MAP.tsv FROZEN_STATEMENTS_SHA256SUMS; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done
sha256sum --strict -c FROZEN_STATEMENTS_SHA256SUMS

# The audit scans the sources before invoking Lake. Dependencies must be installed locally.
python3 -B scripts/audit.py
echo 'PASS Frozen statements, source scan, builds and mapped declaration audit.'
