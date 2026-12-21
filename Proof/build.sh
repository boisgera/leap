#!/usr/bin/env bash
# Build the Rewrite slides: Rewrite.lean -> Rewrite.lean.md -> Rewrite.lean.html
# (run `npm install` once beforehand)
set -euo pipefail
cd "$(dirname "$0")"

lmd Rewrite.lean
# Without a terminal, marp would wait for input on stdin.
npm run build </dev/null
