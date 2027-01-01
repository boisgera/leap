#!/usr/bin/env bash
# Build the slides (BooleanLogic, PropositionalLogic, PredicateLogic, Tactics, Equality, ClosingTactics, Rewrite): X.lean -> X.lean.md -> X.lean.html
# (run `npm install` once beforehand)
set -euo pipefail
cd "$(dirname "$0")"

# Without a terminal, marp would wait for input on stdin.
npm run build </dev/null
