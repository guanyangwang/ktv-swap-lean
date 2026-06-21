#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
LAKE="${LAKE:-$ELAN_HOME/bin/lake}"
export ELAN_HOME

cd "$ROOT"

echo "building KTV"
"$LAKE" build KTV

echo "checking compatibility entry"
"$LAKE" env lean -D maxErrors=1 "$ROOT/KtvJohnsonMathlib.lean"
