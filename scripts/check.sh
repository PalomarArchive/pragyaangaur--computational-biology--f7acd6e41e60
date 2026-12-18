#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -n "${MATHLIB_PACKAGES:-}" ]]; then
    export LEAN_PATH="$PWD"
    for package in "$MATHLIB_PACKAGES"/*; do
        if [[ -d "$package/.lake/build/lib/lean" ]]; then
            LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
        fi
    done
    exec lean "$@"
fi
exec lake env lean "$@"
