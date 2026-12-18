#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ -z "${MATHLIB_PACKAGES:-}" ]]; then
    lake build
    audit_output=$(lake env lean scripts/Audit.lean)
else
    # Rebuild every project module into a fresh directory using an existing Mathlib cache.
    build_dir=$(mktemp -d)
    trap 'rm -rf "$build_dir"' EXIT
    export LEAN_PATH="$build_dir"
    for package in "$MATHLIB_PACKAGES"/*; do
        if [[ -d "$package/.lake/build/lib/lean" ]]; then
            LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
        fi
    done
    mkdir -p "$build_dir/LuriaDelbruck"
    for module in Statement Crossing Spatial Proof Consequences; do
        lean -o "$build_dir/LuriaDelbruck/$module.olean" "LuriaDelbruck/$module.lean"
    done
    lean -o "$build_dir/LuriaDelbruck.olean" LuriaDelbruck.lean
    audit_output=$(lean scripts/Audit.lean)
fi

printf '%s\n' "$audit_output"
for theorem in conjecture unique_mode tie_mode canonical_antitone canonical_antitone_iff; do
    expected="'LuriaDelbruck.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! grep -Fxq "$expected" <<< "$audit_output"; then
        printf 'Unexpected axiom audit for %s\n' "$theorem" >&2
        exit 1
    fi
done
