#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# != 1 || ( "$1" != 6 && "$1" != 7 ) ]]; then
    printf 'Usage: %s 6|7\n' "$0" >&2
    exit 2
fi
n=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
flags=()
if [[ "$n" == 6 ]]; then flags+=(--general); fi
python3 cnf.py "$n" "$work/problem.cnf" "${flags[@]}"
set +e
cadical --lrat --no-binary "$work/problem.cnf" "$work/proof.lrat" > "$work/solver.log"
status=$?
set -e
if [[ "$status" != 20 ]]; then
    cat "$work/solver.log"
    printf 'Solver did not report UNSAT (%s)\n' "$status" >&2
    exit 1
fi
shasum -a 256 "$work/problem.cnf" "$work/proof.lrat"
lean --run CheckLRAT.lean "$work/problem.cnf" "$work/proof.lrat"
