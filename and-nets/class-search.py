"""Search expanded copies of a fixed-point-free negative quotient.

Each class has a negative-only root. Other class members depend positively on
an earlier member and may carry additional negative literals from the root's
negative dependency classes. Negative literals on nonroot rows permit additional behavior, so the full
fixed-point test is encoded as well.
"""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

from cnf import CNF
from duplicate import read_model
from verify import inspect, masks


def build(sizes, quotient, max_cycle=None, free_quotient=False):
    n = sum(sizes)
    groups = tuple(i for i, size in enumerate(sizes) for _ in range(size))
    roots = {groups.index(group) for group in range(len(sizes))}
    cnf = CNF()
    p = [[cnf.var() for j in range(n)] for i in range(n)]
    m = [[cnf.var() for j in range(n)] for i in range(n)]
    allowed = [[] for j in range(n)]
    for i in range(n):
        for j in range(n):
            positive = groups[i] == groups[j] and j < i
            negative = groups[j] in quotient[groups[i]]
            if not positive:
                cnf.add(-p[i][j])
            if not negative:
                cnf.add(-m[i][j])
            if positive or negative:
                allowed[j].append((i, m[i][j] if negative else p[i][j], negative))
        if i in roots:
            if free_quotient:
                cnf.add(*(m[i][j] for j in range(n)))
            else:
                for group in quotient[groups[i]]:
                    cnf.add(*(m[i][j] for j in range(n) if groups[j] == group))
        else:
            cnf.add(*(p[i][j] for j in range(i) if groups[j] == groups[i]))
    for j in range(n):
        cnf.add(*(m[i][j] for i in range(n)))

    for x in range(1 << n):
        mismatch = []
        for i in range(n):
            match = cnf.both(-m[i][j] if x & (1<<j) else -p[i][j]
                             for j in range(n))
            mismatch.append(-match if x & (1<<i) else match)
        cnf.add(*mismatch)

    def visit(path, edges, odd):
        start, last = path[0], path[-1]
        for target, literal, negative in allowed[last]:
            if target == start and (odd ^ negative):
                pred = dict(zip(path, path[-1:] + path[:-1]))
                conflicts = []
                for source in range(n):
                    pos = [p[i][source] for i in path if pred[i] != source and groups[i] == groups[source] and source < i]
                    neg = [m[i][source] for i in path if pred[i] != source and groups[source] in quotient[groups[i]]]
                    if pos and neg:
                        conflicts.append(cnf.both((cnf.either(pos), cnf.either(neg))))
                cnf.add(*(-edge for edge in edges), -literal, *conflicts)
            elif target > start and target not in path and (max_cycle is None or len(path)<max_cycle):
                visit(path + [target], edges + [literal], odd ^ negative)
    for start in range(n):
        visit([start], [], False)
    return cnf


def search(n, seconds, output, selected_sizes=None, quotient_masks=None):
    if quotient_masks is None:
        quotient = [((i-1) % 4, (i-2) % 4) for i in range(4)]
    else:
        quotient = [tuple(j for j in range(len(quotient_masks)) if mask & (1<<j))
                    for mask in quotient_masks]
    count = len(quotient)
    assert all(i not in row for i,row in enumerate(quotient))
    assert not any(all(bool(x & (1<<i)) == all(not x & (1<<j) for j in row)
                       for i,row in enumerate(quotient)) for x in range(1<<count))
    automorphisms = [perm for perm in itertools.permutations(range(count))
                     if all(set(quotient[perm[i]]) == {perm[j] for j in quotient[i]}
                            for i in range(count))]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        partitions = [sizes for sizes in itertools.product(range(1,n-count+2), repeat=count)
                      if sum(sizes) == n and sizes == min(tuple(sizes[j] for j in perm) for perm in automorphisms)]
        partitions.sort(key=lambda sizes: (max(sizes)-min(sizes), sizes))
        for sizes in ([selected_sizes] if selected_sizes else partitions):
            cnf = build(sizes, quotient)
            formula, log = root/'problem.cnf', root/'solver.log'
            cnf.write(formula)
            with log.open('w') as stream:
                status = subprocess.run(['cadical','-t',str(seconds),str(formula)], stdout=stream, stderr=subprocess.STDOUT).returncode
            print(json.dumps({'sizes':sizes,'status':status,'clauses':len(cnf.clauses)}), flush=True)
            if status == 10:
                rows, _ = read_model(n, log)
                fixed, cycles = inspect(masks(rows))
                if fixed or cycles:
                    raise RuntimeError('Invalid class-search model')
                output.write_text(json.dumps({'dimension':n,'rows':rows},indent=2)+'\n')
                return True
    return False


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int)
    parser.add_argument('output', type=Path)
    parser.add_argument('--timeout', type=int, default=20)
    parser.add_argument('--sizes', type=int, nargs='+')
    parser.add_argument('--quotient', type=int, nargs='+')
    parser.add_argument('--emit', action='store_true')
    parser.add_argument('--free-quotient', action='store_true')
    parser.add_argument('--max-cycle', type=int)
    args=parser.parse_args()
    if args.emit:
        assert args.sizes and sum(args.sizes)==args.n
        count = len(args.sizes)
        if args.free_quotient:
            quotient = [tuple(j for j in range(count) if j != i) for i in range(count)]
        else:
            assert args.quotient and len(args.quotient)==count
            quotient = [tuple(j for j in range(count) if args.quotient[i] & (1<<j)) for i in range(count)]
        build(args.sizes, quotient, args.max_cycle, args.free_quotient).write(args.output)
        raise SystemExit(0)
    raise SystemExit(0 if search(args.n,args.timeout,args.output,tuple(args.sizes) if args.sizes else None,args.quotient) else 1)
