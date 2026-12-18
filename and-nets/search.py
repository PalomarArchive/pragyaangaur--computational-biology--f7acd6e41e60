"""Search signed conjunctions using SAT and exact local cycle constraints."""
import argparse
import itertools
import json
import time
from pathlib import Path

import z3
from verify import inspect, masks


def simple_cycles(n, max_length):
    for length in range(1, max_length + 1):
        for vertices in itertools.combinations(range(n), length):
            for rest in itertools.permutations(vertices[1:]):
                yield (vertices[0], *rest)


def xor_all(values):
    result = z3.BoolVal(False)
    for v in values:
        result = z3.Xor(result, v)
    return result


class Search:
    def __init__(self, n, seed, loopless=False, sparse=None):
        self.n = n
        self.p = [[z3.Bool(f'p_{i}_{j}') for j in range(n)] for i in range(n)]
        self.m = [[z3.Bool(f'm_{i}_{j}') for j in range(n)] for i in range(n)]
        self.present = [[z3.Or(self.p[i][j], self.m[i][j]) for j in range(n)] for i in range(n)]
        self.solver = z3.SolverFor('QF_FD')
        self.solver.set(random_seed=seed)
        for i in range(n):
            for j in range(n):
                self.solver.add(z3.Or(z3.Not(self.p[i][j]), z3.Not(self.m[i][j])))
            self.solver.add(z3.Not(self.m[i][i]))
            if loopless:
                self.solver.add(z3.Not(self.p[i][i]))
            if sparse:
                self.solver.add(z3.PbLe([(v, 1) for v in self.present[i]], sparse))
        for x in range(1 << n):
            terms = []
            for i in range(n):
                match = z3.And(*(z3.Not(self.m[i][j] if x & (1 << j) else self.p[i][j])
                                 for j in range(n)))
                terms.append(z3.Not(match) if x & (1 << i) else match)
            self.solver.add(z3.Or(*terms))
        self.cycles = set()

    def add_cycle(self, c):
        if c in self.cycles:
            return
        self.cycles.add(c)
        pred = {c[(i+1) % len(c)]: v for i, v in enumerate(c)}
        edges = [self.present[i][j] for i, j in pred.items()]
        parity = xor_all([self.m[i][j] for i, j in pred.items()])
        conflicts = []
        for j in range(self.n):
            rows = [i for i in c if pred[i] != j]
            if len(rows) > 1:
                conflicts.append(z3.And(z3.Or(*(self.p[i][j] for i in rows)),
                                        z3.Or(*(self.m[i][j] for i in rows))))
        self.solver.add(z3.Or(z3.Not(z3.And(*edges)), z3.Not(parity), *conflicts))

    def candidate(self):
        model = self.solver.model()
        return [{'positive': [j for j in range(self.n) if z3.is_true(model.eval(self.p[i][j]))],
                 'negative': [j for j in range(self.n) if z3.is_true(model.eval(self.m[i][j]))]}
                for i in range(self.n)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int)
    parser.add_argument('--max-cycle', type=int, default=4)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--loopless', action='store_true')
    parser.add_argument('--sparse', type=int)
    parser.add_argument('--timeout', type=int, default=60)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--near', type=Path)
    parser.add_argument('--distance', type=int, default=6)
    args = parser.parse_args()
    start = time.monotonic()
    search = Search(args.n, args.seed, args.loopless, args.sparse)
    if args.near:
        rows = json.loads(args.near.read_text())['rows']
        assert len(rows) == args.n
        differences = []
        for i, row in enumerate(rows):
            for j in range(args.n):
                p, m = search.p[i][j], search.m[i][j]
                if j in row['positive']:
                    differences.append(z3.Not(p))
                elif j in row['negative']:
                    differences.append(z3.Not(m))
                else:
                    differences.append(z3.Or(p, m))
        search.solver.add(z3.PbLe([(v, 1) for v in differences], args.distance))
    for c in simple_cycles(args.n, min(args.max_cycle, args.n)):
        search.add_cycle(c)
    print(f'Initial constraints for n={args.n}: {len(search.cycles)} cycles', flush=True)
    rounds = 0
    while True:
        remaining = args.timeout - (time.monotonic() - start)
        if remaining <= 0:
            print('TIMEOUT', flush=True)
            return
        search.solver.set(timeout=max(1, int(1000 * remaining)))
        status = search.solver.check()
        print(f'{status}: round={rounds} cycles={len(search.cycles)} elapsed={time.monotonic()-start:.1f}s', flush=True)
        if status != z3.sat:
            return
        rows = search.candidate()
        fixed, cycles = inspect(masks(rows))
        assert not fixed
        if not cycles:
            witness = {'dimension': args.n, 'rows': rows}
            print(json.dumps(witness), flush=True)
            if args.output:
                args.output.write_text(json.dumps(witness, indent=2) + '\n')
            return
        new = cycles - search.cycles
        assert new
        for c in sorted(new):
            search.add_cycle(c)
        rounds += 1


if __name__ == '__main__':
    main()
