"""Deterministic CNF for the exact minimum-dimension decision problem.

The optional minimality constraints are justified for the least counterexample.
Every global simple directed cycle of odd sign must have conflicting off-cycle
literal requirements, which is equivalent to absence of a local negative cycle.
"""
import argparse
import itertools
import json
from pathlib import Path


class CNF:
    def __init__(self):
        self.variables = 0
        self.clauses = []
        self.gates = {}
        self.true = self.var()
        self.clauses.append((self.true,))

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        literals = set(lits)
        if self.true in literals or any(-v in literals for v in literals):
            return
        literals.discard(-self.true)
        self.clauses.append(tuple(sorted(literals)))

    def either(self, values):
        s = set(values)
        if self.true in s or any(-v in s for v in s):
            return self.true
        s.discard(-self.true)
        if not s:
            return -self.true
        if len(s) == 1:
            return next(iter(s))
        key = tuple(sorted(s))
        if key in self.gates:
            return self.gates[key]
        v = self.var()
        self.gates[key] = v
        for x in key:
            self.add(-x, v)
        self.add(-v, *key)
        return v

    def both(self, values):
        return -self.either(-v for v in values)

    def xor(self, a, b):
        return self.either((self.both((a, -b)), self.both((-a, b))))

    def odd(self, values):
        out = -self.true
        for v in values:
            out = self.xor(out, v)
        return out

    def unary_count(self, values):
        previous = []
        for v in values:
            current = []
            for k in range(len(previous)+1):
                # At least k+1 true: already k+1, or k and the new bit.
                a = previous[k] if k < len(previous) else -self.true
                b = previous[k-1] if k else self.true
                current.append(self.either((a, self.both((b,v)))))
            previous = current
        return previous

    def write(self, path):
        with path.open('w') as f:
            f.write(f'p cnf {self.variables} {len(self.clauses)}\n')
            for c in self.clauses:
                f.write(' '.join(map(str, c)) + ' 0\n')


def cycles(n, max_cycle=None):
    for length in range(2,min(n,max_cycle or n)+1):
        for vertices in itertools.combinations(range(n),length):
            for rest in itertools.permutations(vertices[1:]):
                yield (vertices[0],*rest)


def build(n, minimal=True, faces=0, enhanced=False, max_cycle=None, copies=None, reduce=False, anchor=None, near=None, distance=0):
    cnf = CNF()
    p = [[cnf.var() for _ in range(n)] for _ in range(n)]
    m = [[cnf.var() for _ in range(n)] for _ in range(n)]
    selected = [cnf.var() for i in range(n)] if copies is not None else []
    if selected and copies < n:
        cnf.add(-cnf.unary_count(selected)[copies])
    edge = [[cnf.either((p[i][j],m[i][j])) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            cnf.add(-p[i][j],-m[i][j])
        cnf.add(-m[i][i])
        if minimal:
            cnf.add(-p[i][i])
            cnf.add(*edge[i])
    mismatches = []
    for x in range(1 << n):
        mismatch = []
        for i in range(n):
            match = cnf.both(-m[i][j] if x & (1<<j) else -p[i][j] for j in range(n))
            mismatch.append(-match if x & (1<<i) else match)
        cnf.add(*mismatch)
        mismatches.append(mismatch)
    if faces:
        assert minimal
        for k in range(1,faces+1):
            for fixed in itertools.combinations(range(n),k):
                free = [i for i in range(n) if i not in fixed]
                for values in itertools.product((0,1),repeat=k):
                    base = sum(v<<i for i,v in zip(fixed,values))
                    states = [base+sum(v<<i for i,v in zip(free,remaining)) for remaining in itertools.product((0,1),repeat=len(free))]
                    cnf.add(*(cnf.both(-mismatches[x][i] for i in free) for x in states))
    if minimal:
        # Every nonempty proper set has an outgoing edge (strong connectivity).
        for x in range(1,(1<<n)-1):
            cnf.add(*(edge[i][j] for j in range(n) if x & (1<<j)
                      for i in range(n) if not x & (1<<i)))
    if reduce:
        assert minimal and copies is None
        for j in range(n):
            cnf.add(*(m[i][j] for i in range(n)))
            atleast_two = cnf.unary_count(edge[j])[1]
            cnf.add(atleast_two,*(p[i][j] for i in range(n)))
    if near is not None:
        assert len(near)==n
        changes=[]
        for i,row in enumerate(near):
            for j in range(n):
                if j in row["positive"]:changes.append(-p[i][j])
                elif j in row["negative"]:changes.append(-m[i][j])
                else:changes.append(edge[i][j])
        cnf.add(-cnf.unary_count(changes)[distance])
    if anchor:
        k,d = anchor
        assert 2 <= k < n and 1 <= d < k
        cnf.add(p[0][k]); cnf.add(m[d][k])
        for j in range(k):
            successor=(j+1)%k
            cnf.add(edge[successor][j])
            other=[i for i in range(k) if i!=successor]
            cnf.add(-cnf.either(p[i][j] for i in other),-cnf.either(m[i][j] for i in other))
        cnf.add(cnf.odd(m[(j+1)%k][j] for j in range(k)))
    # Simultaneous relabeling permits sorting by numbers of positive and negative inputs.
    pc = [cnf.unary_count(r) for r in p]
    mc = [cnf.unary_count(r) for r in m]
    sort_start=n if near is not None else (anchor[0]+1 if anchor else 0)
    for i in range(sort_start,n-1):
        for a,b in zip(pc[i],pc[i+1]):
            cnf.add(-a,b)
        eq = cnf.both(-cnf.xor(a,b) for a,b in zip(pc[i],pc[i+1]))
        for a,b in zip(mc[i],mc[i+1]):
            cnf.add(-eq,-a,b)
    if enhanced:
        for i in range(max(1,sort_start),n-1):
            eq = cnf.both(-cnf.xor(a,b) for a,b in zip(pc[i]+mc[i],pc[i+1]+mc[i+1]))
            cnf.add(-eq,-m[0][i],m[0][i+1])
            cnf.add(-eq,-p[0][i],edge[0][i+1])
    for c in cycles(n, max_cycle):
        pred = {c[(k+1)%len(c)]:v for k,v in enumerate(c)}
        existing = [edge[i][j] for i,j in pred.items()]
        odd = cnf.odd(m[i][j] for i,j in pred.items())
        conflicts = []
        for j in range(n):
            other = [i for i in c if pred[i]!=j]
            if len(other)>1:
                positive = cnf.either(p[i][j] for i in other)
                negative = cnf.either(m[i][j] for i in other)
                conflicts.append(cnf.both((positive,negative)))
        if selected:
            for i,j in pred.items():
                for k in c:
                    if k != i:
                        opposite = cnf.either((cnf.both((p[i][j],m[k][j])),cnf.both((m[i][j],p[k][j]))))
                        conflicts.append(cnf.both((selected[j],opposite)))
        cnf.add(*(-v for v in existing),-odd,*conflicts)
    return cnf


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--general',action='store_true')
    parser.add_argument('--faces',type=int,default=0)
    parser.add_argument('--enhanced',action='store_true')
    parser.add_argument('--max-cycle',type=int)
    parser.add_argument('--copies',type=int)
    parser.add_argument('--reduce',action='store_true')
    parser.add_argument('--anchor',nargs=2,type=int)
    parser.add_argument('--near',type=Path)
    parser.add_argument('--distance',type=int,default=4)
    args=parser.parse_args()
    cnf=build(args.n,not args.general,args.faces,args.enhanced,args.max_cycle,args.copies,args.reduce,args.anchor,json.loads(args.near.read_text())['rows'] if args.near else None,args.distance)
    cnf.write(args.output)
    print(f'{args.n}: {cnf.variables} variables, {len(cnf.clauses)} clauses')
