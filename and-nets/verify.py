"""Check an and-net by evaluating every state and its local signed graph."""
import argparse
import json
from pathlib import Path


def masks(rows):
    n = len(rows)
    result = []
    for row in rows:
        p, m = row['positive'], row['negative']
        if len(set(p)) != len(p) or len(set(m)) != len(m):
            raise ValueError('Duplicate literal')
        if set(p) & set(m) or any(not 0 <= j < n for j in p + m):
            raise ValueError('Invalid literal')
        result.append((sum(1 << j for j in p), sum(1 << j for j in m)))
    return result


def evaluate(network, x):
    return sum((x & p == p and x & m == 0) << i for i, (p, m) in enumerate(network))


def negative_cycles(graph):
    """Enumerate negative simple cycles, using their least vertex as the start."""
    n = len(graph)
    for start in range(n):
        def visit(v, path, parity):
            for w, sign in graph[v]:
                odd = parity ^ sign
                if w == start:
                    if odd:
                        yield tuple(path)
                elif w > start and w not in path:
                    yield from visit(w, path + [w], odd)
        yield from visit(start, [start], 0)


def local_graph(network, x):
    n = len(network)
    fx = evaluate(network, x)
    graph = [[] for _ in network]
    for j in range(n):
        changed = evaluate(network, x ^ (1 << j)) ^ fx
        for i in range(n):
            if changed & (1 << i):
                sign = ((x >> j) ^ (fx >> i)) & 1
                graph[j].append((i, sign))
    return graph


def inspect(network):
    fixed_points, cycles = [], set()
    for x in range(1 << len(network)):
        if evaluate(network, x) == x:
            fixed_points.append(x)
        cycles.update(negative_cycles(local_graph(network, x)))
    return fixed_points, cycles


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('witness', type=Path)
    args = parser.parse_args()
    data = json.loads(args.witness.read_text())
    network = masks(data['rows'])
    fixed, cycles = inspect(network)
    print(json.dumps({'dimension': len(network), 'states_checked': 1 << len(network),
                      'fixed_points': fixed, 'local_negative_cycles': sorted(cycles)}))
    if fixed or cycles:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
