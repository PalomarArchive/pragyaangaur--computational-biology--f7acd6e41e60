"""Expand a seed with a redundant copy of each selected source coordinate."""
import argparse
import json
from pathlib import Path
from verify import inspect, masks


def expand(rows, selected):
    n = len(rows)
    expanded = [{'positive': row['positive'][:], 'negative': row['negative'][:]} for row in rows]
    for j in selected:
        duplicate = len(expanded)
        expanded.append({'positive': [j], 'negative': []})
        for i in range(n):
            for sign in ('positive', 'negative'):
                if j in rows[i][sign]:
                    expanded[i][sign].append(duplicate)
    return expanded


def read_model(n, path):
    literals = set()
    for line in path.read_text().splitlines():
        if line.startswith('v '):
            literals.update(int(v) for v in line.split()[1:] if int(v) > 0)
    if not literals:
        raise ValueError('No SAT model in log')
    rows = [{'positive': [j for j in range(n) if 2+i*n+j in literals],
             'negative': [j for j in range(n) if 2+n*n+i*n+j in literals]} for i in range(n)]
    selected = [j for j in range(n) if 2+2*n*n+j in literals]
    return rows, selected


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int)
    parser.add_argument('log', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    rows, selected = read_model(args.n, args.log)
    expanded = expand(rows, selected)
    fixed, cycles = inspect(masks(expanded))
    print(f'Seed {args.n}, copies {selected}, dimension {len(expanded)}, fixed={fixed}, local negative cycles={sorted(cycles)}')
    if fixed or cycles:
        raise SystemExit(1)
    args.output.write_text(json.dumps({'dimension': len(expanded), 'rows': expanded, 'seed': rows,
                                      'copied_sources': selected}, indent=2) + '\n')
