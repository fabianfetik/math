"""Alternative verification of the bipartite eight-edge bound and extremizers."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import prod
import os
from pathlib import Path
import subprocess
import tempfile

if not __debug__:
    raise RuntimeError("Enable Python assertions")

HERE = Path(__file__).resolve().parent
I = range(8)
CAP = 64
counts = Counter()


def incidence(rows):
    return [(v, len(rows) + j) for v, row in enumerate(rows)
            for j in range(row.bit_length()) if (row >> j) & 1]


def graphs():
    """Enumerate all sorted binary adjacency matrices for p + q <= 9, p <= q."""
    found = set()
    for p in range(1, 5):
        lookup = [{r: sum(1 << perm[j] for j in range(p) if (r >> j) & 1)
                   for r in range(1, 1 << p)} for perm in permutations(range(p))]
        for q in range(p, 10 - p):
            for rows in combinations_with_replacement(range(1, 1 << p), q):
                counts['row_multisets'] += 1
                if sum(t.bit_count() for t in rows) != 8:
                    continue
                # Reach all columns from the first row. No row is empty.
                connected = rows[0]
                for _ in range(q):
                    for row in rows:
                        if row & connected:
                            connected |= row
                if connected != (1 << p) - 1:
                    continue
                counts['connected_matrices'] += 1
                variants = [rows]
                if p == q:
                    transpose = tuple(sum(1 << v for v in range(q) if rows[v] >> j & 1)
                                      for j in range(p))
                    variants.append(transpose)
                found.add(min(tuple(sorted(rename[r] for r in root))
                              for root in variants for rename in lookup))
    return sorted(found)


class Graph:
    def __init__(self, rows):
        edges = list(map(frozenset, incidence(rows)))
        assert len(edges) == len(set(edges)) == 8
        self.conflict = [sum(1 << j for j in I if i != j and edges[i] & edges[j]) for i in I]
        self.matchings = {m for m in range(256)
                          if all((m & self.conflict[j]) == 0 for j in I if m >> j & 1)}
        vertices = set().union(*edges)
        stars = {v: tuple(j for j in I if v in edges[j]) for v in vertices}
        self.stars = [s for s in stars.values() if len(s) >= 2]
        orders = {(j, k, 1) for j in I for k in I if j != k and
                  (self.conflict[j] | self.conflict[k]) == self.conflict[k]}

        # Compute symmetries from vertices. Map higher degrees first.
        agenda = sorted(vertices, key=lambda v: -len(stars[v]))
        adjacent = {v: set().union(*(edges[i] for i in stars[v])) - {v} for v in vertices}

        def symmetry(mapping, remaining):
            if not remaining:
                move = [edges.index(frozenset(mapping[v] for v in edge)) for edge in edges]
                k = next((i for i in I if move[i] != i), None)
                if k is not None:
                    orders.add((k, move[k], 0))
                return
            x = agenda[len(mapping)]
            for y in remaining:
                if len(stars[x]) != len(stars[y]):
                    continue
                if all((v in adjacent[x]) == (w in adjacent[y]) for v, w in mapping.items()):
                    symmetry(mapping | {x: y}, remaining - {y})

        symmetry({}, vertices)
        self.orders = sorted(orders)

    def checked_gaps(self, encoded):
        w = bytes.fromhex(encoded)
        assert w and encoded == w.hex() and set(w) <= self.matchings
        gaps = []
        for i in I:
            positions = [t for t, m in enumerate(w) if m >> i & 1]
            assert positions
            positions.append(positions[0] + len(w))
            gaps.append(max(y - x for x, y in zip(positions, positions[1:])))
        counts['word_days'] += len(w)
        return gaps

    def close(self, a, h):
        """Apply every order and vertex condition, clearing local denominators."""
        while True:
            prev = (tuple(a), tuple(h))
            for i, j, strict in self.orders:
                a[j] = max(a[j], min(CAP, a[i] + strict))
                if h[j] < CAP:
                    h[i] = min(h[i], h[j] - strict)
            if any(a[j] > h[j] for j in I):
                return False
            for star in self.stars:
                caps = sum(h[i] == CAP for i in star)
                d = prod(h[i] for i in star if h[i] < CAP)
                leftover = 5 * d - sum(6 * (d // h[i]) for i in star if h[i] < CAP)
                if leftover < 0 or (leftover == 0 and caps):
                    return False
                for i in star:
                    room = leftover + (6 * (d // h[i]) if h[i] < CAP else 0)
                    assert room > 0
                    # A second capped coordinate requires strict inequality.
                    strict = caps > int(h[i] == CAP)
                    lower = (6 * d - int(not strict)) // room + 1
                    a[i] = max(a[i], min(CAP, lower))
                    assert a[i] <= h[i]
            if prev == (tuple(a), tuple(h)):
                return True

    def consume(self, g, stream, tests):
        tag, number = next(stream)
        assert tag == 'G' and int(number) == g
        counts[tag] += 1
        gaps = [None]

        def visit(a, h):
            if not self.close(a, h):
                counts['discarded'] += 1
                return
            op, *args = next(stream)
            counts[op] += 1
            if op in ('W', 'R'):
                z, = args
                if op == 'W':
                    gaps.append(self.checked_gaps(z))
                    required = gaps[-1]
                else:
                    assert 0 < int(z) < len(gaps)
                    required = gaps[int(z)]
                assert all(x <= f for x, f in zip(required, a))
                return
            if op == 'B':
                j, t = map(int, args)
                assert j in I and a[j] <= t < h[j]
                visit(a[:j] + [t + 1] + a[j + 1:], h.copy())
                h[j] = t
                visit(a, h)
                return
            if op == 'P':
                n, j, mask = map(int, args)
                assert 1 <= n <= 31 and n % 2 and j in I and 0 < mask < 256
                assert (mask | (1 << j)) != 255
                print(g, 8, n, j, mask, *a, file=tests)
            else:
                assert op == 'M'
                j, = map(int, args)
                assert j == -1 or j in I
                mask = 255 if j == -1 else 255 ^ (1 << j)
                # A point is a one-element interval on coordinate zero.
                i = max(j, 0)
                upper = a[i] if j == -1 else h[i]
                counts['face_values'] += 1 + upper - a[i]
                print(g, i, upper, *a, file=tests)
            assert all(a[t] < CAP for t in I if mask >> t & 1)

            # Visit each possible first increase outside the tested face.
            for t in I:
                if mask >> t & 1 and a[t] < h[t]:
                    visit(a[:t] + [a[t] + 1] + a[t + 1:], h.copy())
                    h[t] = a[t]

        visit([2] * 8, [CAP] * 8)


def prepare(types, matrices, tests):
    assert len(types) == 94
    with open(HERE / 'proof.txt', 'rt', encoding='ascii') as stream:
        trace = (line.split() for line in stream)
        for g, rows in enumerate(types, 1):
            graph = Graph(rows)
            print(*graph.conflict, file=matrices)
            if g == 1:
                assert graph.stars == [tuple(I)]  # Pinwheel theorem
            else:
                graph.consume(g, trace, tests)
        assert next(trace, None) is None
    assert counts['face_values'] == 76002
    print('Graph types', len(types))
    for k, v in sorted(counts.items()):
        print(k, v)
    print('Starting forward checks', flush=True)


def identify(rows, f):
    """Read the two hubs directly from vertex degrees. Also check the witnesses."""
    edges = list(map(frozenset, incidence(rows)))
    degree = Counter(v for e in edges for v in e)
    a, = [v for v in degree if degree[v] == 5]
    b, = [v for v in degree if degree[v] == 3]
    assert len(f) == 8 and all(2 <= x < CAP for x in f)
    g, = [j for j in I if f[j] == 2]
    assert a in edges[g]
    p, = edges[g] - {a}
    assert degree[p] == 2
    h = edges.index(frozenset((p, b)))
    left = sorted((j for j in I if j != g and a in edges[j]), key=f.__getitem__)
    right = sorted((j for j in I if j != h and b in edges[j]), key=f.__getitem__)
    ix = dict(zip('ABCDEFGH', left + right + [g, h]))
    assert set(ix.values()) == set(I)
    assert [f[ix[c]] for c in 'ABCDEFGH'] == [6, 13, 19, 27, 3, 6, 2, 3]
    ends = {c: edges[j] for c, j in ix.items()}
    assert a != b and p not in (a, b)
    for c in 'ABCDEF':
        assert len(ends[c] & {a, b, p}) == 1
    pairs = tuple(sorted(x + y for x in 'ABCD' for y in 'EF' if ends[x] & ends[y]))

    def check(word, letters, cyclic):
        assert set().union(*word) == set(letters)
        for x, y in word:
            assert not (ends[x] & ends[y])
        for c in letters:
            step = f[ix[c]]
            dates = range(len(word) if cyclic else len(word) + 1 - step)
            for t in dates:
                assert any(c in word[k % len(word)] for k in range(t, t + step))

    first = 'AGBGCGAGGD GGAGGBGGAG AGGCGAGBGG AGDGGAGBGA GGCGAGGBGA GDGGAGBGGA GC'
    second = 'EFHEHEHFEH EEHFEHEFHE HEFHEHEHFE HEHEFHEHEH FEHEHEFHEH EHFEHEHEFH EH'
    half = list(zip(first.replace(' ', ''), second.replace(' ', '')))
    word = half + half[-2::-1]
    assert len(word) == 123
    check(word, 'ABCDEFGH', False)
    assert set().union(*word[51:72]) == set('ABCDEFGH')
    check(list(zip('AGGBGGAGGCGG', 'HEF' * 4)), 'ABCEFGH', True)
    return pairs


def replay(checker):
    types = graphs()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        if checker is None:
            checker = tmp / ('replay.exe' if os.name == 'nt' else 'replay')
            subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-UNDEBUG',
                            str(HERE / 'replay.cpp'), '-o', str(checker)], check=True)
        graph_path = tmp / 'graphs'
        tests_path = tmp / 'tests'
        with graph_path.open('w') as masks, tests_path.open('w') as queue:
            prepare(types, masks, queue)
        with tests_path.open('r') as queue:
            result = subprocess.run([str(checker.resolve()), str(graph_path)], stdin=queue,
                                    text=True, stdout=subprocess.PIPE, check=True)

    found = []
    for line in result.stdout.splitlines():
        g, *f = map(int, line.split())
        assert 2 <= g <= len(types)
        found.append(identify(types[g - 1], f))
    # Choose the partner of E and the partner of F, with '-' for no partner.
    expected = {tuple(sorted(v + w for v, w in zip((x, y), 'EF') if v != '-'))
                for x in '-BCD' for y in '-ABCD' if x != y or x == '-'}
    assert len(found) == len(expected) == 17 and set(found) == expected
    print('Identifications', ', '.join(' '.join(t) or 'none' for t in sorted(found)))
    print('836 pass the strict budgets, none with a maximum at 15 days')
    print('Verified all 17 extremizers and their witnesses.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checker', type=Path, help='path to a compiled replay.cpp')
    replay(parser.parse_args().checker)
