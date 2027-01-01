"""Generate the connected graphs, check the certificate and identify the survivors."""

import argparse
import os
import subprocess
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOTALS = (232591, 17463, 79178, 62436, 11834, 61300, 76002, 71731, 17)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def width(rows):
    return max(rows).bit_length()


def transpose(rows):
    return tuple(sum(((row >> j) & 1) << i for i, row in enumerate(rows))
                 for j in range(width(rows)))


def least(rows):
    """Minimise the sorted row masks over permutations of the columns."""
    def renumber(row, order):
        return sum(((row >> j) & 1) << k for k, j in enumerate(order))

    return min(tuple(sorted(renumber(row, p) for row in rows))
               for p in permutations(range(width(rows))))


def canonical(rows):
    if width(rows) > len(rows):
        rows = transpose(rows)
    if width(rows) == len(rows):
        return min(least(rows), least(transpose(rows)))
    return least(rows)


def extend(rows):
    # The new edge has at least one endpoint already present.
    for i, j in product(range(len(rows) + 1), range(width(rows) + 1)):
        if i == len(rows) and j == width(rows):
            continue
        new = list(rows)
        if i == len(rows):
            new.append(0)
        if not new[i] & (1 << j):
            new[i] |= 1 << j
            yield canonical(new)


def connected_graphs():
    shapes = {(1,)}
    for _ in range(7):
        shapes = {new for rows in shapes for new in extend(rows)}
    check(len(shapes) == 94, "unexpected graph count")
    return [tuple((i, j) for i, row in enumerate(rows)
                  for j in range(width(rows)) if row & (1 << j))
            for rows in sorted(shapes)]


def adjacency(edges):
    check(len(edges) == len(set(edges)) == 8, "invalid edge list")
    return [sum(1 << k for k, (u, v) in enumerate(edges)
                if (i, j) != (u, v) and (i == u or j == v)) for i, j in edges]


def expected():
    """Each row records the two possible deadlines towards hubs a and b."""
    left = {"A": 6, "B": 13, "C": 19, "D": 27}
    right = {"E": 3, "F": 6}
    pairs = [a + b for a, b in product(left, right) if a + b != "AE"]
    shapes = {}
    for size in range(3):
        for matching in combinations(pairs, size):
            used = set("".join(matching))
            if len(used) != 2 * size:
                continue
            rows = [(2, 3)]  # path through p
            rows += [(left[a], right[b]) for a, b in matching]
            rows += [(d, 0) for a, d in left.items() if a not in used]
            rows += [(0, d) for b, d in right.items() if b not in used]
            shapes[tuple(sorted(rows))] = matching
    check(len(shapes) == 17, "unexpected number of identifications")
    return shapes


def identify(edges, deadlines):
    columns = sorted({j for i, j in edges})
    check(len(columns) == 2, "expected two hubs")
    degree = {j: sum(v == j for u, v in edges) for j in columns}
    a, b = sorted(columns, key=degree.get, reverse=True)
    check((degree[a], degree[b]) == (5, 3), "unexpected hub degrees")
    labels = dict(zip(edges, deadlines, strict=True))
    return tuple(sorted((labels.get((i, a), 0), labels.get((i, b), 0))
                        for i in {u for u, v in edges}))


def verify(executable):
    graphs = connected_graphs()
    header = "".join(" ".join(map(str, adjacency(g))) + "\n" for g in graphs)
    proof = (HERE / "proof.txt").read_bytes()
    result = subprocess.run([executable], input=header.encode("ascii") + proof,
                            stdout=subprocess.PIPE, check=True)
    lines = result.stdout.decode("ascii").splitlines()
    check(lines and lines[-1].split() == ["Totals", *map(str, TOTALS)],
          "unexpected traversal totals")
    found = []
    for line in lines[:-1]:
        tag, index, *values = line.split()
        check(tag == "E" and 2 <= int(index) <= len(graphs), "invalid result record")
        found.append(identify(graphs[int(index) - 1], tuple(map(int, values))))
    shapes = expected()
    check(len(found) == len(shapes) and set(found) == set(shapes),
          "the surviving points differ from the claimed list")
    print("94 connected types, including the star")
    print("232591 boxes, 17463 words, 79178 references, 62436 splits")
    print("11834 proper-subset exclusions, 61300 faces")
    print("76002 points, 71731 within the clique budgets")
    print("836 pass the strict budgets, none with a maximum at 15 days")
    print("At 103 days all marks survive on exactly 17 of the 71731 points")
    print("At 105 days no point retains a maximum")
    print("Leaf identifications in the 17 cases")
    for matching in shapes.values():
        print("  " + (" ".join(matching) or "none"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="use a precompiled verify.cpp")
    args = parser.parse_args()
    if args.checker:
        verify(args.checker.resolve())
        return
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / ("verify.exe" if os.name == "nt" else "verify")
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                        HERE / "verify.cpp", "-o", exe], check=True)
        verify(exe)


if __name__ == "__main__":
    main()
