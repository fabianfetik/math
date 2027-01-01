"""Finite companion to the five-edge classification. See README.md."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import lcm
from pathlib import Path
import re
import sys


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


LABELS = "ABCDE"


def graph(*cliques):
    return frozenset(tuple(sorted((LABELS.index(a), LABELS.index(b))))
                     for clique in cliques for a, b in combinations(clique, 2))


FOUR = graph("ABCD")
BOW = graph("ABC", "CDE")
CYCLE = graph("AB", "BD", "DE", "EC", "CA")
CHORD = CYCLE | graph("CD")
FAN = graph("ABC", "BCD", "CDE")
K4_PLUS = graph("ABC", "BCDE")
FIVE = graph("ABCDE")
TABLES = [(FOUR, 7), (BOW, 4), (CYCLE, 7), (FAN, 9), (K4_PLUS, 7), (FIVE, 14)]


def gaps(days, n):
    def longest(x):
        hits = [i for i, day in enumerate(days) if x in day]
        return max(b - a for a, b in zip(hits, hits[1:] + [hits[0] + len(days)]))
    return tuple(map(longest, LABELS[:n]))


def legal(days, edges):
    return all(not (LABELS[i] in day and LABELS[j] in day)
               for i, j in edges for day in days)


def star_word(period, limits):
    needed = [(period + d - 1) // d for d in limits]
    if sum(needed) > period:
        return None

    def assign(task, free):
        # A rotation puts a visit to A on day zero. Extra visits are allowed.
        minimum = needed[task] if task < 4 else len(free)
        maximum = len(free) - sum(needed[task + 1:])
        for size in range(minimum, maximum + 1):
            for dates in combinations(free, size):
                if not task and dates[0] != 0:
                    break
                following = dates[1:] + (dates[0] + period,)
                if any(b - a > limits[task] for a, b in zip(dates, following)):
                    continue
                rest = tuple(day for day in free if day not in dates)
                suffix = assign(task + 1, rest) if rest else ()
                if suffix is not None:
                    return (dates,) + suffix
        return None

    result = assign(0, tuple(range(period)))
    if result:
        return "".join(next(c for c, dates in zip("ABCDE", result) if i in dates)
                       for i in range(period))


def calendars(path):
    source = path.read_text(encoding="utf-8")
    source = re.sub(r"%.*", "", source)
    rows = re.findall(r"\\calendar\{([0-9, ]+)\}\{([A-E ]+)\}", source)
    require(len(rows) == sum(count for _, count in TABLES), ("row count", len(rows)))
    tables = {}
    start = 0
    for edges, count in TABLES:
        n = 4 if edges == FOUR else 5
        tables[edges] = []
        for values, word in rows[start:start + count]:
            days = word.split() if " " in word else list(word)
            require(set("".join(days)) == set(LABELS[:n]), word)
            require(all(len(set(day)) == len(day) for day in days), word)
            require(legal(days, edges), word)
            require(len(days) <= (16 if edges == FIVE else 8), word)
            require(tuple(map(int, values.split(","))) == gaps(days, n), word)
            if edges == FIVE:
                limits = gaps(days, n)
                words = (star_word(t, limits) for t in range(5, 17))
                require(next(filter(None, words), None) == word, ("generated word", word))
            tables[edges].append(days)
        start += count
    tables[CHORD] = [w for w in tables[CYCLE] if legal(w, CHORD)]
    require(tables[CHORD] == tables[CYCLE][:-1], "chord compatibility")
    print(len(rows), "calendars checked")
    return tables


def bounds(tables, edges):
    if edges in (FOUR, FIVE):
        n = 4 if edges == FOUR else 5
        return {tuple(sorted(gaps(w, n))) for w in tables[edges]}
    result = set()
    for days in tables[edges]:
        for order in permutations(LABELS):
            substitution = str.maketrans(LABELS, "".join(order))
            w = [day.translate(substitution) for day in days]
            if legal(w, edges):
                result.add(gaps(w, 5))
    if edges == K4_PLUS:
        for days in tables[FOUR]:
            for order in permutations("BCDE"):
                w = [order[LABELS.index(x)] for x in days]
                w = ["A" + x if x in "DE" else x for x in w]
                require(legal(w, edges), w)
                result.add(gaps(w, 5))
    return result


def rename(edges, p):
    return frozenset(tuple(sorted((p[i], p[j]))) for i, j in edges)


def line_graphs(n):
    # Number each new endpoint in order of first appearance.
    def extend(root, size):
        if len(root) == n:
            yield frozenset((i, j) for i, j in combinations(range(n), 2)
                            if set(root[i]).intersection(root[j]))
            return
        for a in range(size + 1):
            for b in range(a + 1, size + 1 + (a == size)):
                if (a, b) not in root:
                    yield from extend(root + [(a, b)], max(size, b + 1))

    pending = set(extend([], 0))
    while pending:
        edges = min(pending, key=lambda e: sorted(e))
        orbit = {rename(edges, p) for p in permutations(range(n))}
        pending -= orbit
        named = [g for g in (BOW, CYCLE, CHORD, FAN, K4_PLUS, FIVE) if g in orbit]
        yield named[0] if named else edges


def candidates(edges, n):
    # Use maximal cliques, and the full set in the two cycle cases.
    cap = 16 if edges == FIVE else 8
    unit = 6 * lcm(*range(2, cap))
    rates = [0, 0] + [unit // d for d in range(2, cap)] + [1]
    cliques = []
    for k in range(n, 1, -1):
        for c in combinations(range(n), k):
            if all(pair in edges for pair in combinations(c, 2)):
                if not any(set(c) <= set(other) for other in cliques):
                    cliques.append(c)
    tests = [(c, 5 * unit // 6) for c in cliques]
    if edges in (CYCLE, CHORD):
        tests.append((range(n), 5 * unit // 3))
    values = range(2, cap + 1)
    sorted_clique = n >= 4 and len(edges) == n * (n - 1) // 2
    vectors = (combinations_with_replacement(values, n) if sorted_clique
               else product(values, repeat=n))
    for f in vectors:
        if all(sum(rates[f[i]] for i in c) <= budget for c, budget in tests):
            yield f


def exceptions(edges):
    # Write every obstruction in path order, with the rare task last.
    base = graph("AB", "BC", "CD")
    universal = graph("AE", "BE", "CE", "DE")
    patterns = [
        (base | graph("AE", "DE"), (3, 2, 4, 2, 8)),
        (base | graph("AE", "CE", "DE"), (3, 2, 4, 2, 8)),
        (base | universal, (2, 4, 4, 2, 8)),
        (base | universal, (2, 4, 5, 2, 8)),
        (base | universal, (2, 4, 3, 3, 8)),
        (base | universal | graph("BD"), (2, 4, 3, 5, 8)),
    ]
    return {tuple(f[i] for i in p) for p in permutations(range(5))
            for g, f in patterns if rename(edges, p) == g}


@lru_cache(None)
def options(t, deadline, cyclic):
    # Bit i marks service on day i. Each required window must be hit.
    starts = range(t) if cyclic else range(t - deadline + 1)
    windows = [{(a + i) % t for i in range(deadline)} for a in starts]
    masks = [sum(1 << i for i in w) for w in windows]
    return [s for s in range(1 << t) if all(s & m for m in masks)]


def fits(edges, f, t, cyclic=True):
    allowed = [options(t, d, cyclic) for d in f]
    if not cyclic:
        allowed[-1] = [1 << 2]  # The rare task occurs at the middle day.
    order = sorted(range(len(f)), key=lambda i: len(allowed[i]))
    chosen = [0] * len(f)

    def visit(k):
        if k == len(f):
            return True
        i = order[k]
        forbidden = 0
        for j in order[:k]:
            if (min(i, j), max(i, j)) in edges:
                forbidden |= chosen[j]
        for s in allowed[i]:
            if not (s & forbidden):
                chosen[i] = s
                if visit(k + 1):
                    return True
        return False

    return visit(0)


def verify(tables):
    covered = excluded = minimal = 0
    seen = set()
    for n in range(1, 6):
        graphs = list(line_graphs(n))
        print(f"tasks = {n}, line graphs = {len(graphs)}")
        for edges in graphs:
            valid = set(candidates(edges, n))
            if (n == 4 and edges == FOUR) or (n == 5 and edges in tables and edges != FOUR):
                seen.add(edges)
                words = bounds(tables, edges)
                missing = {f for f in valid if not any(
                    all(a <= b for a, b in zip(w, f)) for w in words)}
                bad = exceptions(edges) if n == 5 else set()
                require(missing == bad, (edges, missing ^ bad))
                for f in bad:
                    # Put the unique capped task last.
                    z = f.index(8)
                    p = list(range(5))
                    p[z], p[4] = p[4], p[z]
                    require(not fits(rename(edges, p), tuple(f[i] for i in p), 5, False), f)
                covered += len(valid) - len(bad)
                excluded += len(bad)
            else:
                for f in valid:
                    if any(f[:i] + (x - 1,) + f[i + 1:] in valid for i, x in enumerate(f)):
                        continue
                    require(any(fits(edges, f, t) for t in range(1, 9)), (edges, f))
                    minimal += 1
    require(set(tables) <= seen, "missing table graph")
    print(covered, "vectors covered by tables")
    print(excluded, "exception vectors excluded on five days")
    print(minimal, "minimal vectors covered by direct search")


def clique_period(deadlines, t):
    # The last two tasks have deadlines greater than t. Reserve a single
    # day for each. All other dates free of A and B may serve C, if needed.
    needs_c = len(deadlines) == 5
    c_masks = set(options(t, deadlines[2], True)) if needs_c else set()
    for a in options(t, deadlines[0], True):
        for b in options(t, deadlines[1], True):
            if a & b:
                continue
            free = ((1 << t) - 1) ^ (a | b)
            dates = [i for i in range(t) if free & (1 << i)]
            for i, j in combinations(dates, 2):
                rest = free ^ (1 << i) ^ (1 << j)
                if not needs_c or rest in c_masks:
                    return True
    return False


def sharpness(path):
    # Table S8 uses one cell per day. The second graph has an extra edge at C.
    source = re.sub(r"%.*", "", path.read_text(encoding="utf-8"))
    before, _ = source.split(r"\label{tab:periods}")
    table = before.rsplit(r"\begin{displayblock}{table}", 1)[1]
    body = table.split(r"\begin{array}{@{}*{16}{c}@{}}")[1].split(r"\end{array}")[0]
    rows = [row.strip().split("&") for row in body.split(r"\\") if row.strip()]
    require(len(rows) == 2, "expected two calendars in Table S8")
    cases = [((2, 5, 8, 240, 240), 16, FIVE), ((2, 4, 24, 24), 8, FOUR | graph("CE"))]
    for days, (deadlines, target, conflicts) in zip(rows, cases):
        require(len(days) == target and set("".join(days)) == set(LABELS), days)
        require(all(day and len(day) == len(set(day)) for day in days), days)
        require(legal(days, conflicts), days)
        limits = deadlines if conflicts == FIVE else deadlines + (24,)
        require(all(d <= f for d, f in zip(gaps(days, 5), limits)), days)
        for t in range(1, target + 1):
            require(clique_period(deadlines, t) == (t == target), (deadlines, t))
        print(deadlines, "minimum period", target)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("Usage: python3 check.py [path/to/supplement.tex]")
    default = Path(__file__).resolve().parents[3] / "supplement.tex"
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else default
    words = calendars(path)
    verify(words)
    sharpness(path)
