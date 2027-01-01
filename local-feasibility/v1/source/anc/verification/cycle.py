"""Exact finite checks for the seven-cycle, using all matchings on the full graph."""

from functools import cache
from pathlib import Path
import re


EDGES = tuple((i, (i + 1) % 7) for i in range(7)) + ((4, 7),)
ORDINARY = (5, 2, 3, 4, 2, 5, 2)
A, U, C, D, W, B, V, X = (1 << i for i in range(8))


def matching(mask):
    return len({v for i, e in enumerate(EDGES) if mask >> i & 1 for v in e}) == 2 * mask.bit_count()


DAYS = [d for d in range(256) if matching(d)]


def check_word(word, deadlines, omit=None):
    assert all(d in DAYS for d in word)
    for i, f in enumerate(deadlines):
        if i == omit:
            assert all(not d >> i & 1 for d in word)
            continue
        if omit is not None:
            positions = [t for t, d in enumerate(word) if d >> i & 1]
            assert positions and max(b - a for a, b in zip(positions, positions[1:] + [positions[0] + len(word)])) <= f
        else:
            assert all(any(d >> i & 1 for d in word[t:t+f]) for t in range(len(word) - f + 1))


def cover_and_deletions():
    weights = (7, 7, 0, 15, 5, 8, 8)
    cover = [sum(1 << ((i + j) % 7) for j in (1, 3, 5)) + X * (i == 4) for i in range(7)]
    assert sum(weights) == 50 and all(q in DAYS for q in cover)
    for i, f in enumerate(ORDINARY + (12,)):
        assert sum(w for q, w in zip(cover, weights) if q >> i & 1) * f >= 60
    assert sum(60 // f for e, f in zip(EDGES, ORDINARY + (12,)) if 2 in e) == 50
    # Each word omits the corresponding edge in cyclic order, then the pendant edge.
    deletions = [
        [84, 74, 84, 42, 84, 74, 84, 162],
        [84, 41, 84, 165],
        [82, 41, 82, 74, 82, 161, 82, 74],
        [84, 82, 165, 82],
        [165, 74],
        [21, 74, 84, 74, 21, 74, 84, 194],
        [21, 42, 21, 42, 21, 162, 21, 42],
        [82, 21, 74, 84, 42],
    ]
    for i, word in enumerate(deletions):
        check_word(word, ORDINARY + (12,), i)


@cache
def transitions(old):
    # There is no deadline on X in the insertion argument.
    result = []
    for q in DAYS:
        nxt = tuple(0 if q >> i & 1 else a + 1 for i, a in enumerate(old))
        if all(a < f for a, f in zip(nxt, ORDINARY)):
            result.append((q, nxt))
    return result


def check_forcing():
    # Test the small implications with no deadline on X. A requirement
    # (t, q) demands every bit of q at t. An exclusion forbids any of them.
    def possible(left, right, requirements, exclusions=()):
        states = {(0,) * 7}
        for t in range(left, right + 1):
            allowed = {q for q in DAYS if all(q & mask == mask for i, mask in requirements if i == t)
                       and all(not q & mask for i, mask in exclusions if i == t)}
            states = {nxt for old in states for q, nxt in transitions(old) if q in allowed}
        return bool(states)

    def forces(left, right, requirements, conclusions, exclusions=()):
        assert possible(left, right, requirements, exclusions)
        for t, mask in conclusions:
            for i in range(8):
                if mask >> i & 1:
                    assert not possible(left, right, requirements, exclusions + ((t, 1 << i),))

    centre = ((0, X),)
    start = ((-1, D), (0, A))
    forces(-3, 3, centre, [(-2, D), (0, A+C), (2, D)])
    forces(-3, 7, centre, [(3, C)])
    forces(-3, 7, centre, [(4, D), (5, A+C), (7, B)], ((3, A),))
    forces(-2, 2, start, [(2, B)])
    forces(-2, 3, start, [(2, D)])
    forces(-2, 7, start, [(3, C), (4, D), (5, A+C), (7, B)])

    # A row gives necessary visits, not a complete calendar. Test each
    # printed visit separately, assuming only the condition on the left.
    cases = [
        (r"X\text{ at }t,\ A\text{ at }t+3", -3, centre + ((3, A),), (), 3),
        (r"X\text{ at }t,\ A\text{ absent at }t+3", -3, centre, ((3, A),), 5),
        (r"\text{Start at }t", -2, start, (), 5),
    ]
    for (label, left, required, absent, end), row in zip(cases, start_rows(), strict=True):
        condition, visits, bold = row
        assert condition == label and bold == [(end-1, "D"), (end, "A")]
        forces(left, 7, required, visits, absent)
        for day in range(1, end + 1):
            assert not possible(left, 7, required + ((day, X),), absent)
        for day in range(1, end):
            assert not possible(left, 7, required + ((day-1, D), (day, A)), absent)
    print("Three rows of forced visits, next starts and exclusions of X passed")

    for h in range(2, 7):
        for t in range(1, h):
            if t != 4:
                assert not possible(-2, h, start + ((t, X),))
    print("Fixed implications at X, at a start, and on every short remainder passed")


def start_rows():
    article = Path(__file__).resolve().parents[2]
    assert r"\startdays" in (article / "main.tex").read_text(encoding="utf-8")
    figures = (article / "poly-figures.tex").read_text(encoding="utf-8")
    table = figures.split(r"\newcommand{\startdays}")[1].split(r"\end{array}")[0]
    header, *rows = [line for line in table.splitlines() if "&" in line]
    assert header == r"\text{Day}&t-1&t&t+1&t+2&t+3&t+4&t+5&t+6&t+7\\ \hline"
    bits = dict(zip("AUCDWBVX", (A, U, C, D, W, B, V, X), strict=True))
    for line in rows:
        condition, *cells = line.rstrip("\\").split("&")
        visits, bold = [], []
        for offset, cell in zip(range(-1, 8), cells, strict=True):
            for letter in re.findall(r"\\nextvisit\{([AD])\}", cell):
                bold.append((offset, letter))
            names = re.sub(r"\\nextvisit\{([AD])\}", r"\1", cell)
            assert len(set(names)) == len(names)
            if names:
                visits.append((offset, sum(bits[c] for c in names)))
        yield condition, visits, bold


def bridge():
    """The central visit and both periodic tails in the cycle diagram."""
    tail = [0, B+D, C, D, A+C]
    one_side = tail * 3
    word = one_side[::-1] + [A+B+C+X] + one_side
    word = [d + sum(e for e in (U,V,W) if matching(d+e)) for d in word]
    assert all(d in DAYS for d in word)
    assert [i for i, d in enumerate(word) if d & X] == [15]
    for i, f in enumerate(ORDINARY):
        for j in range(len(word)-f+1):
            assert any(q >> i & 1 for q in word[j:j+f])
    print("Ordinary windows through the central visit and three repeats on each side passed")
    return word


def common_block(article, figures):
    """Read the three central matchings and test all eight centres at M = 12."""
    diagram = figures.split(r"\newcommand{\cyclediagram}")[1].split(r"\end{picture}")[0]
    assert r"$\color{rust}ABCX$ & -- & $BD$ & $C$ & $D$ & $AC$" in diagram
    caption = article.split(r"\label{fig:cycle}")[0].rsplit(r"\caption{", 1)[1]
    names = re.findall(r"\$([A-Z]{3,4})\$", caption)
    assert len(names) == 3 and r"$0,1,2$" in caption
    bits = dict(zip("AUCDWBVX", (A, U, C, D, W, B, V, X), strict=True))
    days = [sum(bits[c] for c in name) for name in names]
    word = bridge()
    m = 12
    mid = len(word) // 2
    assert word[mid:mid+3] == days
    assert days[0] | days[1] | days[2] == 255
    block = word[mid-m+1:mid+m]
    assert len(block) == 2*m-1
    check_word(block, ORDINARY + (m,))
    radius = m-3
    for bit in bits.values():
        day = m-1 + next(i for i, mask in enumerate(days) if mask & bit)
        centred = block[day-radius:day+radius+1]
        assert len(centred) == 2*m-5 and centred[radius] & bit
        check_word(centred, ORDINARY + (m,))
    print("All eight 19-day centres in one 23-day block passed at M = 12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cover_and_deletions()
    check_forcing()
    folder = Path(__file__).resolve().parents[2]
    common_block((folder / "main.tex").read_text(encoding="utf-8"),
                 (folder / "poly-figures.tex").read_text(encoding="utf-8"))
