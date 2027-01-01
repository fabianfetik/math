"""Read the example rows from the TeX files. Use edge endpoints for conflicts."""
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

article = Path(__file__).resolve().parents[2]
source = (article / "main.tex").read_text(encoding="utf-8")
figures = (article / "poly-figures.tex").read_text(encoding="utf-8")
supplement = (article / "supplement.tex").read_text(encoding="utf-8")


def matching(edges):
    return len(set("".join(edges))) == 2 * len(edges)


def check_word(edges, deadlines, word, omit=None, *, cyclic=False):
    """Check a block, a periodic calendar or a periodic calendar after deletion."""
    assert word and all(set(q) <= set(edges) for q in word)
    assert all(matching([edges[e] for e in q]) for q in word)
    for e, f in zip(edges, deadlines, strict=True):
        hits = [t for t, q in enumerate(word) if e in q]
        if e == omit:
            assert not hits
        elif cyclic or omit is not None:
            assert hits and max(b-a for a, b in zip(hits, hits[1:] + [len(word)+hits[0]])) <= f
        else:
            times = [-1] + hits + [len(word)]
            assert all(b-a <= f for a, b in zip(times, times[1:])), (e, f, hits)


def maximal(edges):
    names = list(edges)
    days = ["".join(e for i, e in enumerate(names) if mask >> i & 1)
            for mask in range(1 << len(names))]
    valid = [q for q in days if matching([edges[e] for e in q])]
    return [q for q in valid if not any(set(q) < set(v) for v in valid)]


def middle(edges, f, lengths, mark=None):
    days = maximal(edges)
    current = {(0,) * len(f)}
    for t in range(max(lengths)//2 + 1):
        length = 2*t+1
        if length in lengths:
            possible = set()
            for q in days:
                if mark and mark not in q:
                    continue
                missing = [j for j, e in enumerate(edges) if e not in q]
                for left, right in combinations_with_replacement(current, 2):
                    if all(left[i]+1+right[i] < f[i] for i in missing):
                        possible.add(q)
                        break
            yield length, len(current), possible
        if length < max(lengths):
            candidates = {tuple(0 if e in day else age[i]+1 for i, e in enumerate(edges))
                          for day in days for age in current}
            current = {a for a in candidates if all(x < d for x, d in zip(a, f))}


def path_box():
    """Compare the shared four-day path calendar with the box in Section 6.3."""
    edges = dict(zip("ABDE", "pq qr rs st".split(), strict=True))
    assert r"\pathdiagram" in source and r"\boxdiagram" in source
    assert figures.count(r"\pathcalendar") == 3  # Definition and two uses.
    calendar, box = figures.split(r"\newcommand{\pathcalendar}")[1].split(r"\newcommand{\boxdiagram}")

    def labels(picture):
        cells = re.findall(r"^\\artlabel\{(\d+)\}\{(\d+)\}\{(?:\\color\{\w+\})?\$([^$]+)\$\}$",
                           picture, re.MULTILINE)
        return {(int(x), int(y)): value for x, y, value in cells}

    grid = labels(calendar)
    chart = labels(box)
    columns = sorted(x for x, y in grid if y == 70)
    rows = sorted((y for x, y in grid if x == 295), reverse=True)
    assert [grid[x, 70] for x in columns] == list("1234")
    assert [grid[295, y] for y in rows] == list(edges)
    marks = {(x, y) for (x, y), v in grid.items() if v == r"\bullet"}
    word = ["".join(grid[295, y] for y in rows if (x, y) in marks) for x in columns]
    assert word == ["AD", "BE", "A", "E"] and len(marks) == 6
    for e, y in zip(edges, rows, strict=True):
        hits = [t for t, day in enumerate(word) if e in day]
        gap = max(b-a for a, b in zip(hits, hits[1:] + [len(word)+hits[0]]))
        assert gap == int(chart[185, y])
    assert chart[412, 7] == "f_B" and chart[269, 44] == "f_D"
    horizontal = [int(chart[x, 7]) for x in (304, 348, 392)]
    vertical = [int(chart[289, y]) for y in (19, 44, 69)]
    assert horizontal == vertical == [4, 5, 6]
    for b in horizontal:
        for d in vertical:
            check_word(edges, [2, b, d, 2], word, cyclic=True)
    print("Path calendar, cyclic gaps and nine deadline pairs checked")


def smaller():
    data = [
        ("ABCDE" + "X", "oa ax oc od oe ox", [3,3,4,7,10,140], 11),
        ("ABCDE" + "X", "oa db bx od oe ox", [2,2,3,5,8,120], 9),
        ("ABCDEF" + "X", "oa ab bc od bx of ox", [2,3,3,4,6,19,60], 21),
    ]
    assert r"\shortblocks" in source
    rows = re.findall(r"^\\shortrow\{([123])\}\{\d+\}\{(\d+)\}\{([A-FX,-]+)\}$", figures, re.MULTILINE)
    assert [n for n, _, _ in rows] == ["1", "2", "3"]
    lines = [s for s in source.splitlines() if re.match(r"^G_[123]&", s)]
    assert [s.split("&")[0] for s in lines] == ["G_1", "G_2", "G_3"]
    periods = [s.split("&")[1].replace("\\", "").split() for s in lines]
    for i, (names, pairs, f, length) in enumerate(data):
        edges = dict(zip(names, pairs.split(), strict=True))
        _, radius, days = rows[i]
        block = ["" if day == "-" else day for day in days.split(",")]
        assert len(block) == 2*int(radius)+1
        assert len(block) == length - 2 and "X" in block[len(block)//2]
        check_word(edges, f, block)
        check_word(edges, f, periods[i], "X")
        assert f[-1] > len(block)
        if i == 2:
            check_word(edges, f, ["BX"] + periods[i][1:], "F")
        [(n, size, possible)] = list(middle(edges, f, [length], "X"))
        assert not possible
        label = f"$G_{i+1}$"
        [table] = [s for s in source.splitlines() if s.startswith(label + " &")]
        _, edge_list, deadline_list, last = table.split(" & ")
        assert edge_list == "$" + pairs.replace(" ", ",") + "$"
        assert deadline_list == "$" + ",".join(map(str, f)) + "$"
        assert int(last.split("\\")[0]) == length
        [other] = [s for s in supplement.splitlines() if s.startswith(label + " &")]
        assert re.findall(r"([a-z]{2})\((\d+)\)", other) == list(zip(pairs.split(), map(str, f)))
        assert f"[-{length//2},{length//2}]" in other
        print(f"G_{i+1}", n, size, "no X")


def short_calendars(name, edges, deadlines):
    """Check the four displayed local blocks in Appendix F, including the marked days."""
    macro = "\\" + name + "days"
    assert macro in supplement
    body = figures.split(r"\newcommand{" + macro + "}")[1].split(r"\end{array}")[0]
    [header] = [s for s in body.splitlines() if s.startswith(r"\text{Day}")]
    words = []
    for line in body.splitlines():
        if r"\text{ on day }" not in line:
            continue
        label, *cells = line.rstrip("\\").split("&")
        assert list(map(int, re.findall(r"\d+", header))) == list(range(len(cells)))
        mark = int(label[-1])
        prefix = r"\textcolor{jade}{\mathbf{"
        assert cells[mark].startswith(prefix) and cells[mark].endswith("}}")
        word = cells.copy()
        word[mark] = cells[mark][len(prefix):-2]
        assert all(re.fullmatch(r"[A-G]{2}", day) for day in word)
        assert label[0] == ("B" if name == "alpha" else "G")
        assert [i for i, day in enumerate(word) if label[0] in day] == [mark]
        check_word(edges, deadlines, word)
        words.append(" ".join(word))
    assert words == {
        "alpha": ["DE AG BC AG CF AD AG", "DE AG CF AG BC AD AG"],
        "beta": ["BC AD CF AG DE AC CF AD BC", "BC AD CF AC DE AG CF AD BC"],
    }[name]
    print(name, "two short calendars checked")


def middle_rows():
    """Read the four rows of Table 5, retaining the order of the two instances."""
    before, _ = re.sub(r"%.*", "", source).split(r"\label{tab:middle}")
    table = before.rsplit(r"\begin{displayblock}{table}", 1)[1]
    body = table.split(r"\midrule")[1].split(r"\bottomrule")[0]
    rows = []
    for line in body.split(r"\\"):
        if not line.strip():
            continue
        label, length, size, cells = [x.strip() for x in line.split("&")]
        assert cells.startswith("$") and cells.endswith("$")
        rows.append((label, int(length), int(size), cells[1:-1].split(",")))
    assert len(rows) == 4
    return iter(rows)


def seven():
    edges = dict(zip("ABCDEFG", "02 04 13 14 23 24 34".split()))
    days = "AC BC AD BE DE CF AG".split()
    assert set(maximal(edges)) == set(days)
    cases = [
        ("alpha", [2,8,4,5,11,6,3], [21,199,419,131,109,440,880],
         {37: (261,"AG BC CF DE"), 39: (247,"AG CF DE"),
          45: (213,"DE"), 47: (204,"")}),
        ("beta", [2,11,3,4,8,5,6], [331,21,549,219,111,528,440],
         {35: (311,"AD AG BC CF DE"), 37: (307,"AD AG BC CF"),
          43: (302,"BC"), 45: (299,"")}),
    ]
    assert r"\reflectedblocks" in source
    blocks = re.findall(r"^\\symrow\{(\\(?:alpha|beta))\}\{\d+\}\{([A-G])\}\{([A-G,]+)\}$",
                        figures, re.MULTILINE)
    printed = middle_rows()
    for (name, f, weights, target), (tag, marked, cells) in zip(cases, blocks, strict=True):
        assert tag == "\\" + name
        right = cells.split(",")
        word = right[:0:-1] + right
        assert len(word) == max(target)-2 and set(word) <= set(days)
        assert marked == "ABCDEFG"[f.index(max(f))] and marked in right[0]
        assert set("".join(right[:5])) == set(edges)
        check_word(edges, f, word)
        for e in edges:
            t = next(i for i, d in enumerate(right[:5]) if e in d)
            radius = len(right)-5
            mid = len(right)-1+t
            check_word(edges, f, word[mid-radius:mid+radius+1])
        for row in (f, weights):
            assert tag + "&" + "&".join(map(str, row)) in source.replace(" ", "")
        assert tag + "&" + "&".join(map(str, f)) in supplement.replace(" ", "")
        assert r"\text{edge}&" + "&".join(edges.values()) in supplement.replace(" ", "")
        short_calendars(name, edges, f)
        longest = len(word)
        separate = 2*radius + 1
        assert separate == min(target)
        missing = "B" if name == "alpha" else "E"
        deadline = f[list(edges).index(missing)]
        assert longest == (separate+2) + deadline - 2  # Lemma 3
        comparison = f" & {separate} & {longest} & {longest}"
        assert any(line.startswith("$"+tag+"$ (Section") and comparison in line
                   for line in source.splitlines())
        assert sum(weights) == 2199
        for e, deadline in zip(edges, f):
            assert sum(w for q,w in zip(days,weights) if e in q)*deadline == 2640
        for length, size, possible in middle(edges, f, target):
            print(name, length, size, sorted(possible))
            assert (size, sorted(possible)) == (target[length][0], target[length][1].split())
            if length in (separate, separate + 2):
                label = "$" + tag + "$" if length == separate else ""
                assert next(printed) == (label, length, size, sorted(possible)), (name, length)
        if name == "alpha":
            [line] = [s for s in source.splitlines() if s.lstrip().startswith(r"AD\ AG\ AC\ CF")]
            check_word(edges, f, line.rstrip(".").replace("\\", "").split(), "E")

    assert next(printed, None) is None


def chords():
    edges = dict(zip("pa pb Aq Bq aA bB X Y".split(), "pa pb Aq Bq aA bB aB qb".split()))
    f = [4,4,4,4,2,2,12,12]
    rows = re.findall(r"^[1-4] & \$([^$]*)\$ & \$([^$]*)\$", figures, re.MULTILINE)
    assert len(rows) == 4
    for i, e in enumerate("XY"):
        check_word(edges, f, [row[i].split(",") for row in rows], e)
    U, V, W, R = (s.split() for s in ("pa Aq bB", "pb Bq aA", "aA bB", "X Y"))
    for m in range(12, 101):
        word = [R,W] + [[U,V][j%2] for j in range(m-3)] + [W,R]
        assert len(word) == m+1
        check_word(edges, f[:6]+[m,m], word)


def tree():
    tree_text = source.split(r"\label{tree}")[1].split(r"\label{nine}")[0]
    a, b, x, y = [s.replace(" ", "") for s in re.findall(r"\\texttt\{([A-H ]+)\}", tree_text)]
    half = [l+r for l, r in zip(a, b, strict=True)]
    word = half + half[-2::-1]
    deletion = [l+r for l, r in zip(x, y*4, strict=True)]
    f = [6, 13, 19, 27, 3, 6, 2, 3]
    assert len(word) == 123 and len(deletion) == 12
    assert r"Tree (Section~\ref{tree}) & 103 & 103 & 123" in source
    assert set("".join(word[51:72])) == set("ABCDEFGH")
    assert [(i, w) for i, w in enumerate(word) if w[0] != "G" and w[1] != "H"] == [(0, "AE"), (122, "AE")]
    dates = [[i for i, w in enumerate(word) if e in w] for e in "ABCDEFGH"]
    assert [t[0] for t in dates] == [0, 2, 4, 9, 0, 1, 1, 2]
    assert [max(j-i for i, j in zip(t, t[1:])) for t in dates] == [6, 13, 19, 23, 3, 6, 2, 3]
    ticks = [i for i in dates[-1] if 23 <= i <= 99]
    assert (ticks[0], ticks[-1]) == (23, 99)
    assert "".join(str(j-i) for i, j in zip(ticks, ticks[1:])) == "22323"*6+"22"
    assert "".join(word[i][0] for i in ticks) == "CABADABA"*4+"C"
    count = 0
    for i in "4123":  # E retains its own end (4) or meets B, C or D.
        for j in "50123":
            if i == j:
                continue
            edges = dict(zip("ABCDEFGH", ["a0", "a1", "a2", "a3", "b"+i, "b"+j, "ap", "pb"]))
            check_word(edges, f, word)
            check_word(edges, f, deletion, "D")
            count += 1
    assert count == 17
    print("Tree and identifications", count, "witnesses and deletions")


def square():
    edges = dict(zip("ABCDEFGZ", "ax ap ay ab pr rb bu av".split()))
    f = [3, 4, 7, 10, 2, 5, 2, 210]
    body = source.split(r"\stephead{Sharpness below $5/6$.}")[1]
    assert ",".join(map(str,f)) in body
    loads = {v: sum(Fraction(1,d) for e,d in zip(edges.values(), f) if v in e)
             for v in set("".join(edges.values()))}
    assert max(loads.values()) == loads["a"] == Fraction(349,420) < Fraction(5,6)
    rows = body.split(r"\begin{array}{l}")[1].split(r"\end{array}")[0]
    block, cycle = [row.replace("\\", "").split() for row in rows.strip().splitlines()]
    assert len(block) == 13 and "Z" in block[6] and f[-1] > 13
    check_word(edges, f, block)
    check_word(edges, f, cycle, "Z")
    [(n, size, possible)] = list(middle(edges, f, [15], "Z"))
    assert not possible
    print("Bipartite square below 5/6", n, size, "no Z")


def nine():
    body = source.split(r"\label{nine}")[1].split(r"\label{finite}")[0]
    calendars = body.split("respectively.")[1].split(r"\[")[1].split(r"\]")[0]
    days = calendars.replace(r"\qquad", " ").replace(r"\quad", " ").split()
    picture = figures.split(r"\newcommand{\ninediagram}")[1].split(r"\end{picture}")[0]
    nodes = re.findall(r"\\artnode\{(\d+)\}\{(\d+)\}.*?\$(\d)\$", picture)
    vertex = {(u, v): k for u, v, k in nodes}
    lines = re.findall(r"(\d+) (\d+) m (\d+) (\d+) l S\}", picture)
    pairs = [vertex[u, v]+vertex[x, y] for u, v, x, y in lines]
    labels = re.findall(r"\$([A-GRS])\\,\{:\}\\,([234M])\$", picture)
    assert pairs == "06 15 24 25 34 35 36 16 26".split()
    assert labels == list(zip("ABCDEFGRS", "2424434MM"))
    assert len(days) == 8
    edges = dict(zip("ABCDEFGRS", pairs))
    f = [2, 4, 2, 4, 4, 3, 4, 24, 24]
    check_word(edges, f, days[:4], "S")
    check_word(edges, f, days[4:], "R")
    print("Nine edges, both deletion calendars")


if __name__ == "__main__":
    path_box()
    smaller()
    seven()
    chords()
    tree()
    square()
    nine()
    print("All example rows checked.")
