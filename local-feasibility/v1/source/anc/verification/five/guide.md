# Checking the five-edge classification

The proof in the [supplement](../../../supplement.tex) can be read without this
program. The optional [checker](check.py) uses only the Python 3.9+ standard
library. From the directory containing `verification/`, run

```sh
python3 -B verification/five/check.py ../supplement.tex
```

The argument is optional in the complete arXiv source tree.
A successful run ends with the two minimum periods. The expected output is

```text
48 calendars checked
tasks = 1, line graphs = 1
tasks = 2, line graphs = 2
tasks = 3, line graphs = 4
tasks = 4, line graphs = 10
tasks = 5, line graphs = 24
58736 vectors covered by tables
21 exception vectors excluded on five days
477 minimal vectors covered by direct search
(2, 5, 8, 240, 240) minimum period 16
(2, 4, 24, 24) minimum period 8
```

## From the source to calendars

The checker reads the gap list and word of each `calendar` macro in source order.
Tables S2–S7 have 7, 4, 7, 9, 7 and 14 entries. In an unspaced word
each letter occupies one day. In a spaced word each block occupies one
day. For example, `BC AD BC AE` gives gaps 2, 2, 2, 4, 4 in alphabetical
order, including the return from the last day to the first.

Every row must serve all the named tasks, respect the stated conflicts,
have the printed maximum gaps and fit the period bound. Table S4
also serves the cycle with a chord after removal of its final row.
For coverage the checker tries every relabeling of a table word that
still respects the conflicts. For a clique it suffices to compare sorted
gaps with sorted deadlines. In the case of the four-clique on B,C,D,E
with A adjacent to B,C, the checker also tries all permutations of the
four-clique words, adding A on every D or E day.

The words in Table S7 are also regenerated directly from their printed
gap bounds. For each period from five to sixteen, the program assigns
days to the spokes in alphabetical order, with a visit to A on day zero
by rotation. It tries smaller visit counts first and then earlier lists
of dates in lexicographic order. A task with bound f needs at least
the period divided by f, rounded up. The last spoke can use all remaining
days. The first successful word for each row must match the printed word.
The [third-party notices](../../THIRD-PARTY-NOTICES.md) give the provenance
of the gap vectors.

## From arbitrary graphs and deadlines to finite lists

To enumerate simple graphs with one through five edges, append each
possible unused edge. Its endpoints may include zero, one or two new
vertices. Number fresh vertices consecutively as they first appear.
Every finite simple graph without isolated vertices admits such a
numbering. Isolated vertices have no effect. Form the line graph of
each result and keep one labeling from each orbit under permutations of
the tasks. This step does not use the graph reductions in the supplement.

The singleton density bound rules out deadlines below two. Cap deadlines
at 16 for the five-clique and at eight otherwise. All tested calendars
are short enough that this preserves every gap comparison. For the
density tests put

`L = 6 × lcm(2, ..., K-1)`

for cap `K`. A deadline `f<K` costs `L/f` units. A capped
coordinate costs one symbolic unit. Test each nonsingleton maximal
clique against `5L/6`, and the two cycle cases against total cost
`5L/3`. Both budgets and all uncapped costs are multiples of six.
If a true instance passes, any test containing capped coordinates has
strictly positive slack before charging them. At least six units remain,
enough for all five symbolic charges. The converse for a particular
uncapped instance is unnecessary.

For the seven tabulated cases, counting both versions of the cycle,
the checker compares the full uncovered set with all relabelings of the
exceptional patterns in path order. Here the rare deadline is represented
by eight. For each of the 21 resulting vectors, it places the rare task
at the centre of five days. It enumerates possible service dates for
each other task, requiring a hit in every deadline window wholly inside
these days. Other occurrences of the rare task may be deleted. No
compatible assignment exists, so even a nonperiodic schedule is
impossible.

For the remaining graphs it suffices to test coordinatewise minimal
vectors passing the necessary tests. The passing set is upward closed,
so a vector is minimal exactly when no single coordinate can be decreased
by one while staying in the set. For each such vector the program tries
periods from one through eight. It lists all subsets of the period
meeting every cyclic window for each task, then chooses one subset per
task, requiring disjointness along conflicts. This gives a direct check
of the cases outside the tables.

## Minimum periods and scope

The checker reads both calendars in Table S8 and checks their lengths,
visits, conflicts and cyclic gaps on the full graphs in Appendix D.
For each sharp example it separately tries all periods up to and including
the claimed optimum. It enumerates disjoint service sets for the first
two clique tasks. The last two clique tasks need only one day each at
these lengths. On five spokes all remaining days can go to the third
task. For the four-spoke example, the attached edge can copy the other
24-spoke, and restriction to the clique preserves any period.

The graph enumeration has at most `1 × 3 × 9 × 19 × 33`
leaves before deduplication. The deadline loops visit 421,485 vectors
before density tests, including 210 sorted four-clique vectors and
11,628 sorted five-clique vectors. The direct search uses at most
`2^8` subsets per task and period. The sharpness check uses at most
`2^16` subsets per task. The program runs sequentially.

The program checks witnesses and coverage independently of the prose
case splits. It does not interpret LaTeX macros, check the exact density
formulas or lower limits on the rare deadline, or verify which original
graphs are bipartite. Those arguments are in the supplement.
