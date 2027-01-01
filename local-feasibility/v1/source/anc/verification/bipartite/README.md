# The bipartite bound through eight edges

From the directory containing `verification/` run

```sh
python3 -B verification/bipartite/verify.py
```

This uses Python 3.10 or later and a C++20 compiler. The default compiler
is `c++` with `-std=c++20 -O3`. Set `CXX` to another compiler executable
accepting those flags, or compile [verify.cpp](verify.cpp) separately
and pass the executable to `verify.py` with `--checker`. Both programs
use only their standard libraries. The default build uses a temporary
directory. No network access is needed.

An [alternative replay](replay.md) verifies the same data with a different
graph enumeration and a forward check of full blocks.

## What the calculation proves

Consider finite simple bipartite graphs with one to eight edges, positive
integer deadlines and poly density at most 5/6. Days are matchings, extra
visits are allowed and a block tests every deadline window contained in
it. A mark requires the specified edge on the middle day.

Take an inclusion-minimal infeasible set of edges. Separate marked blocks
restrict to it. A nominated maximum with feasible deletion must belong to
it and remains a maximum. By the article's result through seven edges,
a false positive for either test at 103 days must use all eight edges.
The graph is connected after removing isolated vertices, since components
can run together. The star is feasible by the integer Pinwheel theorem
cited in the article.

The calculation excludes **every maximum** at 105 days on the remaining
possible minimal failures. At 103 days it finds exactly 17 cases admitting
a maximum. Each of these admits every mark separately. The calculation
allows all maxima even before testing feasibility of their deletions.
The article gives a common periodic calendar after deleting the unique
maximum in the 17 cases.

## Graphs and boxes

[verify.py](verify.py) starts with one edge and adds unused edges with
at most one new vertex, which suffices by adding a spanning tree first.
The smaller bipartition class supplies the columns of a binary matrix.
Column zero is the low bit of each row mask. Minimise the sorted tuple
of row masks over all column permutations, trying both orientations in
a tie. Sort the resulting 94 types lexicographically, starting at one.
Edges are numbered from zero in row order, then by increasing column.

For each type after the star, [verify.cpp](verify.cpp) starts with the
box from 2 to 64 in each coordinate. The single symbol 64 represents
every deadline at least 64. Write `lo` and `hi` for the two corners.

* If the open conflict neighbourhood of edge i is contained in that of
  a distinct edge j, then i must have strictly smaller deadline. Otherwise
  deleting i and copying all visits to j would give a schedule.
* Choose a lexicographically least deadline vector under conflict
  automorphisms. At the first index moved by a permutation, the deadline
  is at most that of its image. This preserves the graph classification.
  In a simple bipartite graph the maximal conflict cliques of size at
  least two are the stars at vertices of degree at least two. The missing
  endpoints are leaves, so these cliques recover the graph.
* Propagate both kinds of inequalities at both ends of each interval,
  allowing equality at the cap. On each maximal clique the sum of rates
  below the cap must be at most 5/6, strictly less if a capped entry is
  present. Discard a box if `hi` fails. Raise each lower endpoint until
  it passes with the other entries at their upper endpoints. Iterate to
  stability. All comparisons use integers.

## Certificate records

[proof.txt](proof.txt) contains ASCII records in depth-first order.
A graph starts with `G g`. A box discarded by propagation consumes no
record. The remaining boxes each consume one record. Bit i of a day or
subset mask denotes edge i.

| Record | Check |
| --- | --- |
| `W word` | Read two hexadecimal digits per day. Check matching constraints, presence of every edge and maximum cyclic gaps at `lo`. A gap of at most 64 suffices for a capped entry. |
| `R k` | Reuse the checked gap vector of word k, counting W records from one within this graph. |
| `B i t` | Visit both parts of interval i, first above t and then at most t. |
| `P l i S` | With only deadlines in the decimal mask S enforced at `lo`, check that mark i fails at odd length l. An edge outside S and distinct from i must exist. |
| `M i` | Fix every coordinate except i at `lo` and test every value of i. The index −1 fixes all coordinates. |

For P, fix the coordinates in S. A schedule after deleting an edge
outside S and distinct from i would supply the missing block by cutting
about a late visit to i. This excludes minimality on the entire face.
For M, only points satisfying the clique bounds require a centre test.
If i has value 64 it is the unique maximum. The verifier requires i on
the middle day and omits its age. In a block of at most 105 days there
are at most 52 days on either side of the mark. Every window of 64 days
or more therefore contains the mark. This covers all deadlines represented
by 64. All fixed coordinates in P and M are strictly below 64.

After P or M the unchecked points have a first fixed coordinate that
increases. Visit one child for each such index in increasing order,
raising its lower endpoint by one and fixing earlier indices in the
specified set at their lower endpoints. The verifier requires the end
of the stream after the last graph.

## Checking the middle day

Enlarging a day to a maximal matching preserves every visit. From zero
trailing absences, reset served edges to zero and increment the other
tracked entries, rejecting any that reach a deadline. An entrywise
smaller vector permits every continuation of a larger one. Keep only the
minimal vectors after each step.

For length `2r+1`, read the two halves from their outer ends. Each gives
the same set of possible minimal vectors after r steps. For a proposed
middle matching, some pair u, v must satisfy `u[j] + 1 + v[j] < f[j]`
on every tracked edge j missing from that matching. This is precisely
the run of absences crossing the middle. Served edges need no further
check. The test also works for runs meeting the boundary. The code uses
one byte per entry. Individual ages are at most 62 and the largest
crossing sum is 125. Setting each high bit before subtraction allows
componentwise comparisons without a borrow between bytes.

A failed mark stays impossible at larger odd lengths by cropping. On an
M face, once every maximum has failed the verifier may stop at that point.

## Expected results

The verifier visits 232,591 boxes, including 380 discarded by propagation.
It checks 17,463 W, 79,178 R, 62,436 B, 11,834 P and 61,300 M records.
The M faces contain 76,002 points, of which 71,731 pass the clique tests.
For the strict test omit every capped rate and require each clique subtotal
to be strictly below 5/6. Of the 71,731 points, 836 pass this additional
necessary condition. All maxima fail at 15 days on these points. They can
therefore be skipped at 103 and 105 days. All 17 survivors at 103 days
have exact deadlines.

The driver identifies each survivor by its two hubs of degrees five and
three. For each other vertex it records the two incident deadlines towards
these hubs, with zero for a missing edge. The sorted pairs determine the
labelled graph. One pair is (2, 3). The other pairs come from four leaves
A, B, C, D with deadlines 6, 13, 19, 27 and two leaves E, F with deadlines
3, 6. The program compares the full list with all partial identifications
of opposite leaves avoiding AE. It prints one tree, seven single
identifications and nine double identifications.
