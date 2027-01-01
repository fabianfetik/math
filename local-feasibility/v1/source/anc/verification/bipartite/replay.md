# A second check of the bipartite bound

From the directory containing `verification/` run

```sh
python3 -B verification/bipartite/replay.py
```

The check needs Python 3.10 or later, a C++17 compiler and the two
standard libraries. It reads [proof.txt](proof.txt) directly.
The driver builds [replay.cpp](replay.cpp) with `c++ -std=c++17 -O3 -UNDEBUG`
in a temporary directory. Set `CXX` to a compatible compiler executable or
pass a compiled executable with `--checker PATH`. Keep assertions enabled.
A successful run ends with `Verified all 17 extremizers and their witnesses.`

This is a second implementation for the [same certificate](README.md).
It shares the mathematical reduction to connected minimal failures with
eight edges, the Pinwheel theorem for the star and the certificate records.
It independently reconstructs the graphs, box coverage and local tests.

## Graphs and coverage

A connected eight-edge graph has at most nine nonisolated vertices.
[replay.py](replay.py) lists the binary adjacency matrices for all part
sizes p ≤ q with p + q ≤ 9. It starts with all multisets of q nonzero
p-bit rows. Row weights must sum to eight. Starting from the first row
and adjoining the columns of every intersecting row must reach every
column. These tests leave 1,052 matrices among 16,492 row multisets.
Minimising over column permutations and both orientations for square
matrices gives 94 types.

Symmetries come from enumerating vertex bijections that preserve adjacency.
Load bounds use the stars in the original graph. If d is the product of
the finite upper endpoints at a vertex, let R be the remaining capacity
in units of 1/(6d) after charging all other finite upper endpoints.
For the coordinate being updated, a finite deadline t needs 6d ≤ Rt,
strictly if another endpoint is capped. The program applies the resulting
integer bound directly. It also checks the 17,463 calendar words by
extracting the dates of each edge and appending its first date plus the
period. It checks every later use of the resulting cyclic gaps.

## Whole blocks

The C++ program lists maximal matchings by scanning independent sets in
decreasing mask order and removing sets already covered by a superset.
It checks each block from the first day to the last. Each active edge
starts with its deadline as the number of days available for service,
including today. A visit resets this counter to the deadline. An absence
decreases it by one. Reaching zero would violate a complete window.
On a marked middle day the matching must contain at least one of the
requested edges.

Among states reached by the same day's matching, a state with at least
as much time left on every edge can replace a state with less time.
Every continuation of the latter works from the former. The program
keeps separate lists for the different matchings.

The check covers 11,834 proper-subset records and all 76,002 points of
61,300 faces. Of these points 71,731 meet the clique load inequalities.
Of the latter, 836 have every finite clique subtotal strictly below 5/6.
The forward check excludes every maximum at 15 days on each of the 836.
It also tests all 71,731 points at 103 days.
Exactly 17 admit a 103-day block centred on some maximum. Each of the
17 admits every mark separately at length 103, fails at its maximum at
length 105 and has longest unmarked length 123.

Finally the driver identifies the vertices of degrees five and three,
recovers the connecting path and reads the leaf identifications directly
from the endpoints. It checks that all partial matchings avoiding AE
occur exactly once. On every resulting graph it verifies the reflected
123-day block and the period-12 calendar after deleting D.
