# The certificate through seven edges

From the directory containing `verification/` run both verifiers with Python 3.10 or later and assertions enabled.

```sh
python3 -B verification/finite/verify.py
python3 -B verification/finite/replay.py
```

[verify.py](verify.py) uses [gen.py](gen.py) to grow connected graphs by adding edges. It recursively checks local impossibility from left to right with cached age vectors. [replay.py](replay.py) generates trees by leaf attachment and adds the missing edges in all possible ways. It uses strict residual budgets for capped entries and pairs half-block states at the middle day. It needs only the two data files and the standard library. Neither program calls the other.

## Exact load comparisons

For a maximal conflict clique the rate bound is 5/6. For a set of at
least five edges with matching number two it is 5/3. Both bounds apply
to the sum of rates for deadlines below 48. A capped entry in the set
makes the inequality strict, since its actual rate is positive.

Let D be the least common multiple of the integers from 2 to 47.
In units of 1/(8D), [verify.py](verify.py) charges one unit per capped
entry. The bound and all uncapped charges are multiples of eight in
these units. Any positive remainder therefore covers up to seven such
charges, while a zero remainder permits none. This implements the strict
comparison exactly.

[replay.py](replay.py) works in units of 1/D. It omits capped charges
and requires at least one unit of slack whenever the set contains a
capped entry. In both programs the comparison is a necessary condition
on the represented deadlines. Section 6.3 explains how the local tests
cover every deadline represented by 48.

## Input order and conventions

The ASCII file `proof.txt` has one record per line. Vertex and edge indices start at zero. Graphs are grouped by edge count, then sorted lexicographically by the least sorted edge list over vertex labellings of nondecreasing degree. In a daily mask bit i represents the edge at index i.

A graph with equal open conflict neighbourhoods is skipped. Otherwise the record `G g` gives the graph's position, counted from one in the full order. Start with the box from 2 to 48 in every coordinate. As in Section 6.2, 48 represents every deadline at least 48. A box eliminated by the order and budget rules consumes no record. Each surviving box uses one of the following records.

| Record | Check |
| --- | --- |
| `W m1 ... mt` | Check the cyclic calendar at the lower corner. |
| `B i x` | Check first the child with coordinate i above x, then the child at most x. |
| `H l i` | Reject a centre at i at the upper corner with length l. Another coordinate exceeds l. |
| `P l i j` | Reject a centre at i at the lower corner with length l after omitting j. |
| `M l i` | At the lower corner reject every maximum at length l. If l exceeds the separate length, reject i at the separate length as well. Otherwise i is −1. |

P and M are followed by children in increasing order of the first changed coordinate among the lower endpoints at most l. The unchanged region is excluded by the current record. Child processing is depth first. Both verifiers require the end of the stream immediately after the final graph.

The ASCII file `witnesses.txt` covers the two seven-edge vectors in Section 6.4 in order of failed lengths 45 (beta) and 47 (alpha). For each edge i, `D i` begins a cyclic word after deletion and `C i` a block centred at i. To read a `D i` word, clear bit i in every mask. Only the remaining edges count. The words are lists of decimal matching masks. For the edge order use Section 3.1. Positive examples in this file need not be the same words as the printed examples.

## Strict bipartite bound

An M face with at least two coordinates above l cannot contain a minimal failure. Keep a tested maximum and delete a different edge with no window. The same failed centre excludes the deletion. Otherwise test the fixed coordinates and the upper endpoint of any free coordinate, omitting capped rates. A subtotal of at least 5/6 excludes strict density. The first verifier tests the vertices of each bipartite graph and the second uses the maximal conflict cliques. Both retain five faces with lengths 5, 7, 7, 7, 7.

## Expected results

The 131 connected graph types give 67,257 box visits, counting visits pruned before any record. The verifiers check 28,340 words, 26,390 splits, 738 H, 4,772 P and 6,973 M records. The longest verified words by size have lengths 1, 2, 7, 9, 27, 56 and 154. For 3,013 M records at most one coordinate exceeds the tested length. Their largest second-highest deadline is 19. Only the two stated M records exceed 37 days.

The second verifier also counts 30 M records above 21 days in 29 symmetry classes. This counts records. Additional tests would be needed to classify instances passing at length 21.
