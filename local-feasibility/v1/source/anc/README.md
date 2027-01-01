# Local feasibility in Polyamorous Scheduling

Fabian Fetik · Version 1 · Manuscript dated 31 December 2026

[Article source](../main.tex) · [Supplement source](../supplement.tex) · [Shared figures](../poly-figures.tex)

The article proves the sharp lengths of two centred tests. Each finite upper bound uses a certificate. The supplement gives an alternative proof by hand through five edges, a classification and sharp period bounds, and direct proofs of five failed centres in the six- and seven-edge examples.

The [license notice](LICENSE.md) covers the article, supplement, data and software.
The [third-party notices](THIRD-PARTY-NOTICES.md) identify prior results and fonts.

## Reproduction

The checks run offline with Python 3.10 or later and its standard library. The two bipartite checks also use a C++ compiler. The first uses C++20 and the second C++17. By default the Python drivers invoke `c++` in a temporary directory. The two guides below explain how to choose a compiler or supply a compiled executable. Keep assertions enabled.

Unpack the complete arXiv source. The checks for the examples and five-edge classification read the TeX files one directory above this guide. Each certificate can also be verified separately using its own directory. From the directory containing this guide, check the ancillary files and run all seven checks.

```sh
sha256sum -c SHA256SUMS
python3 -B verification/five/check.py
python3 -B verification/examples.py
python3 -B verification/cycle.py
python3 -B verification/finite/verify.py
python3 -B verification/finite/replay.py
python3 -B verification/bipartite/verify.py
python3 -B verification/bipartite/replay.py
```

To build the article and supplement as one PDF, run these commands from the parent directory containing `main.tex`.
Use pdfLaTeX with the packages listed in the sources, including `caption`.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The checks were tested with CPython 3.12.3, GNU C++ 13.3.0 and pdfTeX 1.40.28 (TeX Live 2025, 3 August 2025 snapshot). The PDF can differ with the TeX distribution and fonts.

## Which claims are checked?

- **Five edges.** The [classification checker](verification/five/guide.md) reads all 48 calendars in Tables S2–S7 of the supplement, regenerates the fourteen words of Table S7 from their gap bounds and checks the two calendars in Table S8 against the stated conflicts and deadlines. This is independent of the certificate proof of the five-day row in the article.
- **Calendars and sharp examples.** The [example checker](verification/examples.py) reads the calendars from the text and figures. It uses independent specifications of the edges and deadlines.
  - It checks the cyclic gaps on the path in Figure 1 and all nine deadline pairs in Figure 10.
  - For the three examples in Section 3 it checks the marked blocks in Figure 3 and the deletion calendars in Table 3, reproduces the failed centres and compares the data with Table S9.
  - For the two assignments in Section 3.1 it checks the full symmetric blocks in Figure 4, the cover weights in Table 4 and the two longer lengths for each assignment. It reads all four rows of Table 5 and recomputes the numbers of reachable age vectors and the lists of possible middle matchings. It also checks the four short calendars and highlighted visits in Tables S11 and S12.
  - It checks the four-day cycles in Figure 5 and both deletion calendars for the nine-edge graph in Section 5.2. For the tree in Figure 7 and its 16 variants it checks the block obtained by reflecting Table 7, its middle 77 days and the deletion calendar.
  - In Section 6 it checks Table 8 and the square with four leaves, including its load, the two calendars in Table 9 and the missing centre at 15. The proofs of the upper bounds for the tree and the arguments forcing the short calendars appear in Section 5.1 and Appendix F, respectively.
- **The seven-cycle.** The [cycle checker](verification/cycle.py) uses all matchings, including the empty matching. It checks the cover, deletion calendars at deadline 12 and ordinary windows through three repeats on each side of the central visit. At deadline 12 it checks the pattern and the three matchings in Figure 6 against the construction, then checks the 23-day block and all eight centred 19-day subblocks. For each row of Table 6 it reads the displayed visits from the figure source, checks that the condition on the left is possible in the local block and verifies the forced visits, the next start and the exclusion of a second visit to X up to that start. The induction on the integers is in Section 4.2.
- **Upper bounds through seven edges.** The [certificate guide](verification/finite/README.md) describes the two verifiers and their common inputs. Section 6 proves why acceptance covers all positive integer deadlines subject to the density bound. Both verifiers also check the strict bipartite bound on the same boxes. The two exceptional assignments use the same graph with different orders of the same seven deadlines.
- **Eight bipartite edges.** The [first verification](verification/bipartite/README.md) and [second verification](verification/bipartite/replay.md) read the same certificate. They generate the graphs differently and use different algorithms for testing marked blocks. Both check the upper bounds of 15 days below poly density 5/6 and 105 days when equality is allowed. They also verify the complete list of 17 extremal instances in Section 6.4.
- **Written arguments.** The article proves the density identities, the results on infinite families, the reductions to finite checks, the symmetry arguments, the characterisation of unbounded test lengths and the growth bounds.
