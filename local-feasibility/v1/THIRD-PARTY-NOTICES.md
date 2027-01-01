# Prior work and embedded fonts

## Scheduling results

Appendix C of the supplement uses fourteen five-task gap vectors from
Leszek Gąsieniec, Benjamin Smith and Sebastian Wild,
[Towards the 5/6-Density Conjecture of Pinwheel Scheduling](https://doi.org/10.1137/1.9781611977042.8),
ALENEX 2022, pp. 91–103. See [Table 1 of the preprint](https://arxiv.org/pdf/2111.01784v1#page=3)
and Section 7. The four-task example with gaps (3, 4, 5, 8) also occurs there.
The [checker](source/anc/verification/five/check.py) constructs the words in Table S7
from the gap constraints. The words agree with the earlier solutions up
to rotation, reversal and relabelling of equal bounds. The table layout
and the selection argument are specific to this supplement.

The article and supplement cite Gabriel Alan Mack for the path example
and its analysis, and [Open Math 1055](https://github.com/muhammadsqlan/math-with-ai/blob/752dcb6187e45a4a07614a8681878cc79da15d49/results/1055/audit/report.md)
for the earlier tree construction. The diagrams were drawn for this work.
The package includes no programs or proof files from those works.

## Fonts

The combined PDF embeds subsets of Latin Modern by B. Jackowski and J. M. Nowacki
and of AMSFonts, including LCIRCLE10 and MSAM10. The latter are copyright
(c) 1997, 2009 American Mathematical Society. The font programs retain
their notices. The PDF also carries the following license texts.

- Latin Modern uses the [GUST Font License](licenses/GUST-FONT-LICENSE.txt)
  and the [LaTeX Project Public License](licenses/LPPL-1.3c.txt).
- AMSFonts use the [SIL Open Font License 1.1](licenses/AMS-OFL-1.1.txt).
