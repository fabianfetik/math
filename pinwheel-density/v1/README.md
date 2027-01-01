# Pinwheel density for large minimum periods and Bamboo Garden Trimming

Fabian Fetik · Version 1 · Manuscript dated 31 December 2026

Publication date 2026-12-31 · [arXiv:2612.50834v1](https://arxiv.org/abs/2612.50834v1) · [DOI](https://doi.org/10.48550/arXiv.2612.50834)

[Read the paper](pinwheel-density-v1.pdf) · [LaTeX source](article/pinwheel-density.tex) · [Rights and font notices](LICENSE.md)

Theorem 1 on page 2 compares four quantities at the same integer $m$.
Their common scale is $J(m)$, the least number of extra days per deadline
that guarantees a cyclic schedule for every list of integer deadlines
in $[m,2m]$ with density at most one.

## Reading the paper

- Sections 1 and 2 give the comparison on pages 1–4. Erasing all
  visits to a label of shortest deadline lets us shorten every other
  deadline by one. Section 2.1 uses this observation to turn a bound
  on the extra days into bounds on density and height. Section 2.2
  uses a list that needs all the extra days for the reverse bounds.
- Theorem 3 on page 5 gives the lower bound for integer deadlines
  in $[m,m+W]$, for all sufficiently large integers $W$ and every
  integer $m \ge W$. Taking $W=m$ gives the lower bound on $J(m)$.
  With $W=\lfloor\sqrt m\rfloor$ the lower bound has the same order even
  though the ratio of the longest to the shortest deadline tends to one.
  Sections 3.8 and 3.9 explain why several nearby scales can contribute
  to the same lower bound.
- Theorem 6 on page 19 gives the construction for the upper bound.
  Section 4.6 describes how to make the choices with finite precision.
- Figures 1–3 illustrate the two windows, the change of slope coordinates
  and the count of missing rows. Figure 4 compares two cyclic words.
- Theorem 8 on page 26 gives a deterministic algorithm for small growth
  shares. Section 5.2 on page 27 distinguishes the two approximation
  targets.

The proofs are written arguments. The construction in Section 4 is
specified mathematically. No computation, data file or external certificate
is required to establish the bounds.

## Building the PDF

Use a TeX installation with pdfLaTeX, Latin Modern, the AMS packages,
geometry, microtype, PGF/TikZ, caption, hyperref and bookmark. The
drawings and bibliography are part of the source. From the directory
containing this guide, run

```sh
cd article
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode pinwheel-density.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode pinwheel-density.tex
```

The second pass resolves the cross-references. The result is
`article/pinwheel-density.pdf`. The supplied PDF was built with TeX Live 2023
from the sources in `article/`.
The layout may vary with the TeX installation.

To check the supplied files with GNU Coreutils, run
`sha256sum --check SHA256SUMS` from the directory containing this guide.

## Author copy

The author’s PDF adds an availability note to [arXiv v1](https://arxiv.org/abs/2612.50834v1).
To reproduce the submitted source tree in a fresh copy, replace
`article/consequences.tex` with [the submitted file](submitted/consequences.tex).
All other files under `article/` match the submission.

## Use of AI tools

ChatGPT and Codex were used to develop and review the mathematical
arguments, check the references and prepare this manuscript.

## License

The article, its LaTeX sources and this guide are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [license and font notices](LICENSE.md) for details.
