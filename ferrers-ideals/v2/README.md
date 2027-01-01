# Normality and defining equations of three-dimensional Ferrers ideals

Fabian Fetik · Preprint · Version 2

Publication date: 1 January 2027

Version DOI: [10.5281/zenodo.25878367](https://doi.org/10.5281/zenodo.25878367)

Open `ferrers-ideals-v2.pdf` to read the paper. Theorem 1 gives the sharp
bound on the shortest side that guarantees normality of both rings.
Theorem 2 shows that even with three layers, the defining equations
can require binomials of arbitrarily high degree. The proofs use no
external data or computational certificates.

Version 2 credits [Lin and Shen](https://doi.org/10.1007/s10801-023-01217-7)
for showing that the degrees of minimal
binomial generators of the special fiber ideal are unbounded. Section 4
now compares their examples with our three-layer construction. The
theorem statements and proofs are unchanged.

## Sources and figures

The [LaTeX source](source/ferrers-ideals.tex) includes the bibliography.
It loads the [TikZ drawings](source/ferrers-figures.tex) and
[font notices](source/font-licenses.tex). The [Markdown source](source/manuscript.md)
uses dollar signs for mathematics and links to the SVG versions of
[Figure 1](source/figures/cycle-closures.svg) and
[Figure 2](source/figures/equality-cycles.svg).

## Rebuild the PDF

Use pdfLaTeX with Latin Modern, the AMS packages, `geometry`,
`microtype`, TikZ, `caption`, `hyperref` and `bookmark`. The supplied PDF
was built with pdfTeX 1.40.28 in TeX Live 2025 as of 3 August 2025.
Keep the `licenses` directory beside `source`. From the extracted
directory, run both passes to resolve the references.

```sh
cd source
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode ferrers-ideals.tex
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode ferrers-ideals.tex
```

The result is `source/ferrers-ideals.pdf`. Other TeX distributions or
font versions may change the layout or the file hash.

## Integrity and reuse

From the directory containing `SHA256SUMS`, run `sha256sum -c SHA256SUMS`
with GNU Coreutils or `shasum -a 256 -c SHA256SUMS` with Perl's shasum.
The manifest covers every other file in the archive.

The article, sources, illustrations and documentation are available
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [license and font notices](LICENSE.md) for details.
