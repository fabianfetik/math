# Common subset sums at the critical thresholds for Ewens permutations

[Fabian Fetik](https://orcid.org/0009-0002-2527-5396) · Preprint · Version 1 · 18 December 2026

The DOI for this version is <https://doi.org/10.5281/zenodo.25364635>.

Open `ewens-common-sums-v1.pdf` to read the paper. Theorem 1 gives
the threshold for unbounded common subset sums in independent Poisson
lists. Corollary 2 gives the corresponding thresholds for invariable
generation by Ewens permutations. The proofs use no computational
certificates or external data.

## Source files

The [LaTeX source](source/ewens-common-sums.tex) contains the bibliography
and all the mathematics needed to typeset the article. The
[Markdown version](source/ewens-common-sums.md) uses dollar delimiters
for mathematics.

## Rebuild the PDF

Use pdfLaTeX with Latin Modern (`lmodern`), the AMS packages,
`geometry`, `microtype`, `hyperref` and `bookmark`. The supplied PDF
was built with pdfTeX 1.40.25 (TeX Live 2023/Debian). From the
extracted directory, run both passes to resolve the references.

```sh
cd source
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode ewens-common-sums.tex
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode ewens-common-sums.tex
```

The result is `source/ewens-common-sums.pdf`. Different TeX or font
versions may change page breaks or file hashes.

## Integrity and reuse

`SHA256SUMS` lists every other file in the archive. From the extracted
directory, run `sha256sum -c SHA256SUMS` on systems with GNU Coreutils
or `shasum -a 256 -c SHA256SUMS` with Perl's shasum.

The article and documentation are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [license and font notices](LICENSE.md) for details.
