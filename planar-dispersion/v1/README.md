# Planar dispersion and sections of the golden lattice

Fabian Fetik · Preprint · Version 1

Publication date: 1 January 2027

Version DOI: [10.5281/zenodo.25872371](https://doi.org/10.5281/zenodo.25872371)

[Read the paper](article/planar-dispersion-v1.pdf) or open the
[LaTeX source](article/main.tex) or [Markdown source](planar-dispersion.md).

Section 5.4 gives the order of the difference between the limiting
constant and the normalized minimum dispersion. Section 8.5 proves
the sharp upper coefficient and the comparison with lattice sections
of the same size. Sections 9–11 describe near-optimal point sets.

## Build the paper

The PDF uses pdfLaTeX. The four vector figures and the
[font license information](article/font-licenses.tex) are included.
The build was tested with TeX Live 2025, using the packages available
on 3 August 2025. From the directory containing this file, run

```sh
cd article
pdflatex -no-shell-escape -interaction=batchmode -recorder -no-parse-first-line -file-line-error -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=batchmode -recorder -no-parse-first-line -file-line-error -halt-on-error main.tex
```

The second pass resolves the references. The result is a 53-page
file named `main.pdf`. The editable drawings in SVG format are
[the lattice section](figures/section.svg), [the two sweeps](figures/sweeps.svg),
[the corner rectangles](figures/corner.svg) and [the two chains](figures/paths.svg).
The LaTeX build uses the corresponding PDFs in the article directory.

## Check the files

From the directory containing this file, run the following command
with GNU Coreutils to compare the supplied files with the [manifest](SHA256SUMS).

```sh
sha256sum -c SHA256SUMS
```

The proofs are in the article. The command checks file integrity only.

See the [license](LICENSE.md) and [font notices](THIRD-PARTY-NOTICES.md).
