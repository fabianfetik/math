# Sharp return gaps for intervals in matroid schedules

[Fabian Fetik](https://orcid.org/0009-0002-2527-5396) · Preprint · Version 1 · 18 December 2026

The DOI for this version is <https://doi.org/10.5281/zenodo.25366188>.

Open `interval-schedules-v1.pdf` to read the paper. Theorem 1 on page 2
gives the sharp uniform gap coefficient and shows why exact frequencies
can force a quadratic period. The proof includes all the formulas
needed to reproduce the table on page 6.

## Check the four rows

In the extracted directory, run the following command with Python 3.8
or later. The script uses only the standard library and takes no inputs.
It was tested with CPython 3.12.3.

```sh
python3 check_table.py
```

The [script](check_table.py) uses integer arithmetic to choose the
rotation length, evaluate the 44 products in Section 3.3 and check
the separate bounds for three and four missed days. It compares all
six columns with the rows transcribed from the paper. A mismatch
stops the program with an error. On success it prints

```text
9 68 17711 128 125 128
11 178 46368 336 335 336
13 466 121393 882 885 885
15 1220 317811 2310 2325 2325
OK (4 rows, 44 products)
```

This checks the finite arithmetic. The spacing estimates, the lower
bounds and the extension to general matroids are proved in the article.

## Rebuild the PDF

The [LaTeX source](source/interval-schedules.tex) includes the
bibliography. Use pdfLaTeX with Latin Modern, the AMS packages,
`geometry`, `microtype`, `booktabs`, `hyperref` and `bookmark`.
The supplied PDF was built with pdfTeX 1.40.25 (TeX Live 2023/Debian).
From the extracted directory, run both passes to resolve the references.

```sh
cd source
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode interval-schedules.tex
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode interval-schedules.tex
```

The result is `source/interval-schedules.pdf`. Different TeX or font
versions may change page breaks or file hashes. The [Markdown
version](source/interval-schedules.md) uses dollar delimiters for math.

## Integrity and reuse

`SHA256SUMS` covers every other file in the archive. From the extracted
directory, run `sha256sum -c SHA256SUMS` with GNU Coreutils or
`shasum -a 256 -c SHA256SUMS` with Perl's shasum.

The article and documentation are available under CC BY 4.0 and
the Python script under the MIT License. See the [license and font
notices](LICENSE.md) for details.
