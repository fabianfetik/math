# Local feasibility in Polyamorous Scheduling

Fabian Fetik · Version 1 (v1)  
Publication date 2026-12-31  
[arXiv:2612.51152v1](https://arxiv.org/abs/2612.51152v1) · [DOI 10.48550/arXiv.2612.51152](https://doi.org/10.48550/arXiv.2612.51152)

The [author’s PDF](article/local-feasibility-v1.pdf) contains the article
on pages 1–15 and the supplement on pages 16–26. The supplement is part
of the same PDF. Its [LaTeX source](source/supplement.tex) is included
by [main.tex](source/main.tex).

## Reproduction

The `source/` directory contains the author’s LaTeX files, figures,
certificates, witnesses and verification programs. Keep the directory
structure intact. To check the files from the root of this archive, run

```sh
sha256sum -c SHA256SUMS
```

The [reproduction guide](source/anc/README.md) explains the seven checks,
their inputs and which arguments are proved in the text. Run the checks
in `source/anc/` with Python 3.10 or later and a C++ compiler supporting
C++17 and C++20. To typeset both parts in one document, run the following
commands from the archive root with TeX Live 2025.

```sh
cd source
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The supplied PDF was built from these sources with TeX Live 2025.

## Author copy

The author’s PDF adds an availability note to [arXiv v1](https://arxiv.org/abs/2612.51152v1).
To reproduce the submitted source tree in a fresh copy, replace
`source/main.tex` with [the submitted file](submitted/main.tex).
All other files under `source/` match the submission.

## Use of AI tools

ChatGPT and Codex were used to develop and review the mathematical arguments, check the references, and prepare the manuscript and the accompanying scripts.

## Licenses

The article, supplement, figures, documentation, data and certificates
are licensed under CC BY 4.0. The Python and C++ programs are licensed
under MIT. See the [license terms](LICENSE.md) and
[third-party notices](THIRD-PARTY-NOTICES.md).
