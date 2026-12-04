# Paper

| File | Contents |
|---|---|
| `entropy-defect-blowup-AST.tex` / `.pdf` | Main paper: *An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn* |
| `supplement-theorem-B.tex` / `.pdf` | Supplementary note: *a k-uniform Rödl–Schacht theorem (not formally verified)* (Theorems B, B′ and a second, qualitative proof of Theorem C; formerly Appendix A of the main paper; the main results do not depend on it) |
| `refs.bib` | Bibliography shared by both documents |
| `Makefile` | Build targets (below) |
| `LICENSE` | CC BY 4.0 |

## Building

Requirements: a TeX Live installation (tested with TeX Live 2025, pdfTeX 1.40.28,
latexmk 4.87) providing `pdflatex`, `bibtex`, `latexmk` and the packages
`amsart` (amscls), `lmodern`, `geometry`, `microtype`, `enumitem`, `booktabs`,
`xcolor`, `hyperref` and `url`. On Debian/Ubuntu, `texlive-latex-extra`,
`texlive-fonts-recommended` and `latexmk` suffice.

From this directory:

```sh
make              # builds entropy-defect-blowup-AST.pdf and supplement-theorem-B.pdf
make paper        # main paper only
make supplement   # supplementary note only
make clean        # remove auxiliary files (keeps PDFs and .bbl files)
make distclean    # also remove PDFs and .bbl files
make computations # regenerate and check all numerical tables/claims (../computations)
```

Each PDF is built with

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error entropy-defect-blowup-AST.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error supplement-theorem-B.tex
```

The build is clean: no errors, no undefined references or citations, and no
overfull or underfull boxes.

## Computations

Every numerical table and computational claim in the main paper is regenerated
by a script in `../computations/`; see `../computations/README.md`. `make computations`
runs all eight scripts, including `table2_v2.py` (Table 2, both parts of Theorem D),
`barrier_constants.py` (Section 7) and `r3_exponent_comparison.py` (the r = 3 comparison
with Conlon–Fox–Sudakov in Section 1.2).

## Citation check (2 December 2026)

All entries of `refs.bib` were checked against primary metadata sources:
Crossref (`api.crossref.org/works/<doi>` and bibliographic queries), `doi.org`
resolution, and arXiv abstract pages (`arxiv.org/abs/<id>`). DOIs were added
for every entry that has one; arXiv preprints link to their abstract pages.
