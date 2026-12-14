# The Mean Radical Excess along Lucas Norm Lines and the Lucas–Wieferich Weight

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25205155.svg)](https://doi.org/10.5281/zenodo.25205155)

Manuscript, figure code and Lean development for the article of the same title.
Author: Julien Tournier (Independent Researcher, France), ORCID [0009-0004-6298-7303](https://orcid.org/0009-0004-6298-7303).

The compiled manuscript is `paper/main.pdf` (18 pages). Archived on Zenodo, concept DOI [10.5281/zenodo.25205155](https://doi.org/10.5281/zenodo.25205155), which always resolves to the latest version. The working notes from which it is assembled (FA17, FA26, FA28) are in the atlas repository https://github.com/subwheat/atlas-nogo.

## Contents

| Path | Role |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | manuscript (pdfLaTeX, class `article`) |
| `paper/figures/fig1.pdf` | Figure 1 |
| `code/delta_n.c`, `code/make_figure.py` | code of Figure 1 |
| `lean/` | Lean 4 + Mathlib development; Lemma 5.7 is certified as stated, for real X (`Atlas.RealX57.lemma_5_7`), from the integer statement `Atlas.Paper57.uniform` |
| `.github/workflows/lean-proof.yml` | builds `lean/`, checks transitive axioms, requires the rejection of a deliberately added axiom, replays the proofs with `lake check --json` |
| `SHA256SUMS.txt` | checksums of the files above |

The folder `lean/` is copied without change from the atlas repository (main branch, merge commit `43c1f9f`). Apart from `RealX57.lean`, `CheckRealX57.lean` and the import line in `AtlasLean.lean`, its `.lean` files are identical to those of revision `94a51d4e6dd316ec60e7010ed499ff5515cdcb2f`, on which a local `lake check --paranoid` was accepted (it does not cover `RealX57.lean`; see Appendix B of the manuscript). What Lean certifies and what stays outside Lean is stated in Section 5.5 of the manuscript.

## Reproduction

Figure 1 (C compiler, Python 3 with NumPy, mpmath and Matplotlib):

```bash
cc -O2 -o code/delta_n code/delta_n.c -lm
python3 code/make_figure.py paper/figures/fig1.pdf
```

Lean (toolchain named in `lean/lean-toolchain`):

```bash
cd lean
lake build                     # compiles about 7 400 Mathlib modules if no cache is available
lake env lean Check57.lean     # signatures and axioms: propext, Classical.choice, Quot.sound only
lake env lean CheckRealX57.lean  # same, for the statement with real X
lake check --json              # sandboxed kernel replay (Linux, bubblewrap)
```

Manuscript: `cd paper && pdflatex main.tex` (three times).

## Changes

- 1.0.2: Lemma 5.7 written with explicit quantifiers and certified in Lean for real X; related work added (Zeng, Erdős–Murty, Granville–Soundararajan, Bolvardizadeh).
- 1.0.1: Zenodo DOI added.

## Use of AI

This work was carried out with several AI systems used as drafting and checking tools; Appendix A of the manuscript states who drafted and who checked each part. No part of the text has yet been reviewed by a specialist of the field.

## Licence

Manuscript and figures: CC BY 4.0. Code and Lean files: MIT. See `LICENSE`.
