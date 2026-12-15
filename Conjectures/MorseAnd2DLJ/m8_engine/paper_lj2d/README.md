# ChemRxiv Preprint Source Package: 2D Untruncated $(12,6)$ Lennard--Jones Clusters ($N = 5, 6, 7$)

This directory contains the self-contained LaTeX source package and compiled PDF for the ChemRxiv preprint:

> *Rigorous Global Optimality and Uniqueness of Two-Dimensional Untruncated Lennard--Jones Clusters for $N = 5, 6, 7$ via Exact Spectral Gram Relaxations*

## Contents

- `main.tex` — Publication-ready LaTeX manuscript (`article` class, standard `pdflatex + bibtex` and `tectonic` compatible, vector TikZ figures; author metadata finalized for Keqin Hu / Oasis Era / `hkq@lvzhou.tech` / FormalChem, with only the external Zenodo DOI pending publication).
- `refs.bib` — Verified BibTeX bibliography.
- `main.pdf` — Compiled PDF verified with zero LaTeX errors and zero undefined references/citations.
- `README.md` — Build and verification instructions.

## Before Uploading to ChemRxiv

1. Author, affiliation, contact email, and repository metadata are already finalized in `main.tex` (Keqin Hu, Oasis Era, `hkq@lvzhou.tech`, `https://github.com/FormalChem/FormalChem`). Only the accompanying Zenodo release DOI remains to be inserted into `main.tex` once the external certificate archive is deposited and published.
2. Recompile `main.pdf` after inserting the Zenodo DOI and verify zero errors/warnings.
3. Upload `main.tex` and `refs.bib` (or the compiled `main.pdf`) to ChemRxiv, and deposit the accompanying Zenodo release archive containing all 198 SHA-256-locked certificate files (`N4..N7/level.json`, `N4..N7/localization.json.gz`, and 190 `N4..N7/exclusion/*.json.gz`), `manifest.json`, `master_lj2d_4_7_report.json`, the standalone Python replay code, and the Lean 4.34.1 modules.

## Building `main.pdf`

### Option 1: Standard TeX Live (`pdflatex` + `bibtex`, ChemRxiv server pipeline)

```bash
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

### Option 2: `tectonic`

```bash
OMP_NUM_THREADS=1 tectonic main.tex
```

### Post-Build Verification

```bash
pdfinfo main.pdf
pdftotext main.pdf - | grep -E '\?\?|\[\?\]|Undefined' || echo "ZERO_UNDEFINED_REFS"
```

## Offline Certificate Replay Verification (Zenodo Archive)

The Git repository tracks the Python verifier, Lean 4.34.1 modules, `attempts/Conjectures/MorseAnd2DLJ/lj2d/results_4_7/manifest.json`, and `master_lj2d_4_7_report.json`, but does **not** track the 198 certificate payload files (`40,919,079` bytes).

1. Download the accompanying Zenodo certificate archive and unpack all 198 SHA-256-locked certificate files into `attempts/Conjectures/MorseAnd2DLJ/lj2d/results_4_7/` so that it contains:
   - `N4..N7/level.json` (4 files)
   - `N4..N7/localization.json.gz` (4 files)
   - `N4..N7/exclusion/*.json.gz` (190 files: 1, 6, 41, and 142 files for $N = 4, 5, 6, 7$)
   alongside the Git-tracked `manifest.json`.
2. From the repository root (requiring only the Python 3 standard library; no Clarabel or third-party numerical solvers), run:

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
PYTHONPATH=. python3 -B -S -m attempts.Conjectures.MorseAnd2DLJ.lj2d.verify_lj2d_4_7 --workers 4
```
