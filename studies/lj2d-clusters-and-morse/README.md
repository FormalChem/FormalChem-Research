# Rigorous Global Optimality and Uniqueness of Two-Dimensional Untruncated Lennard-Jones Clusters for N = 5, 6, 7 via Exact Spectral Gram Relaxations

Rigorous global optimality and uniqueness of two-dimensional untruncated Lennard-Jones clusters for $N = 5, 6, 7$ via exact spectral Gram relaxations. The Lean layer certifies the abstract soundness and assembly (without per-graph instantiation, and with row-family validity in Lean only for the families listed in the paper's Table 5); an author-run, solver-independent exact-rational replay certifies the 198 SHA-256 locked certificates, whose bodies await public deposit. The 198 certificate bodies are not in this repository, so end-to-end replay requires the pending archive.

- **Domain (chemlib):** `Structure`
- **Verification:** Lean Kernel + Exact-Rational Replay
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Global optimality and uniqueness modulo $\mathrm{E}(2) \times S_N$ for planar untruncated (12,6) clusters at $N = 5, 6, 7$. The priority claim is restricted to those $N$; $N = 4$ is re-proved to keep the inductive lower-bound chain free of external constants.

## Verify

```bash
lake build Conjectures.MorseAnd2DLJ.Main
```

The replay script is distributed at [`../morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py`](../morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py); running it end-to-end additionally requires the 198 certificate bodies, which are not in this repository (pending external deposit).

## Contents

- `paper/` — 18-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (18-page PDF)

| Content | Page |
|---|---|
| Section 1 (introduction and priority statement) | 2–3 |
| Section 2 (problem formulation, Theorem 1, Proposition 2); Figure 1; Tables 1–2 | 3–6 |
| Section 3 (proof architecture and mathematical lemmas); Figure 2 | 5–12 |
| Section 3.1–3.2 (witness, $E_7^*$ symmetry, Lemma 3, Theorem 4; separation and attainment, Lemma 5, Proposition 6) | 5–9 |
| Section 3.3–3.5 (weak-graph census, spectral Gram relaxations, localization); Table 3 | 9–12 |
| Section 4 (formal verification framework and trust boundary); Tables 4–5 | 13–14, 17–18 |
| Section 5 (data and reproducibility); Table 6 | 14, 18 |
| Section 6 (discussion), AI declaration, and References | 14–16 |

## See also

Lean sources: [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/). Certificate manifests and the `m8_engine/` replay engine live in [`../morse8-global-optimality/evidence/`](../morse8-global-optimality/evidence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
