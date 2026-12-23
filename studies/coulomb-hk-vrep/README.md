# Quantitative Hohenberg-Kohn Inversion for Three-Dimensional Coulomb Systems: An Essential-Spectrum Theory of Pure-State v-Representability

Quantitative Hohenberg-Kohn inversion for three-dimensional Coulomb systems: an essential-spectrum theory of pure-state $v$-representability. The paper develops the response theory, global ensemble $v$-representability on the three-dimensional torus, and a pure-state diffeomorphism for interacting two-electron singlets.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CoulombHKVRep/`](../../lean/Conjectures/CoulombHKVRep/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

A kernel-verified Lean 4 certificate suite (114 public declarations across 9 core modules, standard axioms only) accompanies the analytic continuum PDE development. The continuum PDE pillars are proved in the paper; the representability regimes left open are classified in `evidence/docs/DERIVATION.md` §4.5 and Sections 9--11 of the paper.

## Verify

```bash
lake build Conjectures.CoulombHKVRep.W4_5_3DCoulombCertificates Conjectures.CoulombHKVRep.W4_5_AlgebraicWitnesses Conjectures.CoulombHKVRep.W4_5_BanachFredholmHK Conjectures.CoulombHKVRep.W4_5_BregmanCarlemanOT Conjectures.CoulombHKVRep.W4_5_SpectralBandAndBlowup Conjectures.CoulombHKVRep.W4_5_Stage3GlobalAndOpenR3 Conjectures.CoulombHKVRep.W4_5_Stage4InteractingGlobal Conjectures.CoulombHKVRep.W4_5_Stage5InteractingPureVsEnsemble Conjectures.CoulombHKVRep.W4_5_Stage6OpenR3GlobalVRep Conjectures.CoulombHKVRep.W4_5_Stage7UnconditionalCarlemanAndOpenVRep
```

## Contents

- `paper/` — 58-page manuscript source, figures and compiled `main.pdf`.
- `evidence/` — derivation notes, handoff specification, numerical scripts and logs, and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/CoulombHKVRep/`](../../lean/Conjectures/CoulombHKVRep/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
