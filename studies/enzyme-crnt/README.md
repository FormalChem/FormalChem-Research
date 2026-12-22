# Machine-Checked Resolutions of Two Open Conjectures in Enzymatic Chemical Reaction Network Theory

Machine-checked resolutions of two open conjectures in enzymatic chemical reaction network theory: arbitrary-length transformation cycles (Joshi-Nguyen Conjecture 9.1) and the unconstrained 16-parameter dual futile cycle (Vassena Conjecture 3.1).

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/EnzymeCRNT/`](../../lean/Conjectures/EnzymeCRNT/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Joshi-Nguyen Conjecture 9.1 is proved for every cycle length and enzyme assignment; Vassena Conjecture 3.1 is proved across the full 16-parameter positive orthant with mass-action constraints removed. All top-level theorems depend on the standard three axioms only.

## Verify

```bash
lake build Conjectures.EnzymeCRNT.JoshiNguyenConj91Full Conjectures.EnzymeCRNT.VassenaConj31
```

## Contents

- `paper/` — 13-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — derivation notes, source records and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/EnzymeCRNT/`](../../lean/Conjectures/EnzymeCRNT/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
