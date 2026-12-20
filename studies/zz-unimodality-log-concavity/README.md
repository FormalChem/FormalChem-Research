# Unbounded Failure of Log-Concavity for Clar Cover Polynomials of Benzenoid Systems, with an Unconditional Kernel-Verified Proof of Catacondensed Unimodality

Unbounded failure of log-concavity for Clar cover polynomials of benzenoid systems, with an unconditional kernel-verified proof of catacondensed unimodality. Log-concavity fails without bound on an explicit comb family, alongside unconditional weak unimodality for every catacondensed benzenoid system.

- **Domain (chemlib):** `OrganicAndInorganic`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/ZZUnimodality/`](../../lean/Conjectures/ZZUnimodality/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

`catacondensed_zzPoly_unimodal_unconditional` has zero size cap and zero hypotheses, discharging both the 18-panel / 9,727-cell certificate and `LVZGeneralTheorem56`. Unimodality for general pericondensed benzenoid systems remains open.

## Verify

```bash
lake build Conjectures.ZZUnimodality.Main Conjectures.ZZUnimodality.UnconditionalCatacondensed.Main
```

## Contents

- `paper/` — 15-page manuscript source, bibliography and compiled `main.pdf`.

## See also

Lean sources: [`lean/Conjectures/ZZUnimodality/`](../../lean/Conjectures/ZZUnimodality/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
