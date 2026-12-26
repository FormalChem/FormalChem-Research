# Unbounded Failure of Log-Concavity for Clar Cover Polynomials of Benzenoid Systems, with an Unconditional Kernel-Verified Proof of Catacondensed Unimodality

Unbounded failure of log-concavity for Clar cover polynomials of benzenoid systems, with an unconditional kernel-verified proof of catacondensed unimodality. Log-concavity fails without bound on an explicit comb family, alongside unconditional weak unimodality for every catacondensed benzenoid system.

- **Domain (chemlib):** `OrganicAndInorganic`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/ZZUnimodality/`](../../lean/FormalChemResearch/ZZUnimodality/) (entry points [`Main.lean`](../../lean/FormalChemResearch/ZZUnimodality/Main.lean) and [`Audit.lean`](../../lean/FormalChemResearch/ZZUnimodality/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

`catacondensed_zzPoly_unimodal_unconditional` has zero size cap and zero hypotheses, discharging both the 18-panel / 9,727-cell certificate and `LVZGeneralTheorem56`. Unimodality for general pericondensed benzenoid systems remains open.

Zhang–Zhang (2000) proved strict right-half decrease for all hexagonal systems; this paper gives a Lean 4 block-graph reproof of the nonincreasing catacondensed case. Sellitto (2026) disproved the Li–Liu–Wang log-concavity conjecture with a single system, $C_{52}$. The new comb family rules out any uniform log-concavity constant.

The native v4 library under `lean/FormalChemResearch/ZZUnimodality/` comprises **130 modules, 16,047 lines, and 718 theorem/lemma declarations** on Lean 4.36.0, Mathlib v4.36.0, `chemlib@v0.29.0`, and `FormalChem@v0.6.3` (root 31 modules / 3,134 lines; `Analysis/` 13 / 3,686; `Blocks/` 6 / 2,210; `Certificates/` 71 / 4,942; `Examples/` 9 / 2,075). `Audit.lean` records **615 audited public declarations** (23 axiom-free, 592 using only `{propext, Classical.choice, Quot.sound}`).

## Verify

```bash
lake build FormalChemResearch.ZZUnimodality.Main FormalChemResearch.ZZUnimodality.Audit
python3 -B scripts/verify.py zz-unimodality-log-concavity --in-tree-only
```

## Contents

- `paper/` — 22-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (22-page PDF)

| Content | Page |
|---|---|
| Abstract; Section 1 (introduction and headline results); Table 1 | 1–3 |
| Section 2 (lattice model and ZZ polynomial) | 3–5 |
| Section 3 (block-graph identity and right-half antitonicity) | 5–7 |
| Section 4 (unconditional catacondensed unimodality) | 7–11 |
| Section 5 (comb family and unbounded log-concavity failure); Figure 1 | 11–14 |
| Section 6 (pericondensed family and posets) | 14–16 |
| Section 7 (formal verification and trust boundary); Figure 2 | 16–18 |
| Appendix A and Table 3 (declaration index) | 18–20 |
| Table 2 (theorem-to-declaration map) | 21 |
| References | 20–22 |

## See also

- Lean sources: [`lean/FormalChemResearch/ZZUnimodality/`](../../lean/FormalChemResearch/ZZUnimodality/)
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
