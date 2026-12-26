# A Machine-Verified Sufficient Criterion for Strict Convexity of the General n-Component NRTL Gibbs Energy of Mixing, with a Kernel-Verified Closed-Form Criterion in Tabulated Parameters

A machine-verified sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy of mixing. A closed-form $O(n^2)$ criterion, explicit in tabulated parameters, rules out phase splits for any $n\ge1$. Lean 4.36.0 proves the full general-$n$ bridge from the explicit column oscillations $(d,b)$ to `NRTLConvexityBound` and, under $2(1+d)b<1$, strict convexity, no finite phase split, and no interior common tangent, with no symmetry assumption. Exported theorems: `PhaseEqThermo.nrtl_bound_of_column_oscillation`, `PhaseEqThermo.nrtl_no_phase_split_of_column_oscillation`, and `PhaseEqThermo.nrtl_no_common_tangent_of_column_oscillation`; only the standard three axioms are used. The Lean suite spans 33 modules and 3,917 lines (209 audited public theorems; 218 theorem and lemma declarations including 9 private helpers), built natively on `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` with zero `sorry` and only the standard three axioms. Two 160-bit interval tables containing six independent certificates remain numerical evidence outside Lean.

- **Domain (chemlib):** `Thermodynamics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/PhaseEqNRTL/`](../../lean/FormalChemResearch/PhaseEqNRTL/) ([`Main.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Main.lean), [`Audit.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The criterion is sufficient and not necessary; a kernel-checked ternary three-liquid witness shows it does not reach every strictly convex case. The Lean suite has 33 modules and 3,917 lines: 218 theorem and lemma declarations, of which 209 public theorems are audited by `#print axioms` (all within the standard three axioms) and 9 are private helper lemmas. The modules are built natively on `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` with zero `sorry`, zero `native_decide` and zero custom axioms. Two $160$-bit interval tables containing six independent certificates remain outside Lean.

## Verify

```bash
lake build FormalChemResearch.PhaseEqNRTL.Main FormalChemResearch.PhaseEqNRTL.Audit
python3 -B scripts/verify.py phase-eq-nrtl --in-tree-only
```

## Contents

- `paper/` — 17-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (`main.pdf`, 17 pages)

- p. 1 Abstract; p. 2 Introduction; pp. 3–4 Thermodynamic setting and exact NRTL structure.
- p. 6 Theorem 3.4 (strict convexity criterion); p. 7 Symmetric calibration; p. 8 Exact tightness as alpha -> 0; p. 9 Figure 1; p. 10 Figure 2.
- p. 9 Ternary three-liquid equilibrium; p. 11 Table 1; p. 11 Companion formalisation suite; p. 13 Table 2.
- p. 12 Verification architecture; p. 13 Related work; p. 14 Conclusion and data availability; p. 16 Appendix: Formal verification and declaration correspondence (Table 3).
- `evidence/` — two certificate JSON files under `evidence/certificates/` (`regular_llle_analysis.json`, `nrtl_llle_cert.json`); superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/FormalChemResearch/PhaseEqNRTL/`](../../lean/FormalChemResearch/PhaseEqNRTL/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
