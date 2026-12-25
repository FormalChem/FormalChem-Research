module

public import Mathlib.Analysis.Real.Pi.Bounds

public section

namespace FormalChemResearch.PerdewSunFx

/-- Reciprocal knot in billionths, then six quintic Bernstein coefficients
in units of 10⁻³⁶. -/
structure Panel where
  right : ℕ
  c₀ : ℕ
  c₁ : ℕ
  c₂ : ℕ
  c₃ : ℕ
  c₄ : ℕ
  c₅ : ℕ

/-- Reject reversed or repeated knots. Accumulate the exact integral numerator
using the common integral 1/6 of all six basis functions. -/
@[expose] def accumulate (left total : ℕ) : List Panel → Option (ℕ × ℕ)
  | [] => some (left, total)
  | p :: ps =>
    if left < p.right then
      let s := p.c₀ + p.c₁ + p.c₂ + p.c₃ + p.c₄ + p.c₅
      accumulate p.right (total + (p.right - left) * s) ps
    else none

@[expose] noncomputable def cost (limit : ℝ) (numerator : ℕ) : ℝ :=
  let α := 2 * limit / 3
  α + 2 * Real.pi * (numerator / (54 * 10^45 : ℝ)) / α^2

end FormalChemResearch.PerdewSunFx
