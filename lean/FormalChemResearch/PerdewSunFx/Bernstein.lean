module

public import FormalChemResearch.PerdewSunFx.Profile
public import FormalChemResearch.PerdewSunFx.Polynomial

public section

namespace FormalChemResearch.PerdewSunFx

open Radial

noncomputable section

@[expose] def quintic (p : Panel) (x : ℝ) : ℝ :=
  (p.c₀ * (1-x)^5 + 5 * p.c₁ * x * (1-x)^4 + 10 * p.c₂ * x^2 * (1-x)^3 +
   10 * p.c₃ * x^3 * (1-x)^2 + 5 * p.c₄ * x^4 * (1-x) + p.c₅ * x^5) / 10^36

theorem quintic_floor (p : Panel) (m : ℝ) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1)
    (a : m ≤ p.c₀) (b : m ≤ p.c₁) (c : m ≤ p.c₂)
    (d : m ≤ p.c₃) (e : m ≤ p.c₄) (f : m ≤ p.c₅) :
    m / 10^36 ≤ quintic p x := by
  have hh := sub_nonneg.mpr hy
  unfold quintic
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    m = m * (1-x)^5 + 5 * m * x * (1-x)^4 + 10 * m * x^2 * (1-x)^3 +
        10 * m * x^3 * (1-x)^2 + 5 * m * x^4 * (1-x) + m * x^5 := by ring
    _ ≤ _ := by gcongr

private def expanded (p : Panel) : List ℚ :=
  let a : ℚ := p.c₀
  let b : ℚ := p.c₁
  let c : ℚ := p.c₂
  let d : ℚ := p.c₃
  let e : ℚ := p.c₄
  let f : ℚ := p.c₅
  [a, 5*(b-a), 10*(a-2*b+c), 10*(d-3*c+3*b-a),
    5*(a-4*b+6*c-4*d+e), f-5*e+10*d-10*c+5*b-a]

theorem quintic_integral (p : Panel) : (∫ x in (0 : ℝ)..1, quintic p x) =
    ((p.c₀ : ℝ) + p.c₁ + p.c₂ + p.c₃ + p.c₄ + p.c₅) / (6 * 10^36) := by
  have eq (x : ℝ) : quintic p x = eval x (expanded p) / 10^36 := by
    simp [expanded, eval, quintic]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_div, ← primitive_sound, eval_one]
  norm_num [expanded, primitive, primitiveAux]
  ring

/-- Sum of segment integrals including knot scaling and the reciprocal
coordinate Jacobian. -/
@[expose] def panelIntegral : ℕ → List Panel → ℝ
  | _, [] => 0
  | l, p :: ps =>
    ((p.right : ℝ) - l) / (9 * 10^9) * (∫ x in (0 : ℝ)..1, quintic p x) +
    panelIntegral p.right ps

theorem accumulation_sound (ps : List Panel) (l a r b : ℕ)
    (h : accumulate l a ps = some (r,b)) :
    panelIntegral l ps + (a : ℝ) / (54 * 10^45) = (b : ℝ) / (54 * 10^45) := by
  induction ps generalizing l a with
  | nil =>
    simp [accumulate] at h
    simp [panelIntegral, h.2]
  | cons p ps ih =>
    rw [accumulate] at h
    split at h
    · rename_i hl
      have h' := ih _ _ h
      rw [panelIntegral, quintic_integral]
      push_cast [Nat.cast_sub hl.le] at h'
      linarith only [h']
    · contradiction

end
end FormalChemResearch.PerdewSunFx
