module

public import FormalChemResearch.PerdewSunFx.Sub120.Wedge

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxHeartbeats 1200000

/-- Test the quadratic at the boundary closest to its minimum. -/
@[expose] def tangent (p q : ℕ) (z : ℤ) (u v : ℕ) (high : Bool) : Bool :=
  0 < u && 0 < v &&
  (if high then q*u^6 ≤ p*v^6 else p*v^6 ≤ q*u^6) &&
  z * u^3 * v^3 ≤ ((p*v^6 + q*u^6 : ℕ) : ℤ)

@[expose] def ratioOK (s : Wedge) (i j h : ℕ) (z : ℤ) (p q : ℕ) : Bool :=
  z ≤ 0 || z^2 ≤ ((4*p*q:ℕ):ℤ) || tangent p q z s.u s.v true ||
  tangent p q z (j+h) i true || tangent p q z s.l s.m false || tangent p q z j (i+h) false

private theorem tangent_sound {p q u v : ℕ} {z : ℤ} {high : Bool}
    (ok : tangent p q z u v high = true) {r : ℝ} (hr : 0 < r)
    (h : if high then r*v ≤ u else u ≤ r*v) :
    (z:ℝ) ≤ p/r^3 + q*r^3 := by
  simp only [tangent,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hu,hv⟩,hc⟩,hz⟩ := ok
  have hp : (0:ℝ) < u := by positivity
  have hq : (0:ℝ) < v := by positivity
  let t : ℝ := u/v
  have ht : 0 < t := by unfold t; positivity
  have hb : (z:ℝ)*u^3*v^3 ≤ p*(v:ℝ)^6 + q*(u:ℝ)^6 := by exact_mod_cast hz
  have he : (z:ℝ) ≤ p/t^3 + q*t^3 := by
    unfold t
    field_simp
    linarith only [hb]
  have hm : 0 ≤ (t^3-r^3) * (p-q*t^3*r^3:ℝ) := by
    cases high
    · have h₁ : t ≤ r := (div_le_iff₀ hq).mpr h
      have h₂ : (p:ℝ) ≤ q*t^6 := by
        unfold t
        rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
        simp at hc
        exact_mod_cast hc
      have h₃ := pow_le_pow_left₀ ht.le h₁ 3
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₃)
      linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ q*t^3 by positivity)]
    · have h₁ : r ≤ t := (le_div_iff₀ hq).mpr h
      have h₂ : q*t^6 ≤ (p:ℝ) := by
        unfold t
        rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
        simp at hc
        exact_mod_cast hc
      have h₃ := pow_le_pow_left₀ hr.le h₁ 3
      apply mul_nonneg (sub_nonneg.mpr h₃)
      linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ q*t^3 by positivity)]
  refine he.trans ?_
  field_simp
  linarith only [hm]

structure RatioRange (s : Wedge) (i j h : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  lower : s.l ≤ r*s.m
  upper : r*s.v ≤ s.u
  bottom : j ≤ r*↑(i+h:ℕ)
  top : r*i ≤ ↑(j+h:ℕ)

theorem ratio_sound {s : Wedge} {i j h p q : ℕ} {z : ℤ} {r : ℝ}
    (hr : RatioRange s i j h r) (ok : ratioOK s i j h z p q = true) :
    (z:ℝ) ≤ p/r^3 + q*r^3 := by
  have hp := hr.pos
  simp only [ratioOK,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((((neg|am)|a)|b)|c)|d
  · exact (show (z:ℝ) ≤ 0 by exact_mod_cast neg).trans (by positivity)
  · have h₁ : (z:ℝ)^2 ≤ 4*(p:ℝ)*q := by exact_mod_cast am
    have h₂ : p/r^3 * (q*r^3) = (p:ℝ)*q := by field_simp
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [h₁,h₂,sq_nonneg (p/r^3-q*r^3)]
  · exact tangent_sound a hp hr.upper
  · exact tangent_sound b hp hr.top
  · exact tangent_sound c hp hr.lower
  · exact tangent_sound d hp hr.bottom

end FormalChemResearch.PerdewSunFx.Sub120
