module

public import FormalChemResearch.MullerQ2Atomic.Orbitals

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

def decay (a : ℝ) := (2*a-1)/(1-a)
def coeff (a : ℝ) := 5*(1-a)*(80*a)^(a/(1-a))
def gain : ℝ := (112/6561)^2/24

theorem gain_values : gain/2 = 784/129140163 ∧ 3*gain/4 = 392/43046721 := by
  norm_num [gain]

theorem young_minimum {a Z ε : ℝ} (ha : 1/2 < a) (hb : a < 1) (hz : 0 < Z)
    (he : 0 ≤ ε) :
    -(coeff a / Z ^ decay a) ≤ Z^2*ε/16 - 5*Z*ε^a := by
  have ap : 0 < a := by linarith
  have bp : 0 < 1-a := by linarith
  let b := 80*a/Z
  have pos : 0 < b := by unfold b; positivity
  have h := Real.geom_mean_le_arith_mean2_weighted ap.le bp.le
    (div_nonneg he pos.le) (Real.rpow_nonneg pos.le (a/(1-a))) (by ring)
  rw [← Real.rpow_mul pos.le, div_mul_cancel₀ _ bp.ne',
    ← Real.mul_rpow (div_nonneg he pos.le) pos.le, div_mul_cancel₀ _ pos.ne'] at h
  have first : 5*Z*(a*(ε/b)) = Z^2*ε/16 := by
    unfold b
    field_simp
    ring
  have second : 5*Z*((1-a)*b^(a/(1-a))) = coeff a / Z ^ decay a := by
    have e : decay a = a/(1-a)-1 := by
      unfold decay
      field_simp
      ring
    unfold b coeff
    rw [Real.div_rpow (by positivity) hz.le, e, Real.rpow_sub_one hz.ne', div_div_eq_mul_div]
    ring
  have k := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 5*Z)
  rw [mul_add,first,second] at k
  linarith

def cutoff (a : ℝ) : ℕ :=
  if a = 1 then 57397 else ⌈max 57397 ((4*coeff a/gain) ^ (decay a)⁻¹)⌉₊

theorem cutoff_base {a Z : ℝ} (h : (cutoff a : ℝ) ≤ Z) : 57397 ≤ Z := by
  unfold cutoff at h
  split at h
  · norm_num at h
    exact h
  · exact (le_max_left _ _).trans ((Nat.le_ceil _).trans h)

theorem threshold_loss {a Z : ℝ} (ha : 1/2 < a) (hb : a < 1) (h : (cutoff a : ℝ) ≤ Z) :
    coeff a / Z ^ decay a ≤ gain/4 := by
  have hz : 0 < Z := by linarith [cutoff_base h]
  have hp : 0 < decay a := div_pos (by linarith) (by linarith)
  have ap : 0 < a := by linarith
  have bp : 0 < 1-a := by linarith
  have hg : 0 < gain := by norm_num [gain]
  have hc : 0 ≤ 4*coeff a/gain := by unfold coeff; positivity
  rw [cutoff,ite_eq_right hb.ne] at h
  have x : (4*coeff a/gain) ^ (decay a)⁻¹ ≤ Z :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans h)
  have y := Real.rpow_le_rpow (Real.rpow_nonneg hc _) x hp.le
  rw [Real.rpow_inv_rpow hc hp.ne', div_le_iff₀ hg] at y
  rw [div_le_iff₀ (by positivity : 0 < Z ^ decay a)]
  linarith

end FormalChemResearch.MullerQ2Atomic
