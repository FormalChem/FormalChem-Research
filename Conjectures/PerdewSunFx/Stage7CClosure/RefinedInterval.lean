import Stage7CClosure.RefinedYukawa
import Stage7CClosure.LocalFloor
import Stage7CClosure.RefinedGrid
import Stage7CClosure.InteriorLeaves

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

/-- The outer time interval controls the reusable Gram coefficients.
All radial and decay factors use the inner rectangle. -/
structure StripAt (g : ℕ) (t : ℝ) : Prop where
  valid : ∃ l r, amplitudesOK l r g = true ∧ 0 < val l ∧ val l < t ∧ t ≤ val r

theorem refined_kernel {g a b c : ℕ} {t u : ℝ} (h : StripAt g t)
    (ha : 0 < val a) (ht : val a < t) (ht' : t ≤ val b) (hc : 0 < val c) (hu : val c ≤ u) :
    complexOffDiagKernel certificate 1 t u ≤ val (refinedCost g a b c) := by
  obtain ⟨l,r,hg,hl,hlt,htr⟩ := h.valid
  have he := gaussian_up hg hl hlt htr ha ht ht' hu
  have hy := yukawa_up ha ht ht' hc hu
  refine le_trans ?_ ((he.add hy).div (exact_lo a) ha).2
  rw [complexOffDiagKernel, ← inv_mul_eq_div, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add
    (Finset.sum_le_sum fun i _ => block_le (certificate.E i) _ (absE t u) ha ht
      (fun _ _ => le_rfl))
    (Finset.sum_le_sum fun i _ => block_le (certificate.Y i) _ (absY t u) ha ht
      (fun _ _ => le_rfl))

theorem refined_sound {g a b c d h q : ℕ} (hi : refined g a b c d h q = true)
    {t u : ℝ} (hg : StripAt g t) (ha : 0 < val a) (ht : val a < t) (ht' : t ≤ val b)
    (hu : val c < u) (hu' : u ≤ val d) (hh : val h ≤ profile u) :
    u * complexResidual certificate spec.alpha profile t u ≤ -val q := by
  simp only [refined, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨hv,hac⟩,had⟩,hbc⟩,hbd⟩ := hi
  have hc : 0 < val c := by
    have hn : c ≠ 0 := by intro h; subst c; simp [lowMul] at hv
    exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) dpos
  have hp := hc.trans hu
  have hK := refined_kernel hg ha ht ht' hc hu.le
  have h0 := bilinear ha ht ht' hu hu' (corner_sound hac) (corner_sound had)
    (corner_sound hbc) (corner_sound hbd)
  have hd : 0 ≤ (spec.alpha : ℝ) := damp_eq ▸ nn damp
  have hl := sub_le_sub (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ht.le) hd)
  have hm := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ))
    (mul_le_mul_of_nonneg_left hl hp.le)) (pow_nonneg (ha.trans ht).le 3)
  have hh' := mul_nonneg (pow_nonneg (ha.trans ht).le 6) (profile_nonneg (t*u))
  rw [complexResidual, mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  have he (x y : ℝ) :
      u * (2 * t^3 * (1 / (2 * u) + x - y / 2 * (1+t))) =
      t^3 * (1 + u * (2*x - y * (1+t))) := by field_simp; ring
  rw [he]
  linarith only [h0, hh, hm, hh']

theorem time_sound {g a b c d h q : ℕ} {xs : List ℕ} (hi : timeCheck g a b c d h q xs = true)
    {t u : ℝ} (hg : StripAt g t) (ht : val a < t) (ht' : t ≤ val b)
    (hu : val c < u) (hu' : u ≤ val d) (hh : val h ≤ profile u) :
    u * complexResidual certificate spec.alpha profile t u ≤ -val q := by
  induction xs generalizing a with
  | nil =>
    rw [timeCheck,beq_iff_eq] at hi
    subst a
    exact False.elim (ht.not_ge ht')
  | cons x xs ih =>
    simp only [timeCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
    rcases le_or_gt t (val (x*2^309)) with hx | hx
    · exact refined_sound hi.1.2 hg (div_pos (Nat.cast_pos.mpr hi.1.1) dpos) ht hx hu hu' hh
    · exact ih hi.2 hx

theorem price_val {lo hi word : ℕ} (hw : localPrice lo hi word = true) {u : ℝ}
    (hu : val (radial lo) < u) (hu' : u ≤ val (radial hi)) :
    val (limb word 120 0 * 2^232) ≤ profile u := by
  rw [← pos_eq] at hu hu'
  refine le_trans (le_of_eq ?_) (local_price_sound hw hu hu')
  norm_num [val,D]
  ring

theorem grid_sound {g a b lo hi q : ℕ} {ps : Pieces} (hi' : gridCheck g a b lo hi q ps = true)
    {t u : ℝ} (hg : StripAt g t) (ht : val a < t) (ht' : t ≤ val b)
    (hu : val (radial lo) < u) (hu' : u ≤ val (radial hi)) :
    u * complexResidual certificate spec.alpha profile t u ≤ -val q := by
  induction ps generalizing lo with
  | nil =>
    rw [gridCheck,beq_iff_eq] at hi'
    subst lo
    exact False.elim (hu.not_ge hu')
  | cons p ps ih =>
    obtain ⟨v,w,xs⟩ := p
    simp only [gridCheck,Bool.and_eq_true] at hi'
    rcases le_or_gt u (val (radial v)) with hx | hx
    · exact time_sound hi'.1.2 hg ht ht' hu hx (price_val hi'.1.1 hu hx)
    · exact ih hi'.2 hx

end Stage7C.Dyad
