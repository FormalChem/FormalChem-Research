import Stage7CClosure.InteriorKernel
import Stage7CClosure.RationalCover

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option exponentiation.threshold 1024

theorem origin_up (b d : ℕ) (hb : 0 < val b) :
    Up (smallScaleSpecBound certificate (val b) (val d)) (originCost b d) := by
  unfold smallScaleSpecBound originCost
  refine Up.add ?_ ?_
  · refine herm_up _ (fun i => val d * s6Pi32 (rateE i)) (fun i => val d * s6Pi32 (rateE i))
      (fun i j => val d * s6Pi32 (min (rateE i) (rateE j * val b^2)))
      rfl ?_ ?_ ?_ (fun i => (exact_up d).mul (pref_up i))
      (fun i => (exact_up d).mul (pref_up i)) (fun i j => (exact_up d).mul (min_pref i j hb))
    · intro i k
      erw [s6HermSmall_some_none, mul_comm _ (s6PolyBound _)]
      rfl
    · intro i k
      erw [s6HermSmall_none_some, mul_comm _ (s6PolyBound _)]
      rfl
    · intro i j k l
      erw [s6HermSmall_some_some, mul_comm _ (s6PolyBound _)]
      rfl
  · refine yuk_up _ rfl ?_ ?_ ?_
    · exact fun i => (y_up i).two.div pi4_lo pi4_pos
    · exact fun j => ((y_up j).mul (exact_up b)).two.div pi4_lo pi4_pos
    · exact fun i j => ((exact_up d).mul ((y_up i).mul ((y_up j).mul
        (exact_up b)).two)).div pi4_lo pi4_pos

theorem origin_kernel (cs : ComplexCertSpec) {b d t u : ℝ}
    (ht : 0 < t) (ht' : t ≤ b) (hb : b ≤ 1) (hu : 0 < u) (hu' : u ≤ d) :
    |t * u * complexOffDiagKernel cs 1 t u| ≤ smallScaleSpecBound cs b d := by
  rw [complexOffDiagKernel, mul_add, Finset.mul_sum, Finset.mul_sum, smallScaleSpecBound]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      s7_block_interval_le (cs.E i) _ _ ht hu (hermiteEntry6_abs_le_small ht ht' hb hu hu'))
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      s7_block_interval_le (cs.Y i) _ _ ht hu (yukawaEntry6_abs_le_small ht ht' hb hu hu'))

theorem origin_sound {b d h q : ℕ} (hc : originCheck b d h q = true)
    {t u : ℝ} (ht : 0 < t) (ht' : t ≤ val b) (hu : 0 < u) (hu' : u ≤ val d)
    (hh : val h ≤ profile u) :
    u * complexResidual certificate spec.alpha profile t u ≤ -val q := by
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hb : val b ≤ 1 := by
    rw [val,div_le_iff₀ dpos,one_mul]; exact_mod_cast hc.1
  have hK := origin_kernel certificate ht ht' hb hu hu'
  have hm := (origin_up b d (ht.trans_le ht')).2
  let K := t * u * complexOffDiagKernel certificate 1 t u
  have hv : Up |K| (originCost b d) := ⟨abs_nonneg _,hK.trans hm⟩
  have ht0 : Up t b := ⟨ht.le,ht'⟩
  have hj := ((exact_up q).add (ht0.two.mul (ht0.add (hv.add hv)))).weaken hc.2
  have hα : (0:ℝ) ≤ spec.alpha := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
  have ha : 0 ≤ (spec.alpha : ℝ)*t^3*(1+t)*u := by positivity
  have h₂ := mul_nonneg (pow_nonneg ht.le 6) (profile_nonneg (t*u))
  have he : u * complexResidual certificate spec.alpha profile t u =
      t^2*(t+(K+K)) - (spec.alpha:ℝ)*t^3*(1+t)*u - profile u - t^6*profile (t*u) := by
    unfold complexResidual K
    field_simp
    ring
  rw [he]
  linarith only [hj.2.trans hh,ha,h₂,mul_le_mul_of_nonneg_left (le_abs_self K) (sq_nonneg t)]

end Stage7C.Dyad
