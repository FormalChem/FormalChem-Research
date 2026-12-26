module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Five
noncomputable section

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tangents_tangent {a x c : ℝ} (p : 0 < a) (r : 0 < x)
    (h : ∀ z : ℝ, min a x ≤ z → -2*c ≤ 42/z^8-24/z^5) :
    ljPair a + Curvature.g a*(x-a)-c*(x-a)^2 ≤ ljPair x := by
  let f := fun z : ℝ => ljPair z+c*z^2
  have d (z : ℝ) (hz : 0 < z) : HasDerivAt f (Curvature.g z + 2*c*z) z := by
    convert (Curvature.first hz).add (((hasDerivAt_id' z).pow 2).const_mul c) using 1
    ring
  have mono : MonotoneOn (deriv f) (Set.Ici (min a x)) := by
    have dd (z : ℝ) (hz : min a x ≤ z) :
        HasDerivAt (deriv f) (42/z^8-24/z^5+2*c) z := by
      have pos := (lt_min p r).trans_le hz
      have m : HasDerivAt (fun t => Curvature.g t+2*c*t) (42/z^8-24/z^5+2*c) z := by
        simpa [Pi.add_def] using (Curvature.second pos).add ((hasDerivAt_id' z).const_mul (2*c))
      apply m.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds pos] with t ht using (d t ht).deriv
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun z hz => (dd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (dd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have m : min a x ≤ z := interior_subset hz
      rw [(dd z m).deriv]
      linarith [h z m]
  have e (u v : ℝ) (l : min a x ≤ u) (m : u < v) :
      ∃ z ∈ Set.Ioo u v, deriv f z * (v-u) = f v-f u := by
    have diff : DifferentiableOn ℝ f (Set.Icc u v) :=
      fun t ht => (d t ((lt_min p r).trans_le (l.trans ht.1))).differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,eq⟩ := exists_deriv_eq_slope f m diff.continuousOn (diff.mono Set.Ioo_subset_Icc_self)
    exact ⟨z,hz,(eq_div_iff (sub_pos.mpr m).ne').mp eq⟩
  have b := (d a p).deriv
  rcases lt_trichotomy a x with t|t|t
  · obtain ⟨z,hz,eq⟩ := e a x (min_le_left a x) t
    have w := mono (min_le_left a x) ((min_le_left a x).trans hz.1.le) hz.1.le
    unfold f at eq b w
    linarith only [eq,mul_le_mul_of_nonneg_right (b.ge.trans w) (sub_nonneg.mpr t.le)]
  · simp [t]
  · obtain ⟨z,hz,eq⟩ := e x a (min_le_right _ _) t
    have w := mono ((min_le_right a x).trans hz.1.le) (min_le_left a x) hz.2.le
    unfold f at eq b w
    linarith only [eq,mul_le_mul_of_nonneg_right (w.trans b.le) (sub_nonneg.mpr t.le)]

theorem outer {x d : ℝ} (lo : 268/100 ≤ x) (hd : 0 ≤ d) :
    ljPair 3 + Curvature.g 3*(x+d-3) - 8/100*(x+d-3)^2 - 13/100*d ≤ ljPair x := by
  have b := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tangents_tangent (a:=3) (c:=8/100) (by norm_num) (show 0 < x by linarith) (by
    intro z hz
    have l : 268/100 ≤ z := le_trans (le_min (by norm_num) lo) hz
    have p : 0 < z := by linarith
    field_simp
    rcases le_total z (273/100) with t|t
    · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 5)
        (pow_nonneg p.le 3),pow_le_pow_left₀ p.le t 3]
    · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) t 5)
        (pow_nonneg p.le 3),pow_nonneg p.le 3])
  unfold Curvature.g at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_right lo hd,sq_nonneg d,hd]

theorem base {x d : ℝ} (lo : 367/100 ≤ x) (hd : 0 ≤ d) :
    ljPair 4 + Curvature.g 4*(x+d-4) - 2/100*(x+d-4)^2 - 4/100*d ≤ ljPair x := by
  have b := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tangents_tangent (a:=4) (c:=2/100) (by norm_num) (show 0 < x by linarith) (by
    intro z hz
    have l : 367/100 ≤ z := le_trans (le_min (by norm_num) lo) hz
    have p : 0 < z := by linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 5)
      (pow_nonneg p.le 3),pow_nonneg p.le 3])
  unfold Curvature.g at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_right lo hd,sq_nonneg d,hd]

theorem inner {x : ℝ} (h : x ∈ Set.Icc (925/1000:ℝ) (111/100))
    (k : ℝ) (hk : 0 ≤ k) :
    4*(x-1)^2 - k^2/20 ≤ ljPair x+1+k*(x-1) := by
  have p : 0 < x := by linarith [h.1]
  have id : ljPair x + 1 = ((x^2+x+1)/x^3)^2*(x-1)^2 := by
    unfold ljPair
    field_simp
    ring
  rw [id]
  rcases le_total x 1 with l|l
  · have m : 3 ≤ (x^2+x+1)/x^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right l (sq_nonneg x),mul_le_mul_of_nonneg_right l p.le]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2)
      (sq_nonneg (x-1)),sq_nonneg (10*(x-1)+k)]
  · have m : 2 ≤ (x^2+x+1)/x^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h.2 (sq_nonneg x),mul_le_mul_of_nonneg_right h.2 p.le,h.2]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2)
      (sq_nonneg (x-1)),mul_nonneg hk (sub_nonneg.mpr l),sq_nonneg k]

end
end MorseAnd2DLJ.Five
