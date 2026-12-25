module

public import FormalChemResearch.LowerEndotacticPersistence.Certificate

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Filter Set Topology LowerEndotacticPersistence.Affine
open scoped Classical
variable {n : ℕ} {R : Type*} [Fintype R]

def point (M h : ℝ) (p : Vec n) : Vec n := fun i => M * h ^ p i

theorem mon_point {M h : ℝ} (hM : 0 < M) (hh : 0 < h) (p y : Vec n) :
    mon (point M h p) y = mon (fun _ => M) y * h ^ (p ⬝ᵥ y) := by
  simp only [mon,point,Real.mul_rpow hM.le (Real.rpow_pos_of_pos hh _).le,
    ← Real.rpow_mul hh.le,Finset.prod_mul_distrib,dotProduct,Real.rpow_sum_of_pos hh]

theorem mon_pos {x : Vec n} (hx : ∀ i, 0 < x i) (y : Vec n) : 0 < mon x y :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _

/-- Divide the drift by the witness power. The adverse terms extend continuously
to zero even when the exponent vector varies. Favorable extra terms may be discarded. -/
theorem drift_budget (N : Network (Fin n) R) {r : Vec n} (hr : N.directional r)
    {a b M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    ∀ᶠ z : ℝ × Vec n in 𝓝 (0,r), 0 < z.1 → ∀ k : R → ℝ, (∀ e, k e ∈ Icc a b) →
      0 ≤ r ⬝ᵥ N.field k (point M z.1 z.2) := by
  let d (e : R) := r ⬝ᵥ N.change e
  let m (e : R) := mon (fun _ => M) (N.src e)
  have mp (e) : 0 < m e := mon_pos (fun _ => hM) _
  by_cases neg : ∃ e, d e < 0
  case neg =>
    push Not at neg
    filter_upwards with z hz k hk
    rw [Network.field,dotProduct_sum]
    apply Finset.sum_nonneg
    intro e _
    rw [dotProduct_smul,smul_eq_mul,mon_point hM hz]
    exact mul_nonneg (mul_nonneg (ha.le.trans (hk e).1)
      (mul_pos (mp e) (Real.rpow_pos_of_pos hz _)).le) (neg e)
  obtain ⟨e,he⟩ := neg
  obtain ⟨j,hj,win⟩ := N.common_witness hr he
  let gap (i : R) (p : Vec n) := p ⬝ᵥ N.src i - p ⬝ᵥ N.src j
  let f (i : R) (z : ℝ × Vec n) :=
    if d i < 0 then b * m i * z.1 ^ gap i z.2 * d i
    else if i = j then a * m j * d j else 0
  have cont (i : R) : ContinuousAt (f i) (0,r) := by
    by_cases hi : d i < 0
    · have cg : ContinuousAt (fun z : ℝ × Vec n => gap i z.2) (0,r) := by
        unfold gap dotProduct
        fun_prop
      have cp := continuousAt_fst.rpow cg (Or.inr (sub_pos.mpr (win i hi)))
      simp only [f,ite_eq_left hi]
      exact (continuousAt_const.mul cp).mul continuousAt_const
    simp only [f,ite_eq_right hi]
    exact continuousAt_const
  have cf : ContinuousAt (fun z => ∑ i, f i z) (0,r) :=
    by unfold ContinuousAt; exact tendsto_finsetSum _ fun i _ => cont i
  have init : 0 < ∑ i, f i (0,r) := by
    have sim (i) : f i (0,r) = if i = j then a * m j * d j else 0 := by
      by_cases hi : d i < 0
      · have ne : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
        simp [f,hi,ne,Real.zero_rpow (show gap i r ≠ 0 from (sub_pos.mpr (win i hi)).ne')]
      simp [f,hi]
    simp only [sim,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact mul_pos (mul_pos ha (mp j)) hj
  filter_upwards [cf.eventually (lt_mem_nhds init)] with z hsum hz k hk
  rw [Network.field,dotProduct_sum]
  refine le_trans (mul_nonneg (show 0 ≤ ∑ i, f i z from le_of_lt hsum)
    (Real.rpow_pos_of_pos hz (z.2 ⬝ᵥ N.src j)).le) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [dotProduct_smul,smul_eq_mul,mon_point hM hz]
  change f i z * _ ≤ k i * (m i * _) * d i
  by_cases hi : d i < 0
  · simp only [f,ite_eq_left hi]
    rw [mul_right_comm _ (d i),mul_assoc (b * m i),← Real.rpow_add hz,
      show gap i z.2 + z.2 ⬝ᵥ N.src j = z.2 ⬝ᵥ N.src i by simp [gap],mul_assoc b]
    exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right (hk i).2
      (mul_pos (mp i) (Real.rpow_pos_of_pos hz _)).le) hi.le
  simp only [f,ite_eq_right hi]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,mul_right_comm _ (d j),mul_assoc a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk j).1
      (mul_pos (mp j) (Real.rpow_pos_of_pos hz _)).le) hj.le
  rw [ite_eq_right hij,zero_mul]
  exact mul_nonneg (mul_nonneg (ha.le.trans (hk i).1)
    (mul_pos (mp i) (Real.rpow_pos_of_pos hz _)).le) (le_of_not_gt hi)

theorem margin (N : Network (Fin n) R) (hN : N.IsLowerEndotactic)
    {a b M : ℝ} (ha : 0 < a) (hM : 0 < M) (r : Vec n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ r →
      ∀ p : Vec n, (∀ i, |p i - r i| < ε) →
      ∀ k : R → ℝ, (∀ e, k e ∈ Icc a b) → 0 ≤ r ⬝ᵥ N.field k (point M h p) := by
  by_cases hn : 0 ≤ r
  · obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (drift_budget N (hN r hn) (b := b) ha hM)
    refine ⟨min δ (1/2),lt_min hδ (by norm_num),min_le_right ..,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ h : ℝ in 𝓝[>] 0, h < δ from nhdsWithin_le_nhds (gt_mem_nhds hδ))]
      with h hh hδ' _ p hp
    apply hd (y := (h,p)) _ hh
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos (show 0 < h from hh),dist_eq_norm]
    exact ⟨hδ',(pi_norm_lt_iff hδ).mpr fun i => by
      rw [Real.norm_eq_abs]; exact (hp i).trans_le (min_le_left ..)⟩
  exact ⟨1/2,by norm_num,le_rfl,Eventually.of_forall fun _ h => (hn h).elim⟩

end LowerEndotacticPersistence
