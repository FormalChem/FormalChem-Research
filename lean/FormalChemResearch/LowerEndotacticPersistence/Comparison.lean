module

public import FormalChemResearch.LowerEndotacticPersistence.Classical

/-! Quantitative versions of the comparison and budget lemmas. The main argument
also gives a direct proof of the drift estimate using joint continuity. -/
@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Filter Set Topology LowerEndotacticPersistence.Affine
open scoped Classical
variable {n : ℕ} {R : Type*} [Fintype R]

theorem sign_margin (D : Finset (Vec n)) (r : Vec n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ p : Vec n, (∀ i, |p i - r i| < ε) →
      ∀ v ∈ D, r ⬝ᵥ v ≠ 0 → (0 < p ⬝ᵥ v ↔ 0 < r ⬝ᵥ v) ∧ |r ⬝ᵥ v|/2 < |p ⬝ᵥ v| := by
  have ev : ∀ᶠ p in 𝓝 r, ∀ v ∈ D, r ⬝ᵥ v ≠ 0 →
      |p ⬝ᵥ v - r ⬝ᵥ v| < |r ⬝ᵥ v|/2 := by
    apply (eventually_all_finset D).mpr
    intro v _
    by_cases h : r ⬝ᵥ v = 0
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have c : Continuous (fun p : Vec n => |p ⬝ᵥ v - r ⬝ᵥ v|) := by unfold dotProduct; fun_prop
    filter_upwards [c.continuousAt.eventually
      (gt_mem_nhds (show |r ⬝ᵥ v - r ⬝ᵥ v| < |r ⬝ᵥ v|/2 by simpa using half_pos (abs_pos.mpr h)))]
      with p hp _
    exact hp
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),min_le_right ..,?_⟩
  intro p hp v hv hn
  have hdist : dist p r < δ := by
    rw [dist_eq_norm,pi_norm_lt_iff hδ]
    intro i
    rw [Real.norm_eq_abs]
    exact (hp i).trans_le (min_le_left ..)
  have h := abs_lt.mp (hd hdist v hv hn)
  rcases hn.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg] at h ⊢
    rw [abs_of_neg (show p ⬝ᵥ v < 0 by linarith)]
    exact ⟨iff_of_false (by linarith) hneg.not_gt,by linarith⟩
  · rw [abs_of_pos hpos] at h ⊢
    rw [abs_of_pos (show 0 < p ⬝ᵥ v by linarith)]
    exact ⟨iff_of_true (by linarith) hpos,by linarith⟩

theorem sign_gap (A D : Finset (Vec n)) :
    ∃ H ∈ Ioc (0:ℝ) 1, ∀ r ∈ A, ∀ v ∈ D, r ⬝ᵥ v ≠ 0 → H ≤ |r ⬝ᵥ v|/2 := by
  let w (z : ↥(A ×ˢ D)) := if z.val.1 ⬝ᵥ z.val.2 = 0 then 1 else |z.val.1 ⬝ᵥ z.val.2|/2
  have hw (z) : 0 < w z := by
    unfold w
    split
    · exact zero_lt_one
    · next h => exact half_pos (abs_pos.mpr h)
  obtain ⟨m,_,hm,_,bd⟩ := finite_box _ hw
  refine ⟨min m 1,⟨lt_min hm zero_lt_one,min_le_right ..⟩,?_⟩
  intro r hr v hv ne
  apply (min_le_left ..).trans
  simpa [w,ne] using (bd ⟨(r,v),Finset.mem_product.mpr ⟨hr,hv⟩⟩).1

theorem dominance {h H : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (p y z : Vec n)
    (gap : H ≤ p ⬝ᵥ (z-y)) :
    mon (point 1 h p) z ≤ h^H * mon (point 1 h p) y := by
  rw [mon_point zero_lt_one hh,mon_point zero_lt_one hh]
  simp only [mon,Real.one_rpow,Finset.prod_const_one,one_mul,← Real.rpow_add hh]
  rw [dotProduct_sub] at gap
  exact Real.rpow_le_rpow_of_exponent_ge hh h1 (le_sub_iff_add_le.mp gap)

theorem ratio_budget (N : Network (Fin n) R) {r : Vec n} (hr : N.directional r)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec n) (k : R → ℝ) (q : ℝ), (∀ i, 0 < x i) →
      (∀ e, k e ∈ Icc a b) → q ∈ Icc 0 C →
      (∀ e j, r ⬝ᵥ N.src j < r ⬝ᵥ N.src e → mon x (N.src e) ≤ q * mon x (N.src j)) →
      0 ≤ r ⬝ᵥ N.field k x := by
  let d (e) := r ⬝ᵥ N.change e
  by_cases neg : ∃ e, d e < 0
  case neg =>
    push Not at neg
    refine ⟨1,zero_lt_one,?_⟩
    intro x k q hx hk _ _
    rw [Network.field,dotProduct_sum]
    apply Finset.sum_nonneg
    intro e _
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (mul_nonneg (ha.le.trans (hk e).1) (mon_pos hx _).le) (neg e)
  obtain ⟨e,he⟩ := neg
  obtain ⟨j,hj,hw⟩ := N.common_witness hr he
  let f (C : ℝ) (i : R) := if d i < 0 then b*C*d i else if i = j then a*d j else 0
  have cf : Continuous (fun C => ∑ i, f C i) := by
    apply continuous_finsetSum
    intro i _
    by_cases h : d i < 0 <;> simp only [f,h,ite_true,ite_false] <;> fun_prop
  have init : 0 < ∑ i, f 0 i := by
    have eq (i) : f 0 i = if i = j then a*d j else 0 := by
      by_cases h : i = j
      · subst i; simp [f,show ¬d j < 0 from hj.not_gt]
      simp [f,h]
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact mul_pos ha hj
  obtain ⟨C,hc,hf⟩ := ((show ∀ᶠ C : ℝ in 𝓝[>] 0, 0 < C from self_mem_nhdsWithin).and
    (cf.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto |>.eventually (lt_mem_nhds init))).exists
  refine ⟨C,hc,?_⟩
  intro x k q hx hk hq hq'
  rw [Network.field,dotProduct_sum]
  refine le_trans (mul_nonneg (show 0 ≤ ∑ i, f C i from le_of_lt hf)
    (mon_pos hx (N.src j)).le) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [dotProduct_smul,smul_eq_mul]
  by_cases hi : d i < 0
  · simp only [f,ite_eq_left hi]
    rw [mul_right_comm _ (d i),mul_assoc b]
    exact mul_le_mul_of_nonpos_right (mul_le_mul (hk i).2
      ((hq' i j (hw i hi)).trans (mul_le_mul_of_nonneg_right hq.2 (mon_pos hx _).le))
      (mon_pos hx _).le (ha.le.trans hab)) hi.le
  simp only [f,ite_eq_right hi]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk j).1 (mon_pos hx _).le) hj.le
  rw [ite_eq_right hij,zero_mul]
  exact mul_nonneg (mul_nonneg (ha.le.trans (hk i).1) (mon_pos hx _).le) (le_of_not_gt hi)

end LowerEndotacticPersistence
