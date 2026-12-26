module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Gradient

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxHeartbeats 5000000

theorem power_diff {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (n : ℕ) :
    |a⁻¹^n-b⁻¹^n| ≤ 4*|a-b| * n*2^(n-1) := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have ia : |a⁻¹| ≤ 2 := by rw [abs_of_pos (by positivity)]; exact (inv_anti₀ (by norm_num) ha).trans (by norm_num)
  have ib : |b⁻¹| ≤ 2 := by rw [abs_of_pos (by positivity)]; exact (inv_anti₀ (by norm_num) hb).trans (by norm_num)
  have d : |a⁻¹-b⁻¹| ≤ 4*|a-b| := by
    rw [show a⁻¹-b⁻¹ = a⁻¹*b⁻¹*(b-a) by field_simp, abs_mul,abs_mul,abs_sub_comm b a]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul ia ib (abs_nonneg _) (by norm_num)).trans (by norm_num)) (abs_nonneg _)
  apply (abs_pow_sub_pow_le ..).trans
  have m := max_le ia ib
  gcongr

theorem slope_diff {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |Pure3DSubclusters.slope a - Pure3DSubclusters.slope b| ≤ 12000 * |a-b| := by
  unfold Pure3DSubclusters.slope
  rw [← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have h := abs_sub (a⁻¹^4-b⁻¹^4) (a⁻¹^7-b⁻¹^7)
  have h₄ := power_diff ha hb 4
  have h₇ := power_diff ha hb 7
  norm_num [-inv_pow] at h₄ h₇
  linarith only [h,h₄,h₇,abs_nonneg (a-b)]

theorem relaxed {X : Point} (hx : Near X) (i j : Fin 8) (ne : i ≠ j) :
    1/2 ≤ sqDist X i j ∧ sqDist X i j ≤ 4 := by
  have h (i j : Fin 8) (lt : i < j) : 1/2 ≤ sqDist X i j ∧ sqDist X i j ≤ 4 := by
    have b (k : Fin 6) : 1/2 ≤ (limits k).1 ∧ (limits k).2 ≤ 4 := by
      fin_cases k <;> norm_num [limits]
    obtain ⟨hl,hh⟩ := near_bounds hx (i,j) (mem_filter.mpr ⟨mem_univ _,lt⟩)
    exact ⟨(b _).1.trans hl,hh.trans (b _).2⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact h i j lt
  · rw [Pure3DSubclusters.sq_symm]; exact h j i lt

theorem coord_norm (D : Point) (i : Fin 8) (k : Fin 3) : |D i k| ≤ frobNorm D :=
  by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (length_nonneg _)]
    exact coordinate _ _ _

theorem axis_bound (X : Point) (i j : Fin 8) (k : Fin 3) (h : sqDist X i j ≤ 4) :
    |X i k-X j k| ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact (single_le_sum (f := fun k => (X i k-X j k)^2) (fun _ _ => sq_nonneg _)
    (mem_univ k)).trans (h.trans (by norm_num))

theorem dist_lip {X Y : Point} (i j : Fin 8) (h : sqDist X i j ≤ 4) (g : sqDist Y i j ≤ 4) :
    |sqDist X i j-sqDist Y i j| ≤ 24*frobNorm (X-Y : Point) := by
  unfold sqDist
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : Fin 3,
    8*frobNorm (X-Y : Point)) (sum_le_sum fun k _ => ?_) (by norm_num; linarith))
  rw [sq_sub_sq,abs_mul,sub_sub_sub_comm]
  have hp := (abs_sub ((X-Y) i k) ((X-Y) j k)).trans
    (add_le_add (coord_norm _ _ _) (coord_norm _ _ _))
  have hq := (abs_add_le (X i k-X j k) (Y i k-Y j k)).trans
    (add_le_add (axis_bound X i j k h) (axis_bound Y i j k g))
  simp only [Pi.sub_apply] at hp
  exact (mul_le_mul hq hp (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem force_lip {X Y : Point} (hx : Near X) (hy : Near Y) (i j : Fin 8) (k : Fin 3) :
    |2*Pure3DSubclusters.slope (sqDist X i j)*(X i k-X j k) -
     2*Pure3DSubclusters.slope (sqDist Y i j)*(Y i k-Y j k)| ≤
      2000000*frobNorm (X-Y : Point) := by
  by_cases ne : i = j
  · subst j
    simp only [sub_self,mul_zero,abs_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨ax,bx⟩ := relaxed hx i j ne
  obtain ⟨ay,by'⟩ := relaxed hy i j ne
  let a := Pure3DSubclusters.slope (sqDist X i j)
  let b := Pure3DSubclusters.slope (sqDist Y i j)
  let r := frobNorm (X-Y : Point)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have hs : |a-b| ≤ 12000*(24*r) := (slope_diff ax ay).trans
    (mul_le_mul_of_nonneg_left (dist_lip _ _ bx by') (by norm_num))
  have hb : |b| ≤ 1000 := by
    have p : 0 < sqDist Y i j := by linarith
    have hw : (sqDist Y i j)⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) ay).trans (by norm_num)
    unfold b Pure3DSubclusters.slope
    rw [abs_le]
    constructor <;> linarith [pow_le_pow_left₀ (by positivity) hw 4,
      pow_le_pow_left₀ (by positivity) hw 7,show 0 ≤ (sqDist Y i j)⁻¹^7 by positivity,
      show 0 ≤ (sqDist Y i j)⁻¹^4 by positivity]
  have hu : |(X i k-X j k)-(Y i k-Y j k)| ≤ r+r := by
    rw [sub_sub_sub_comm]
    exact (abs_sub ((X-Y) i k) ((X-Y) j k)).trans
      (add_le_add (coord_norm _ _ _) (coord_norm _ _ _))
  change |2*a*(X i k-X j k)-2*b*(Y i k-Y j k)| ≤ 2000000*r
  rw [show 2*a*(X i k-X j k)-2*b*(Y i k-Y j k) =
    2*((a-b)*(X i k-X j k)+b*((X i k-X j k)-(Y i k-Y j k))) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := abs_add_le ((a-b)*(X i k-X j k)) (b*((X i k-X j k)-(Y i k-Y j k)))
  rw [abs_mul,abs_mul] at hl
  linarith only [rp,hl,mul_le_mul hs (axis_bound X _ _ k bx) (abs_nonneg _) (by positivity),
    mul_le_mul hb hu (abs_nonneg _) (by norm_num)]

theorem gradient_bound {X Y : Point} (hx : Near X) (hy : Near Y) :
    frobSq (reduced X - reduced Y : Point) ≤ 10^16 * frobSq (X-Y : Point) := by
  have h (i : Fin 8) (k : Fin 3) :
      |reduced X i k - reduced Y i k| ≤ 16000000 * frobNorm (X-Y : Point) := by
    unfold reduced
    split_ifs
    · unfold grad
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact (sum_le_sum (fun j _ => force_lip hx hy i j k)).trans (by norm_num; linarith)
    · rw [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have b (i : Fin 8) (k : Fin 3) := pow_le_pow_left₀ (abs_nonneg _) (h i k) 2
  simp only [sq_abs,mul_pow,frobNorm,Real.sq_sqrt (length_nonneg _)] at b
  exact (sum_le_sum fun i _ => sum_le_sum (fun k _ => b i k)).trans
    (by norm_num; linarith only [length_nonneg (X-Y)])

end
end Pure3DLJ8.Rigidity
