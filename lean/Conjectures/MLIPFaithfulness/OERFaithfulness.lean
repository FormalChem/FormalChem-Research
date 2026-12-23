import Conjectures.MLIPFaithfulness.LinearRanking
import Papers.ElectrocatalysisScalingWall.Statement

namespace Conjectures.MLIPFaithfulness.OER
open Papers.ElectrocatalysisScalingWall
noncomputable section
abbrev Energy := Fin 3 → ℝ

def coeff : Fin 4 → Energy := ![![1,0,0], ![-1,1,0], ![0,-1,1], ![0,0,-1]]
def intercept (U : ℝ) : Fin 4 → ℝ := ![0,0,0,4*U]
def steps (U : ℝ) (G : Energy) := oerSteps (G 0) (G 1) (G 2) U
def eta (U : ℝ) (G : Energy) := theoOverpotentialOER (steps U G) U
def factor : Fin 4 → ℝ := ![1,2,2,1]

theorem step_affine (U : ℝ) (G : Energy) (i : Fin 4) :
    steps U G i = score (coeff i) (intercept U i) G := by
  fin_cases i <;> simp [steps, oerSteps, score, linearScore, coeff, intercept,
    Fin.sum_univ_succ] <;> ring

theorem limiting_iff (U : ℝ) (G : Energy) (i : Fin 4) :
    eta U G = steps U G i - U ↔
      ∀ j, 0 ≤ linearScore (coeff i - coeff j) G + (intercept U i - intercept U j) := by
  have gap (j : Fin 4) : linearScore (coeff i - coeff j) G +
      (intercept U i - intercept U j) = steps U G i - steps U G j := by
    rw [step_affine, step_affine]
    simp only [score, linearScore, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  simp_rw [gap, sub_nonneg]
  unfold eta theoOverpotentialOER
  rw [sub_left_inj]
  exact ⟨fun h j => h ▸ Finset.le_sup' (steps U G) (Finset.mem_univ j),
    fun h => le_antisymm (Finset.sup'_le _ _ fun j _ => h j)
      (Finset.le_sup' _ (Finset.mem_univ i))⟩

theorem radius_step (i : Fin 4) (e : ℝ) :
    radius (coeff i) (fun _ => e) = factor i * e := by
  fin_cases i <;> norm_num [radius, coeff, factor, Fin.sum_univ_succ] <;> ring

theorem step_bound (U : ℝ) (G : Energy) {δ : Energy} {e : ℝ}
    (hd : δ ∈ ErrorBox (fun _ => e)) (i : Fin 4) :
    |steps U (G+δ) i - steps U G i| ≤ factor i * e := by
  rw [step_affine, step_affine, ← radius_step]
  simp only [score, linearScore, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    add_sub_add_right_eq_sub, add_sub_cancel_left]
  exact linear_bound (coeff i) hd

theorem step_sharp (U : ℝ) (G : Energy) (i : Fin 4) {e : ℝ} (he : 0 ≤ e) :
    ∃ δ ∈ ErrorBox (fun _ => e), steps U (G+δ) i - steps U G i = factor i * e := by
  let d := adverse (coeff i) (fun _ => e)
  refine ⟨-d, fun r => by simpa using (adverse_mem (coeff i) (fun _ => he) r), ?_⟩
  rw [step_affine, step_affine, ← radius_step, ← neg_neg (radius _ _), ← adverse_eq]
  simp only [score, linearScore, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, d]
  ring

theorem eta_bound (U : ℝ) (G : Energy) {δ : Energy} {e : ℝ}
    (hd : δ ∈ ErrorBox (fun _ => e)) : |eta U (G+δ) - eta U G| ≤ 2*e := by
  have h (i : Fin 4) := abs_le.mp ((step_bound U G hd i).trans
    (mul_le_mul_of_nonneg_right (by fin_cases i <;> norm_num [factor] : factor i ≤ 2)
      ((abs_nonneg _).trans (hd 0))))
  unfold eta theoOverpotentialOER
  rw [sub_sub_sub_cancel_right, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply Finset.sup'_le
    intro i _
    linarith [(h i).1, Finset.le_sup' (steps U (G+δ)) (Finset.mem_univ i)]
  · rw [sub_le_iff_le_add]
    apply Finset.sup'_le
    intro i _
    linarith [(h i).2, Finset.le_sup' (steps U G) (Finset.mem_univ i)]

theorem eta_sharp_at_middle (U : ℝ) (G : Energy) {i : Fin 4} (hi : i = 1 ∨ i = 2)
    (h : eta U G = steps U G i - U) {e : ℝ} (he : 0 ≤ e) :
    ∃ δ ∈ ErrorBox (fun _ => e), eta U (G+δ) - eta U G = 2*e := by
  obtain ⟨δ, hd, hs⟩ := step_sharp U G i he
  have hf : factor i = 2 := by rcases hi with rfl | rfl <;> rfl
  rw [hf] at hs
  refine ⟨δ, hd, le_antisymm (abs_le.mp (eta_bound U G hd)).2 ?_⟩
  rw [h]
  unfold eta theoOverpotentialOER
  linarith [Finset.le_sup' (steps U (G+δ)) (Finset.mem_univ i)]

def distance₁ (i j : Fin 4) := ∑ r, |coeff i r - coeff j r|

theorem distance_pos (i j : Fin 4) (h : j ≠ i) : 0 < distance₁ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [distance₁, coeff, Fin.sum_univ_succ] at *

private theorem competitors (i : Fin 4) : (Finset.univ.erase i).Nonempty := by
  fin_cases i <;> decide

def margin (U : ℝ) (G : Energy) (i : Fin 4) :=
  (Finset.univ.erase i).inf' (competitors i)
    (fun j => (steps U G i - steps U G j) / distance₁ i j)

theorem unique_iff (U : ℝ) (G : Energy) (i : Fin 4) {e : ℝ} (he : 0 ≤ e) :
    (∀ δ ∈ ErrorBox (fun _ => e), ∀ j ≠ i, steps U (G+δ) j < steps U (G+δ) i) ↔
      e < margin U G i := by
  unfold margin
  rw [Finset.lt_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, step_affine]
  rw [robust_winner_iff coeff (intercept U) G i (fun _ => he)]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [lt_div_iff₀ (distance_pos i j hj), mul_comm e]
  simp only [distance₁, radius, Finset.sum_mul, Pi.sub_apply]

def face (c U a : ℝ) := theoOverpotentialOER (oerScalingFamily c U a (a+c/2)) U

theorem flat_segment {c U : ℝ} (h : 4*U-3*c/2 < c/2) :
    (∃ a b : ℝ, a < b ∧ face c U a = c/2-U ∧ face c U b = c/2-U) ∧
    ∀ a ∈ Set.Icc (4*U-3*c/2) (c/2), ∀ b ∈ Set.Icc (4*U-3*c/2) (c/2),
      face c U a = face c U b := by
  have point (a : ℝ) (ha : a ∈ Set.Icc (4*U-3*c/2) (c/2)) :
      face c U a = c/2-U := (oer_wall_eq_iff _ _ _ _).mpr ⟨rfl,ha⟩
  exact ⟨⟨_,_,h, point _ ⟨le_rfl,h.le⟩,point _ ⟨h.le,le_rfl⟩⟩,
    fun a ha b hb => (point a ha).trans (point b hb).symm⟩

/-- Every positive neighborhood of the left endpoint contains another optimum.
    Even the first coordinate rules out a uniform linear isolation estimate. -/
theorem no_linear_window {c U : ℝ} (h : 4*U-3*c/2 < c/2) {ρ : ℝ} (hr : 0 < ρ)
    (L : ℝ) :
    ∃ b : ℝ, let a := 4*U-3*c/2
             |b-a| < ρ ∧ face c U b = face c U a ∧
               L * |face c U b - face c U a| < |b-a| := by
  let a := 4*U-3*c/2
  let d := min (ρ/2) (c/2-a)
  have hd : 0 < d := lt_min (by linarith) (sub_pos.mpr h)
  have h₁ : d ≤ ρ/2 := min_le_left _ _
  have h₂ : d ≤ c/2-a := min_le_right _ _
  have eq := (flat_segment h).2 (a+d) ⟨by change a ≤ a+d; linarith, by linarith⟩ a ⟨le_rfl,h.le⟩
  refine ⟨a+d, ?_⟩
  change |a+d-a| < ρ ∧ face c U (a+d) = face c U a ∧ _
  rw [add_sub_cancel_left, abs_of_pos hd]
  refine ⟨by linarith, eq, ?_⟩
  change L * |face c U (a+d)-face c U a| < d
  simpa [eq] using hd

theorem eta_sharp (U : ℝ) {e : ℝ} (he : 0 ≤ e) :
    ∃ G δ : Energy, δ ∈ ErrorBox (fun _ => e) ∧ eta U (G+δ) - eta U G = 2*e := by
  let G : Energy := ![U,2*U,3*U]
  refine ⟨G, eta_sharp_at_middle U G (i := 1) (Or.inl rfl) ?_ he⟩
  apply (limiting_iff U G 1).mpr
  intro j
  fin_cases j <;> simp [linearScore, G, coeff, intercept, Fin.sum_univ_succ] <;> linarith

end
end Conjectures.MLIPFaithfulness.OER
