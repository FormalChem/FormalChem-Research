import Stage8N2Sharp.Fillmore3D
import PerdewSunSchurPSD.SchurPSDL2Cost

open PerdewSunSchurPSD MeasureTheory Matrix
noncomputable section
namespace Stage8N2Sharp
set_option maxHeartbeats 300000

abbrev Triple := Fin 3 → ℝ

theorem coord_le {r : ℝ} {v : Triple} (hr : 0 ≤ r) (hv : ∑ i, v i^2 = r^2)
    (i : Fin 3) : |v i| ≤ r := by
  have h := Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_abs (v i)]

theorem prod_le {r a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : |a*b/r| ≤ r := by
  have hr := (abs_nonneg a).trans ha
  rcases hr.eq_or_lt with e|hp
  · simp [← e]
  rw [abs_div, abs_of_pos hp,abs_mul,div_le_iff₀ hp]
  exact mul_le_mul ha hb (abs_nonneg _) hr

theorem squareSum {r : ℝ} {v : Triple} (hv : ∑ i, v i^2 = r^2) :
    ∑ i, v i^2/r = r := by
  rw [← Finset.sum_div,hv]
  by_cases h : r = 0
  · simp [h]
  field_simp

theorem balance (ρ : Space → ℝ) (d : Space → Triple)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : ∫ x, ρ x = 2)
    (hd : ∀ x, ∑ i, d x i^2 = ρ x^2) (hdi : ∀ i, Integrable fun x => d x i)
    (hdm : ∀ i, ∫ x, d x i = 0) :
    ∃ g : Space → Triple, (∀ x y, g x ⬝ᵥ g y = d x ⬝ᵥ d y) ∧
      (∀ x, ∑ i, g x i^2 = ρ x^2) ∧ (∀ i, Integrable fun x => g x i) ∧
      (∀ i, ∫ x, g x i = 0) ∧ ∀ i, ∫ x, g x i^2/ρ x = 2/3 := by
  let F (j k : Fin 3) (x : Space) := d x j*d x k/ρ x
  have hF (j k : Fin 3) : Integrable (F j k) := by
    have hm : AEStronglyMeasurable (fun x => d x j * d x k / ρ x) volume :=
      (((hdi j).aemeasurable.mul (hdi k).aemeasurable).div hi.aemeasurable).aestronglyMeasurable
    refine hi.mono' hm (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact prod_le (coord_le (hn x) (hd x) j) (coord_le (hn x) (hd x) k)
  let A : Mat3 := Matrix.of fun j k => ∫ x, F j k x
  have hs : A.IsSymm := by
    ext i j
    change (∫ x, F j i x) = ∫ x, F i j x
    simp only [F,mul_comm]
  have ht : A.trace = 2 := by
    change ∑ i, (∫ x, F i i x) = 2
    rw [← integral_finsetSum _ (fun i _ => hF i i), ← hm]
    apply integral_congr_ae
    exact .of_forall fun x => by simpa only [F,← sq] using squareSum (hd x)
  obtain ⟨O,_,ho,hB⟩ := fillmore3D A hs ht
  let g (x : Space) := O *ᵥ d x
  have dot (x y) : g x ⬝ᵥ g y = d x ⬝ᵥ d y := by
    unfold g
    rw [← Matrix.vecMul_transpose O (d x),← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec,ho,one_mulVec]
  have hg (x) : ∑ i, g x i^2 = ρ x^2 := by
    simpa only [dotProduct,← sq,hd] using dot x x
  have hi' (i j : Fin 3) := (hdi j).const_mul (O i j)
  refine ⟨g,dot,hg,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · change Integrable (fun x => ∑ j, O i j * d x j)
    exact integrable_finsetSum Finset.univ (fun j _ => hi' i j)
  · change (∫ x, ∑ j, O i j * d x j) = _
    rw [integral_finsetSum _ (fun j _ => hi' i j)]
    simp [integral_const_mul,hdm]
  · have e (x) : g x i^2 / ρ x = ∑ k, ∑ j, (O i j * F j k x) * O i k := by
      change (∑ j, O i j * d x j)^2 / ρ x = _
      rw [sq, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      unfold F
      ring
    have h (k j : Fin 3) := ((hF j k).const_mul (O i j)).mul_const (O i k)
    simp_rw [e]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun j _ => h k j),← hB i]
    simp only [Matrix.mul_apply,transpose_apply,A,Matrix.of_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_finsetSum _ (fun j _ => h k j)]
    simp only [integral_mul_const,integral_const_mul]

end Stage8N2Sharp
