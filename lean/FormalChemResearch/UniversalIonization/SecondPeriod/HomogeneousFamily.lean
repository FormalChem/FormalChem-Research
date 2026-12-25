module

public import FormalChemResearch.UniversalIonization.SecondPeriod.HomogeneousFamily.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod.HomogeneousFamily
open AtomicIonization.SecondPeriod.Bernstein
open scoped RealInnerProductSpace
noncomputable section
open MeasureTheory Set
private theorem pinned_fluorine_homogeneous (x : Fin 13 → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) (hOrder : ∀ j, ‖x 0‖ ≤ ‖x j‖) :
    (188909/1250000:ℝ)*radiusSum x - (210086453/21250000:ℝ)*‖x 0‖ ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) - 9*radiusSum x := by
  let y (j : Fin 12) := x j.succ
  let F (i j : Fin 13) := (‖x i‖^2+‖x j‖^2)/‖x i-x j‖
  let K (k : ℕ) (l : LegendreDegree) (i j : Fin 13) := angularRadialKernel k l (x i) (x j)
  let R := radiusSum y
  let a := ‖x 0‖
  have hRad : radiusSum x = a+R := by unfold radiusSum; rw [Fin.sum_univ_succ]; rfl
  have hOpt : (8172659/1000000:ℝ)*R ≤ pairSum (fun i j : Fin 12 => F i.succ j.succ) := by
    have h := homogeneous_twelve_coefficient y
      (fun i j hij => hd i.succ j.succ (by simpa using hij))
    norm_num at h
    exact h
  have hBase := pair_mono (f := fun i j : Fin 12 =>
      791/1000*(‖y i‖+‖y j‖) + 425/1000*K 1 .one i.succ j.succ +
      40/1000*K 1 .three i.succ j.succ + 121/2000*K 2 .two i.succ j.succ +
      221/2000*K 4 .two i.succ j.succ)
    (g := fun i j : Fin 12 => F i.succ j.succ) (fun i j hij => by
      apply le_trans (le_of_eq _) (pair_minorant_of minorant minorant_square_nonneg _ _
        (hd i.succ j.succ (by simpa using hij.ne)))
      simp [y,K,angularRadialKernel,minorant,legendre,P₂,P₃]
      ring)
  rw [pair_add, pair_add, pair_add, pair_add, pair_mul, pair_radius] at hBase
  simp only [pair_mul] at hBase
  have h₁ : -R ≤ pairSum (fun i j : Fin 12 => K 1 .three i.succ j.succ) :=
    laplace_legendre_pair_bound y 1 .three (by decide)
  have h₂ : -R ≤ pairSum (fun i j : Fin 12 => K 2 .two i.succ j.succ) :=
    laplace_legendre_pair_bound y 2 .two (by decide)
  have h₃ : -R ≤ pairSum (fun i j : Fin 12 => K 4 .two i.succ j.succ) :=
    laplace_legendre_pair_bound y 4 .two (by decide)
  have hCross : R + (1/4:ℝ)*(∑ j : Fin 12, K 1 .one 0 j.succ) ≤ ∑ j : Fin 12, F 0 j.succ := by
    unfold R radiusSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => cross_pair_lower _ _ (hd 0 j.succ (Fin.succ_ne_zero j).symm) (hOrder _)
  let u : Fin 13 → ℝ := Fin.cases (50/17) (fun _ => 1)
  have hDip :
      -((50/17:ℝ)^2*a+R) ≤
      (50/17:ℝ)*(∑ j : Fin 12, K 1 .one 0 j.succ) +
        pairSum (fun i j : Fin 12 => K 1 .one i.succ j.succ) := by
    have h := weighted_laplace_legendre_pair_bound x u 1 .one (by decide)
    rw [pairSum_succ, Fin.sum_univ_succ] at h
    simp only [u, Fin.cases_zero, Fin.cases_succ, mul_one, one_mul, one_pow] at h
    rw [← Finset.mul_sum] at h
    exact h
  change _ ≤ pairSum F - 9*radiusSum x
  rw [pairSum_succ, hRad]
  norm_num at hBase
  rw [show radiusSum y = R from rfl] at hBase
  change (188909/1250000:ℝ)*(a+R)-(210086453/21250000:ℝ)*a ≤ _
  linarith only [hOpt, hBase, h₁, h₂, h₃, hCross, hDip]

/-- A rational lower endpoint of the exterior gap from the screened
    Dirichlet spectrum at b = 7/50, tangent 5, and scale 14/25. -/
def fluorineExteriorGap : ℚ := 1948169083/100000000

/-- Pointwise lower bound used in the empty-core first moment. The only
    distinguished particle is a minimizer of the radius. -/
theorem fluorine_empty_core_geometry (x : Fin 13 → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) (hOrder : ∀ j, ‖x 0‖ ≤ ‖x j‖) :
    (35745968/10000000:ℝ) ≤ weightedRepulsion (7/50) x - 9*radiusSum x +
      (7/4) * ((fluorineExteriorGap : ℝ) * (max 0 (‖x 0‖-7/50))^2 - 1/2) := by
  let R := radiusSum x
  let a := ‖x 0‖
  have hR := radius_pos (by decide) x hd
  have hAM := amgm_of_square R (188909/1250000) (3549/50) (32752112383/10000000000)
    hR (by norm_num) (by norm_num)
  have hInv := cauchy_pair_bound (by decide) x hd
  have hInv' : (3549/50:ℝ)/R ≤ (7/50:ℝ)*pairSum (fun i j => 1/‖x i-x j‖) := by
    have h0 : (507:ℝ)/R ≤ pairSum (fun i j => 1/‖x i-x j‖) := by
      change (507:ℝ)/radiusSum x ≤ _
      convert hInv using 1
      rw [← div_div]
      norm_num
    calc
      _ = (7/50:ℝ)*(507/R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h0 (by norm_num)
  have hPinned := pinned_fluorine_homogeneous x hd hOrder
  change (188909/1250000:ℝ)*R - (210086453/21250000:ℝ)*a ≤ _ at hPinned
  rw [weightedRepulsion_split]
  change _ ≤ _ + (7/4)*((fluorineExteriorGap:ℝ)*(max 0 (a-7/50))^2-1/2)
  have hSquare : (35745968/10000000:ℝ) ≤
      2*(32752112383/10000000000) - (210086453/21250000)*a +
        (7/4)*((fluorineExteriorGap:ℝ)*(max 0 (a-7/50))^2-1/2) := by
    rw [show (fluorineExteriorGap : ℝ) = 1948169083/100000000 by norm_num [fluorineExteriorGap]]
    by_cases h : a ≤ 7/50
    · rw [max_eq_left (sub_nonpos.mpr h)]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith only [sq_nonneg (a-7/50-(210086453/21250000)/
        (2*(7/4)*(1948169083/100000000)))]
  change _ ≤ _ - 9*R at hPinned
  linarith only [hAM, hInv', hPinned, hSquare]

end
end AtomicIonization.SecondPeriod.HomogeneousFamily
