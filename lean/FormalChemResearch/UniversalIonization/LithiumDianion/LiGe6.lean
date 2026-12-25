module

public import FormalChemResearch.UniversalIonization.SecondPeriod.SpectralFramework
public import FormalChemResearch.UniversalIonization.LithiumDianion.LiGe6Data

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open AtomicIonization.SecondPeriod AtomicIonization.SecondPeriod.HomogeneousFamily
open AtomicIonization.SecondPeriod.SlaterTrials

/-- The two core spin orbitals use the same 1s spatial function. Only the
    same-spin core electron exchanges with the single orthogonalized 2s. -/
def liTrialEnergy : ℚ :=
  let a : ℚ := 27/10
  let b : ℚ := 7/10
  let s1 : List Primitive := [(1,0,a)]
  let s2 : List Primitive := [(1,1,b),(-projection a b,0,a)]
  2*oneBody 3 0 s1 + oneBody 3 0 s2 + repulsion s1 s1 0 false +
    2*repulsion s1 s2 0 false - repulsion s1 s2 0 true

set_option maxRecDepth 10000 in
theorem li_trial_energy_exact :
    liTrialEnergy = -56095049986762916221/7564761510694291200 := by decide +kernel

theorem li_trial_energy_le : liTrialEnergy ≤ -7 := by rw [li_trial_energy_exact]; norm_num

private theorem radius_pos {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) : 0 < radiusSum x := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij := hd i j (by simp [i,j,Fin.ext_iff])
  have bound (k : Fin N) : ‖x k‖ ≤ radiusSum x :=
    Finset.single_le_sum (fun a _ => norm_nonneg (x a)) (Finset.mem_univ k)
  by_cases h : x i = 0
  · exact (norm_pos_iff.mpr (fun hj => hij (h.trans hj.symm))).trans_le (bound j)
  · exact (norm_pos_iff.mpr h).trans_le (bound i)

private theorem weightedRepulsion_split {N : ℕ} (beta : ℝ) (x : Fin N → Space) :
    weightedRepulsion beta x =
    pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) +
      beta * pairSum (fun i j => 1/‖x i-x j‖) := by
  unfold weightedRepulsion pairSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j <;> simp [show ((i:ℕ) < j) ↔ i < j from Iff.rfl, hij]
  ring

private theorem amgm_of_square (R A B s : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hs : s^2 ≤ A*B) :
    2*s ≤ A*R+B/R := by
  have h : 0 ≤ B*(A*R^2-2*s*R+B) := by
    nlinarith only [sq_nonneg (s*R-B), mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg R)]
  have hh := nonneg_of_mul_nonneg_right h hB
  have hdiv : 2*s-A*R ≤ B/R := (le_div_iff₀ hR).mpr (by nlinarith only [hh])
  linarith

private theorem constant_screen_of {N N₀ : ℕ} (hN0 : 2 ≤ N₀) (hN : N₀ ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j)
    (Z beta g slope intercept : ℝ) (hb : 0 < beta) (hslope : 0 ≤ slope)
    (hg : g^2 ≤ (slope*N₀-intercept-Z)*beta*((N₀:ℝ)-1))
    (hHomogeneous : (slope*N-intercept)*radiusSum x ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖)) :
    (N:ℝ)*g ≤ weightedRepulsion beta x-Z*radiusSum x := by
  let R := radiusSum x
  let A := slope*N₀-intercept-Z
  let B := beta*(N:ℝ)^2*((N₀:ℝ)-1)/4
  have hR := radius_pos (by omega) x hd
  have hNN : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hN0' : (2:ℝ) ≤ N₀ := by exact_mod_cast hN0
  have hNr : (0:ℝ) < N := by linarith
  have hB : 0 < B := by
    have h := show 0 < (N₀:ℝ)-1 by linarith
    dsimp [B]
    positivity
  have hS : ((N:ℝ)*g/2)^2 ≤ A*B := by
    dsimp [A, B]
    nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (N:ℝ))]
  have hAM := amgm_of_square R A B ((N:ℝ)*g/2) hR hB hS
  have hRecip := cauchy_pair_bound (by omega) x hd
  have hRecip' : B/R ≤ beta*pairSum (fun i j => 1/‖x i-x j‖) := by
    calc
      _ ≤ beta*((N:ℝ)^2*((N:ℝ)-1)/(4*R)) := by
        dsimp [B]
        calc
          _ = beta*((N:ℝ)^2*((N₀:ℝ)-1)/(4*R)) := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hRecip hb.le
  have hGeo : A*R ≤ pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖)-Z*R := by
    dsimp [A]
    nlinarith only [hHomogeneous, mul_nonneg (mul_nonneg hslope (sub_nonneg.mpr hNN)) hR.le]
  rw [weightedRepulsion_split]
  linarith only [hAM, hRecip', hGeo]


theorem li_constant_screen_ge_six (N : ℕ) (hN : 6 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(89/100) ≤ weightedRepulsion (1/2) x - 3*radiusSum x := by
  refine constant_screen_of (N₀ := 6) (by decide) hN x hd 3 (1/2) (89/100)
    (791/1000) (1427/1000) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [homogeneous_bound x hd]

structure LiGe6Model extends AtomicSpectralModelZ 3 where
  /-- Rayleigh–Ritz for the explicit neutral lithium determinant. -/
  rayleigh_ritz_lithium : E 3 ≤ liTrialEnergy

theorem liGe6_occupation (M : LiGe6Model) :
    OccupationBounds M.radialNegIndex (1/2) (-4/5) [-5/2] [] := by
  refine ⟨⟨?_, ?_, by decide +kernel, by decide +kernel⟩,
          ⟨?_, ?_, by decide +kernel, by decide +kernel⟩, ?_⟩
  · intro e he
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at he
    subst e
    exact certified_radial_index M.toAtomicSpectralModelZ liGe6_S0_valid
  · exact certified_radial_index M.toAtomicSpectralModelZ liGe6_S1_valid
  · simp
  · exact certified_radial_index M.toAtomicSpectralModelZ liGe6_P0_valid
  · intro ell hell
    exact radial_tail_of_certificate M.toAtomicSpectralModelZ liGe6_P0_valid rfl ell
      (show 1 ≤ ell by omega)

theorem lithium_nonbinding_ge_six (M : LiGe6Model) :
    ∀ N : ℕ, 6 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  have hU := (energy_le_neutral M.toAtomicSpectralModelZ (by decide) (N-1) (by omega)).trans
    (M.rayleigh_ritz_lithium.trans (Rat.cast_le.mpr li_trial_energy_le))
  apply M.quadratic_removal_constant_screen N (1/2) (-7) (-4/5) [-5/2] [] (89/100)
    (by omega) (by norm_num) hU (liGe6_occupation M) (by intro x hd; simpa using li_constant_screen_ge_six N hN x hd)
  have hr : (6 : ℝ) ≤ N := by exact_mod_cast hN
  norm_num [occupationLower]
  linarith

end AtomicIonization.LithiumDianion
