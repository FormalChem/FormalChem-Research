import AllNCubicAnalytic
import BoundaryFiniteChecks
import BoundaryUniformCertificate
import BoundaryPrefixChecks

namespace RefinedBMV.AllNCubic

theorem mixedDerivNonpos_zeroCenter_finite (n : ℕ) (hn : 1 ≤ n) (hh : n ≤ 35) : mixedAt n 0 :=
  mixedAt_zero_of_gap_check n _ hn (boundary_gap_checks n hn hh)

/-- On the face c=0 the mixed derivative in the frozen upper kernel is
nonpositive at every pair of real nodes 0<s<t, for every positive integer n. -/
theorem mixedDerivNonpos_zeroCenter_all_n (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : ℝ → ℝ → ℝ, ∀ s t : ℝ, 0 < s → s < t →
      HasDerivAt (fun u => upperF n 0 u t) (D s t) s ∧
      ∃ v : ℝ, HasDerivAt (D s) v t ∧ v ≤ 0 := by
  change mixedAt n 0
  by_cases hh : n ≤ 35
  · exact mixedDerivNonpos_zeroCenter_finite n hn hh
  · apply zero_center_of_uniform_square n hn
    intro w hw
    exact (uniform_boundary_of_prefix boundary_prefix_checked (n:ℝ) (by exact_mod_cast (by omega : 36 ≤ n)) w hw).le

/-- The uniform boundary certificate is strictly positive on the full continuous
epsilon interval with positive epsilon, including the threshold endpoint. -/
theorem uniformBoundarySquare_pos {ε w : ℝ} (hε : 0 < ε) (hN : ε ≤ 1/36) (hw : 0 < w) :
    0 < uniformBoundarySquare ε hε w := by
  have h : 36 ≤ ε⁻¹ := by
    rw [← one_div, le_div_iff₀ hε]
    linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 36)).mp hN]
  simpa using uniform_boundary_of_prefix boundary_prefix_checked ε⁻¹ h w hw

/-- After discharging the interior certificate, the three trace comparisons follow
in every dimension from the frozen rectangle theorems. -/
theorem trace_comparisons_of_uniform_interior (n d : ℕ) (hn : 1 ≤ n)
    (cert : ∀ β q, 0 < β → 0 < q → 0 ≤ uniformInteriorSquare (n:ℝ)⁻¹ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))) β q) :
    ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n := by
  have h := mixedDeriv_of_branches n (mixedDerivNonpos_zeroCenter_all_n n hn)
    (fun _ hc => mixedAt_of_uniform_interior n hn hc cert)
  have hr := rect_nonneg_of_deriv_nonpos n h
  exact ⟨conjectureE_allDim_m3_of_rect_nonneg n hn hr d,
    conjectureL_allDim_m3_of_rect_nonneg n hn hr d, conjectureL_allDim_3_n_of_rect_nonneg n hn hr d⟩

end RefinedBMV.AllNCubic
