import ContinuumLimit
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

namespace RefinedBMV.Phase5R5

open Matrix NormedSpace Phase5R3 Phase5R3.Mirror Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology NNReal
noncomputable section

def E4 (n : ℕ) : Prop :=
  ∀ A B : Mat 3, A.PosSemidef → B.IsHermitian →
    (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (wordAvg n 4 A B).re

def C4 : Prop :=
  ∀ H B : Mat 3, H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B

theorem quartic_continuous {n : ℕ} (hn : 1 ≤ n) (B : Mat 3) :
    ContinuousOn (fun A : Mat 3 => defect n 4 A B) {A | 0 ≤ A} := by
  let r : ℝ≥0 := ⟨(n : ℝ) / (4 : ℕ), by positivity⟩
  have hr : 0 < r := by
    have hn' : 0 < n := hn
    change (0 : ℝ) < (n : ℝ) / (4 : ℕ)
    positivity
  have hc : ContinuousOn (fun A : Mat 3 => A ^ ((n : ℝ) / (4 : ℕ))) {A | 0 ≤ A} := by
    change ContinuousOn (fun A : Mat 3 => A ^ (r : ℝ)) _
    simp_rw [← CFC.nnrpow_eq_rpow hr]
    exact CFC.continuousOn_nnrpow r
  have hf : Continuous (fun Y : Mat 3 => ((Y * B) ^ 4).trace.re) := by fun_prop
  exact (Complex.continuous_re.comp (wordAvg_continuous B n 4)).continuousOn.sub
    (hf.comp_continuousOn hc)

theorem singular_closure {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ A B : Mat 3, A.PosDef → B.IsHermitian → 0 ≤ defect n 4 A B) : E4 n := by
  intro A B ha hb
  let u := fun t : ℝ => A + t • (1 : Mat 3)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 A) := by
    simpa [u] using (show Continuous u by unfold u; fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), (u t).PosDef := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show u t = t • 1 + A from add_comm _ _]
    exact (Matrix.PosDef.one.smul (show 0 < t from ht)).add_posSemidef ha
  have ht : Tendsto u (𝓝[>] 0) (𝓝[{A : Mat 3 | 0 ≤ A}] A) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, hp.mono fun _ hx =>
      Matrix.nonneg_iff_posSemidef.mpr hx.posSemidef⟩
  have he := (quartic_continuous hn B A (Matrix.nonneg_iff_posSemidef.mpr ha)).tendsto.comp ht
  have h0 : 0 ≤ defect n 4 A B := ge_of_tendsto he (hp.mono fun _ hx => h _ B hx hb)
  simpa [defect] using sub_nonneg.mp h0

theorem continuum_of_finite (h : ∀ n, 1 ≤ n → E4 n) : C4 := by
  intro H B hH hB
  refine ge_of_tendsto (defect_limit 4 H B hH) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := h n hn _ B (exp_scaled_posDef H hH ((n : ℝ)⁻¹)).posSemidef hB
  simpa [defect] using sub_nonneg.mpr he

end
end RefinedBMV.Phase5R5
