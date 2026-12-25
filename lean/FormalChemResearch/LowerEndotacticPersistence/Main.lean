module

public import FormalChemResearch.LowerEndotacticPersistence.Geometry
public import FormalChemResearch.LowerEndotacticPersistence.Integral
public import FormalChemResearch.LowerEndotacticPersistence.GMAS
public import FormalChemResearch.LowerEndotacticPersistence.Escape
public import FormalChemResearch.LowerEndotacticPersistence.Explosion
public import FormalChemResearch.LowerEndotacticPersistence.Stability
public import FormalChemResearch.LowerEndotacticPersistence.Attraction

public section

namespace LowerEndotacticPersistence
open Set Filter MeasureTheory Topology Chemlib.Dynamics Chemlib.Kinetics
open LowerEndotacticPersistence.Affine

/-- Uniform persistence with the integral definition and explicit initial data. -/
theorem uniform_persistence_integral {n : ℕ} {R : Type*} [Fintype R]
    (N : Network (Fin n) R) (hN : N.IsLowerEndotactic)
    {a b M δ : ℝ} (ha : 0 < a) (hM : 0 < M) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℝ → R → ℝ) (x₀ : Vec n) (x : ℝ → Vec n), RateBox a b k →
      (∀ i, x₀ i ∈ Icc δ M) → x 0 = x₀ → (∀ t ≥ 0, IsPos (x t)) →
      (∀ T ≥ 0, ∀ i, IntervalIntegrable (fun t => N.field (k t) (x t) i) volume 0 T ∧
        x T i = x₀ i + ∫ t in (0:ℝ)..T, N.field (k t) (x t) i) →
      (∀ t ≥ 0, ∀ i, x t i ≤ M) → ∀ t ≥ 0, ∀ i, ε ≤ x t i := by
  obtain ⟨ε,he,h⟩ := uniform_persistence_of_lowerEndotactic_caratheodory N hN (b := b) ha hM hd
  refine ⟨ε,he,?_⟩
  rintro k _ x hk hi rfl hp hint
  exact h k x hk ((integral_iff N k x).mpr ⟨hp,hint⟩) (fun i => (hi i).1)

theorem blowup_estimate {T : ℝ} (ht : 0 ≤ T) {z v : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < z t) (hi : z 0 = 4)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (v t) t)
    (hv : ∀ t ∈ Ioo 0 T, z t ^ 2 ≤ v t) : T < 1/4 := by
  have cmp := (reciprocal_bound ht hz hp hd hv).2
  simpa [hi] using cmp

theorem blowup3D_open_basin :
    ∃ U : Set (Vec 3), IsOpen U ∧ 1 ∈ U ∧ ∀ p ∈ U, IsPos p ∧
      HasForwardContinuation field3D p ∧
      ∀ u, IsGlobalForwardSolution field3D p u → Tendsto u atTop (𝓝 1) := by
  obtain ⟨δ,hd,h⟩ := blowup3D_local_stability.2.2.2
  have hr := lt_min hd (show (0:ℝ) < 1 by norm_num)
  refine ⟨Metric.ball 1 (min δ 1),Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
  intro p hp
  have b := lt_min_iff.mp (Metric.mem_ball.mp hp)
  refine ⟨?_,h p (mem_univ _) b.1⟩
  intro i
  have hi := (dist_pi_lt_iff zero_lt_one).mp b.2 i
  rw [Real.dist_eq,Pi.one_apply,abs_lt] at hi
  linarith

end LowerEndotacticPersistence
