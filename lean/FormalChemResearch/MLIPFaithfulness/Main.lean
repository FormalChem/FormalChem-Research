module
public import FormalChemResearch.MLIPFaithfulness.Benchmark
public import FormalChemResearch.MLIPFaithfulness.Counterexamples
public import FormalChemResearch.MLIPFaithfulness.HER
public import FormalChemResearch.MLIPFaithfulness.Inertia
public import FormalChemResearch.MLIPFaithfulness.PhysicalDRC
public import FormalChemResearch.MLIPFaithfulness.RankingExamples

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

/-- A positive observed margin also rules out a reversed ordering for any single
shared set of feasible predictions within the measurement tolerances. -/
theorem observedOrder {I : Type*} (f obs tol : I → ℝ) (i k : I)
    (m : tol i + tol k < obs k - obs i)
    (h : ∀ j, FormalChem.Composition.ExperimentalFalsification.DeviationBound
      (tol j) (obs j) (f j)) : f i < f k := by
  apply orderOfGap _ _ m
  · rw [abs_sub_comm]; exact h i
  · rw [abs_sub_comm]; exact h k
