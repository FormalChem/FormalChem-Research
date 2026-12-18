import Chemlib.Kinetics.Network
import Chemlib.Kinetics.MassAction
import Chemlib.Dynamics.Flow
import Conjectures.EnzymeCRNT.CycleNetwork
import Conjectures.EnzymeCRNT.JoshiNguyenConj91
import Conjectures.EnzymeCRNT.CycleConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.JoshiNguyenConj91Full

open CycleNetwork
open scoped Topology

/-- Joshi–Nguyen Conjecture 9.1 for all positive cycle lengths and enzyme assignments.
For all positive rates, `CycleNetwork.cycleNetwork_existsUnique_posEquilibrium` gives a unique
positive equilibrium in every positive compatibility class. The uniqueness conjunct is explicit
to match the conjecture's phrasing and does not affect the equivalence. -/
theorem joshi_nguyen_conjecture_9_1_iff
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r)) :
    (∃ (k : Chemlib.Kinetics.Rates (CycleNetwork.CycleRxn m)),
      Chemlib.Kinetics.PosRates k ∧
      ∃ (xStar : CycleNetwork.CycleSpecies m r → ℝ),
        (CycleNetwork.cycleNetwork m r hm σ).IsPosEquilibrium k xStar ∧
        (∀ y, (CycleNetwork.cycleNetwork m r hm σ).PosCompatClass xStar y →
          (CycleNetwork.cycleNetwork m r hm σ).IsPosEquilibrium k y → y = xStar) ∧
        ∃ (x₀ : CycleNetwork.CycleSpecies m r → ℝ)
          (x : ℝ → CycleNetwork.CycleSpecies m r → ℝ),
          (CycleNetwork.cycleNetwork m r hm σ).ClosedCompatClass xStar x₀ ∧
          Chemlib.Dynamics.IsGlobalForwardSolution
            ((CycleNetwork.cycleNetwork m r hm σ).massActionVF k) x₀ x ∧
          (∀ t ≥ 0, (CycleNetwork.cycleNetwork m r hm σ).ClosedCompatClass xStar (x t)) ∧
          ¬ Filter.Tendsto x Filter.atTop (nhds xStar))
    ↔
    (∃ a : Fin r,
      2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m) := by
  constructor
  · rintro ⟨k, hk, xStar, hEq, _, x₀, x, _, hsol, hclosed, hfail⟩
    by_contra hnot
    exact hfail (CycleConvergence.cycleNetwork_global_convergence_of_not_shared_closed
      hk hnot hEq hsol hclosed)
  · intro hshared
    obtain ⟨k, hk, xStar, hEq, huniq, x₀, x, h₀, hsol, hpos, hfail⟩ :=
      JoshiNguyenConj91.joshi_nguyen_conjecture_9_1_sufficiency m r hm σ hshared
    exact ⟨k, hk, xStar, hEq, huniq, x₀, x, ⟨fun s => (h₀.1 s).le, h₀.2⟩, hsol,
      fun t ht => ⟨fun s => ((hpos t ht).1 s).le, (hpos t ht).2⟩, hfail⟩

end Conjectures.EnzymeCRNT.JoshiNguyenConj91Full
