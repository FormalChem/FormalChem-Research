import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Sector
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.SpectralTheory.StrictBinding
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.SpectralTheory.AmbientEigen

namespace W4Ionization.RealHamiltonian

open OAI OAI.CoulombAtom MeasureTheory
attribute [local irreducible] H E fermionGraph fermionGraphValue graphFormVector
  Coulomb.formPair Coulomb.massPair Coulomb.form Coulomb.sectorFormBottom

set_option maxHeartbeats 800000 in
/-- A single normalized minimizing state in flat Sobolev coordinates and
in the operator graph, with the weak equation against all ambient tests. -/
theorem strict_binding_ground_state (Z : ℕ) (hZ : 1 ≤ Z) (N : ℕ) (hN : 1 ≤ N)
    (hg : E Z N < E Z (N - 1)) :
    ∃ (u : Coulomb.H1Vector N) (F : fermionGraph N),
      Coulomb.Antisymmetric u ∧ Coulomb.mass u = 1 ∧
      (∀ s, (graphFormVector F).value s =ᵐ[volume] NeutralAtom.fromH1Wave u s) ∧
      ‖fermionGraphValue N F‖ ^ 2 = 1 ∧
      (fermionGraphValue N F, (E Z N : ℂ) • fermionGraphValue N F) ∈ (H Z N).graph ∧
      ∀ v : Coulomb.H1Vector N, Coulomb.formPair (Coulomb.atom Z hZ) u v =
        E Z N * Coulomb.massPair u v := by
  have he : Coulomb.sectorFormBottom (Coulomb.atom Z hZ) N <
      Coulomb.sectorFormBottom (Coulomb.atom Z hZ) (N-1) := calc
    _ = (E Z N : EReal) := (E_eq_sectorFormBottom Z N hZ).symm
    _ < (E Z (N-1) : EReal) := EReal.coe_lt_coe_iff.mpr hg
    _ = _ := E_eq_sectorFormBottom Z (N-1) hZ
  obtain ⟨u, ha, hm, hmin⟩ := OAI.Coulomb.atom_strict_binding_attained Z hZ (n := N) hN he
  obtain ⟨F, hrep, hn, hgraph⟩ := graph_of_sector_minimizer Z N hZ u ha hm hmin
  have hu : Coulomb.form (Coulomb.atom Z hZ) u = E Z N := EReal.coe_eq_coe_iff.mp (hmin.trans (E_eq_sectorFormBottom Z N hZ).symm)
  refine ⟨u, F, ha, hm, hrep, hn, hgraph, fun v => ?_⟩
  exact (Coulomb.sector_minimizer_ambient_eigen Z hZ u ha hm hmin v).trans
    (congrArg (· * Coulomb.massPair u v) hu)

theorem real_eigen_of_lt_threshold (Z : ℕ) (hZ : 1 ≤ Z) (N : ℕ) (hN : 1 ≤ N)
    (hg : E Z N < E Z (N - 1)) : HasEigenLeThreshold Z N := by
  obtain ⟨_, F, _, _, _, hn, hgraph, _⟩ := strict_binding_ground_state Z hZ N hN hg
  refine ⟨E Z N, real_hvz_mono Z N hN, fermionGraphValue N F, ?_, hgraph⟩
  intro hz
  simp [hz] at hn

end W4Ionization.RealHamiltonian
