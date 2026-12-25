module

public import FormalChemResearch.CoupledCluster.Boundary.Full
public import FormalChemResearch.CoupledCluster.Boundary.FourHole
public import FormalChemResearch.CoupledCluster.Boundary.Star

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial CCSD

theorem z511_non_equidimensional :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
    ∃ Q ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      P ≠ Q ∧ krullDim (zeroLocus ℂ P) = 80 ∧ krullDim (zeroLocus ℂ Q) = 79 := by
  obtain ⟨P,hP,_,hp⟩ := Full.component
  obtain ⟨Q,hQ,_,hq⟩ := FourHole.component
  exact ⟨P,hP,Q,hQ,fun e => by subst Q; omega,hp,hq⟩

theorem z511_krullDim_ge_80 : 80 ≤ krullDim (ccdZeroLocus 5 6) := by
  obtain ⟨P,hP,_,hp⟩ := Full.component
  rw [← hp]
  apply krullDim_mono
  intro x hx f hf
  exact zeroLocus_anti_mono hP.1.2 hx f (fun y hy => hy f hf)

theorem ccd_strict_excess_outside_six {d v : ℕ} (hd : 4 ≤ d) (hv : d ≤ v)
    (hne : ¬ CCD.six d (d+v)) :
    ccdVars d v - ccdQuads d v < krullDim (ccdZeroLocus d v) := by
  by_cases he : d = 5 ∧ v = 6
  · obtain ⟨rfl,rfl⟩ := he
    exact lt_of_lt_of_le (by decide) z511_krullDim_ge_80
  exact excess_of_star hd hv hne he

end FormalChemResearch.CoupledCluster.Ordered
