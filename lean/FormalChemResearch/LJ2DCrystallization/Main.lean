module

public import FormalChemResearch.LJ2DCrystallization.Potential
public import FormalChemResearch.LJ2DCrystallization.UpstreamInterfaces
public import FormalChemResearch.LJ2DCrystallization.SharedCertificates
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Attainment
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Unique
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Attainment
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Attainment
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.Unconditional
public import FormalChemResearch.LJ2DCrystallization.Crystallization.FinalUnconditionalTheorem
public import FormalChemResearch.LJ2DCrystallization.Crystallization.FinalStage4CrystallizationTheorem
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ1DExactZeroGap

@[expose] public section

namespace FormalChemResearch.LJ2DCrystallization

/-!
# Two-dimensional untruncated Lennard-Jones monograph

Unified v4 development on `chemlib@v0.28.0`, `FormalChem@v0.6.2` and
`FormalChemResearch.Common`.

* Part I (`FiniteClusters.*`): global minimizers and `E(2) × S_N` rigidity
  uniqueness for `N = 4, 5, 6, 7`, with the exact rational `N = 7` energy
  `-149827467 / 11952857`.
* Part II (`SurfaceEnergy.*`): shell-resolved `O(√N)` surface-energy lower
  bounds for finite subsets of the fixed triangular lattice `a* A₂`
  (lattice-only scope).
* Part III (`Crystallization.*`): zero-oracle bulk lower bound, periodic
  global uniqueness at `a* A₂`, finite-`N` local crystallization, empirical
  Palm convergence, and the exact one-dimensional companion `-715/691`.

The shared potential is `FormalChemResearch.Common.ljPaper`; the bridges in
`Potential.lean` relate it to the Part I squared-distance and Part III
distance conventions.
-/

end FormalChemResearch.LJ2DCrystallization
