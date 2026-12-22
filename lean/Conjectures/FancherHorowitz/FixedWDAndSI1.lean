import Conjectures.FancherHorowitz.FixedWDAndSI1.ClasswiseGate
import Conjectures.FancherHorowitz.FixedWDAndSI1.Exposure
import Conjectures.FancherHorowitz.FixedWDAndSI1.PerRootSI1Certificates
import Conjectures.FancherHorowitz.FixedWDAndSI1.SupportLocalization
import Conjectures.FancherHorowitz.FixedWDAndSI1.K5OrbitalSI1
import Conjectures.FancherHorowitz.FixedWDAndSI1.AllNSI1

namespace FancherHorowitz.FixedWDAndSI1

/-- Fancher–Horowitz SI-1 for every finite directed multigraph, with no bound
on the number of vertices: combine `multiSI1_of_underlying` with `all_N_si1`. -/
theorem all_N_multiSI1 {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : MultiDigraph N C) : MultiSI1 M :=
  multiSI1_of_underlying fun σ => all_N_si1 M.underlying σ

end FancherHorowitz.FixedWDAndSI1
