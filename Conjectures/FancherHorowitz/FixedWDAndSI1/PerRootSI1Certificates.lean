import Conjectures.FancherHorowitz.FixedWDAndSI1.G5Certificates
import Conjectures.FancherHorowitz.FixedWDAndSI1.H58Certificates
import Conjectures.FancherHorowitz.FixedWDAndSI1.K4Certificates
import Conjectures.FancherHorowitz.FixedWDAndSI1.Cycle6Certificates
import Conjectures.FancherHorowitz.FixedWDAndSI1.K23Certificates

/-! SI Theorem 1 for five explicit graphs. Each graph provides an injective
enumeration of all unique families and an integer normal for every index. -/

namespace FancherHorowitz.FixedWDAndSI1

theorem perRootSI1_642 :
    CertifiedSI1 G_n5 12 ∧ CertifiedSI1 H58.graph 12 ∧
    CertifiedSI1 (completeDigraph 4) 346 ∧ CertifiedSI1 Cycle6.graph 8 ∧
    CertifiedSI1 FancherHorowitz.K23 264 :=
  ⟨G5.si1, H58.si1, K4.si1, Cycle6.si1, K23.si1⟩

end FancherHorowitz.FixedWDAndSI1
