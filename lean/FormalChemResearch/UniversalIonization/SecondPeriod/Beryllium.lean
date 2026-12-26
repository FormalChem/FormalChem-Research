module

public import FormalChemResearch.BeIonization.Certificate.RiccatiData
public import FormalChemResearch.BeIonization.Reduction.Screen
public import FormalChemResearch.UniversalIonization.SecondPeriod.GeneralRiccati
public import FormalChemResearch.UniversalIonization.SecondPeriod.SlaterTrials

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod.Beryllium

open GeneralRiccati BeIonization.RiccatiData

/-- Recheck the companion study's knots with the charge-indexed checker. -/
def atFour (s : BeIonization.RadialRiccati.RiccatiCert) : RiccatiCert 4 (1/2) :=
  ⟨s.ell, s.tau, s.cuts, s.tailAlpha, s.knots, false⟩

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

theorem validS0 : RiccatiCertValid (atFour certS0) :=
  riccatiCertValid_of_check _ (by decide +kernel)

theorem validS1 : RiccatiCertValid (atFour certS1) :=
  riccatiCertValid_of_check _ (by decide +kernel)

theorem validS2 : RiccatiCertValid (atFour certS2) :=
  riccatiCertValid_of_check _ (by decide +kernel)

theorem validP0 : RiccatiCertValid (atFour certP0) :=
  riccatiCertValid_of_check _ (by decide +kernel)

def trial : SlaterTrials.Trial := ⟨4,1,1⟩

theorem upper : trial.energy 4 ≤ -(289/20) := by decide +kernel

end AtomicIonization.SecondPeriod.Beryllium
