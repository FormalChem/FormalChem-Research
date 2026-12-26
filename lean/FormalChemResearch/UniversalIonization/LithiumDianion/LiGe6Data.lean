module

public import FormalChemResearch.UniversalIonization.SecondPeriod.GeneralRiccati

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open AtomicIonization.SecondPeriod.GeneralRiccati

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def liGe6_S0 : RiccatiCert 3 (1 / 2) where
  ell := 0
  tau := (-5 / 2)
  cuts := []
  tailAlpha := (-5 / 12)
  reciprocal := true
  knots := [
    (0, (-3)),
    ((3 / 47), (-140 / 47)),
    ((18 / 71), (-145 / 52)),
    ((40 / 43), (-89 / 51)),
    ((161 / 123), (-73 / 56)),
    ((37 / 23), (-53 / 52)),
    ((122 / 63), (-40 / 53)),
    (2, (-17 / 24))
  ]

theorem liGe6_S0_valid : RiccatiCertValid liGe6_S0 := by
  exact riccatiCertValid_of_check liGe6_S0 (by decide +kernel)

def liGe6_S1 : RiccatiCert 3 (1 / 2) where
  ell := 0
  tau := (-4 / 5)
  cuts := [(61 / 80)]
  tailAlpha := (31 / 40)
  reciprocal := true
  knots := [
    (0, (-103 / 61)),
    ((15 / 152), (-53 / 31)),
    ((15 / 32), (-63 / 41)),
    ((61 / 80), (-80 / 61)),
    ((65 / 48), (-56 / 59)),
    ((161 / 58), (-21 / 40)),
    (4, (-15131 / 41440))
  ]

theorem liGe6_S1_valid : RiccatiCertValid liGe6_S1 := by
  exact riccatiCertValid_of_check liGe6_S1 (by decide +kernel)

def liGe6_P0 : RiccatiCert 3 (1 / 2) where
  ell := 1
  tau := (-4 / 5)
  cuts := []
  tailAlpha := (46 / 35)
  reciprocal := true
  knots := [
    (0, (-3 / 2)),
    ((5 / 83), (-131 / 88)),
    ((1 / 4), (-59 / 43)),
    ((34 / 35), (-12 / 17)),
    (1, (-24 / 35))
  ]

theorem liGe6_P0_valid : RiccatiCertValid liGe6_P0 := by
  exact riccatiCertValid_of_check liGe6_P0 (by decide +kernel)

end AtomicIonization.LithiumDianion
