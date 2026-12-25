module

public section
namespace FormalChemResearch.FancherHorowitz.ExternalSixState

/- External exact-arithmetic observations from Section 12. No theorem
in the research development imports or assumes these observations. -/
structure Census where
  connected : Nat
  minor : Nat
  rankExcluded : Nat
  certifiedByArcCount : List (Nat × Nat × Nat)
  remaining : Nat
  replays : Nat × Nat

def reported : Census :=
  ⟨7520, 3608, 844, [(8,21,21), (9,393,393), (10,1787,2350)], 563, (100768,14136)⟩

/-- A failed three-level search strategy, not a refutation of Conjecture C. -/
structure Obstruction where
  orbit : Nat
  branches : Nat
  deadEnds : Nat
  terminals : Nat
  terminalEnergies : List Int
  families : Nat
  bestEnergy : Int

def threeLevel : Obstruction := ⟨1722,7200,4320,2880,[-66,-10],13,170⟩

end FormalChemResearch.FancherHorowitz.ExternalSixState
