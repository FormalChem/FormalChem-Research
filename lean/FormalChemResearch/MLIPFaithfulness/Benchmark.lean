module
public import Mathlib

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

/-- Metadata only. Trial counts and numerical outcomes do not enter the transfer proofs. -/
structure SyntheticRun where
  sourceDOI : String
  rng : String
  seed : Nat
  trialsPerGroupPerRadius : Nat
  gridIntervals : Nat
  radiusEV : Float
  accepted : Nat
  reversalsAmongAccepted : Nat
