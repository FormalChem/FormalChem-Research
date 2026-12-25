module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.FormDomain.SmoothCompact

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/FormDomain/CubeGradient.lean (Apache-2.0). Imports narrowed. -/



namespace OAI

section
section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical NNReal ComplexConjugate
open MeasureTheory Set Filter
open scoped ENNReal NNReal
open MeasureTheory Set Filter
open scoped ENNReal NNReal
open MeasureTheory Set
open scoped BigOperators ENNReal Classical NNReal ComplexConjugate
open MeasureTheory Set
open scoped BigOperators ENNReal Classical NNReal ComplexConjugate
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
namespace Coulomb

lemma positionCLM_single {n : ℕ} (i j : Fin n) (b : Fin 3) :
    positionCLM j (EuclideanSpace.single (i,b) 1) =
      if j = i then EuclideanSpace.single b 1 else 0 := by
  ext c
  by_cases h : j = i
  · subst j
    simp [positionCLM]
  · simp [positionCLM, h]

end Coulomb

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology

end
end

end OAI
