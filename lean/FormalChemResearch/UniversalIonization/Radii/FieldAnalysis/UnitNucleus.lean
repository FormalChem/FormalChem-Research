module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.FormDomain.CubeGradient
public import FormalChemResearch.UniversalIonization.Radii.Propagation.NuclearPotential

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/FieldAnalysis/UnitNucleus.lean (Apache-2.0). Imports narrowed. -/




namespace OAI

noncomputable section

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
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology
open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff
open scoped Classical
open scoped BigOperators ComplexConjugate
open scoped Classical
namespace Coulomb
noncomputable def unitNucleus (R : Space) : Nuclei 1 where
  nonempty := by decide
  position := fun _ => R
  distinct := Function.injective_of_subsingleton _
  charge := fun _ => 1
  charge_ge_one := fun _ => le_rfl

lemma attraction_unitNucleus (R x : Space) :
    attraction (unitNucleus R) x = coulombKernel (x-R) := by
  simp [attraction, unitNucleus]

lemma crossPotential_nuclear {m k : ℕ} (x : Configuration m) (y : Configuration k) :
    crossPotential x y = ∑ i : Fin m, nuclearPotential (unitNucleus (position x i)) y := by
  simp only [crossPotential,nuclearPotential,attraction_unitNucleus]
  congr 1
  funext i
  congr 1
  funext j
  exact coulombKernel_sub_comm _ _

lemma crossPotential_spin_integral {m k : ℕ} (x : Configuration m) (v : H1Vector k) :
    (∑ t : Spins k, ∫ y, crossPotential x y*‖v.value t y‖^2) =
      ∑ i : Fin m, nuclearEnergy (unitNucleus (position x i)) v := by
  have h (t : Spins k) (i : Fin m) : Integrable (fun y =>
      nuclearPotential (unitNucleus (position x i)) y*‖v.value t y‖^2) :=
    v.nuclear_integrable (unitNucleus (position x i)) t
  simp only [crossPotential_nuclear,Finset.sum_mul]
  simp_rw [integral_finsetSum _ (fun i _ => h _ i)]
  exact Finset.sum_comm

end Coulomb

end

end OAI
