module

public import Chemlib.Kinetics.ReactionNetworkInstances
public import Chemlib.Kinetics.DeficiencyZeroTheorem
public import Chemlib.Kinetics.ChemicalMasterEquation
public import Chemlib.Kinetics.DetailedBalance
public import Chemlib.Kinetics.EquilibriumFromKinetics
public import Chemlib.Dynamics.Flow
public import Chemlib.Dynamics.LaSalle
public import Chemlib.Biochemistry.HaldaneRelationReversibleKinetics
public import FormalChem.Kinetics.EnzymeInhibition
public import FormalChem.Kinetics.OscillatoryInstability
public import FormalChem.Biochemistry.QSSA
public import FormalChem.Dynamics.GlobalAttractor
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics

variable {m r : ℕ}

abbrev Species (m r : ℕ) := Fin m ⊕ Fin m ⊕ Fin r
abbrev Assignment (m r : ℕ) := Fin m → Option (Fin r)

def Shared (σ : Assignment m r) : Prop :=
  ∃ a, 2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
    (Finset.univ.filter fun i => σ i = some a).card < m

-- Canonicalize identical product and binding complexes before numbering them.
def endpoint [NeZero m] (σ : Assignment m r) (z : Fin m × Fin 3) : Species m r → ℕ :=
  let i := z.1
  let j := if z.2 = 2 then i + 1 else i
  if z.2 = 1 then Pi.single (.inr (.inl i)) 1
  else Pi.single (.inl j) 1 + (σ i).elim 0 (fun a => Pi.single (.inr (.inr a)) 1)

variable [NeZero m]

abbrev Complexes (σ : Assignment m r) := ↥(Finset.univ.image (endpoint σ))

def label (σ : Assignment m r) (z : Fin m × Fin 3) : Complexes σ :=
  ⟨endpoint σ z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def cycleNetwork (σ : Assignment m r) :
    ReactionNetwork (Species m r) (Fin (Fintype.card (Complexes σ))) (Fin (m * 3)) where
  complexVec c := ((Fintype.equivFin (Complexes σ)).symm c).val
  source j :=
    let z := finProdFinEquiv.symm j
    Fintype.equivFin _ (label σ (z.1, if z.2 = 0 then 0 else 1))
  target j :=
    let z := finProdFinEquiv.symm j
    Fintype.equivFin _ (label σ (z.1, if z.2 = 1 then 0 else if z.2 = 2 then 2 else 1))

def ratedCycle (σ : Assignment m r) (k : Rates (Fin (m * 3))) (hk : PosRates k) :
    RatedNetwork (Species m r) (Fintype.card (Complexes σ)) (m * 3) :=
  ⟨cycleNetwork σ, k, hk⟩
