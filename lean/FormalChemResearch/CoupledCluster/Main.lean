module

public import FormalChemResearch.CoupledCluster.Complete
public import FormalChemResearch.CoupledCluster.Boundary.Slice
public import FormalChemResearch.CoupledCluster.Incidence.FiveTen
public import FormalChemResearch.CoupledCluster.Incidence.Projection
public import FormalChemResearch.CoupledCluster.SixVirtual
public import FormalChemResearch.CoupledCluster.Small
public import FormalChemResearch.CoupledCluster.Classification
public import FormalChemResearch.CoupledCluster.Support.Z411SupportClosure
public import FormalChemResearch.CoupledCluster.Ordered
public import FormalChemResearch.CoupledCluster.Graph
public import FormalChemResearch.CoupledCluster.Component
public import FormalChemResearch.CoupledCluster.Occupation
public import FormalChemResearch.CoupledCluster.Majorant
public import FormalChemResearch.CoupledCluster.Slice
public import FormalChemResearch.CoupledCluster.Truncation
public import FormalChemResearch.CoupledCluster.Witness0
public import FormalChemResearch.CoupledCluster.Witness6

public section
namespace FormalChemResearch.CoupledCluster
open Fibre

theorem z511_rank_B_ge_56_witness (K : Type*) [Field K] :
    ∃ (x : Base) (r : Fin 56 → Fin 60), OnBase x ∧
      ((z511FiberMatrix x).submatrix r r).det = 1 ∧
      ((z511FiberMatrix x).map (Int.castRingHom K)).rank = 56 :=
  ⟨Witness0.x, Witness0.rows, Witness0.on_base, Witness0.determinant, Witness0.rank K⟩

theorem z511_corank6_rank_B_ge_54_witness (K : Type*) [Field K] :
    ∃ (x : Base) (r : Fin 54 → Fin 60), OnBase x ∧
      ((z511FiberMatrix x).submatrix r r).det = 1 ∧
      ((z511FiberMatrix x).map (Int.castRingHom K)).rank = 54 :=
  ⟨Witness6.x, Witness6.rows, Witness6.on_base, Witness6.determinant, Witness6.rank K⟩

end FormalChemResearch.CoupledCluster
