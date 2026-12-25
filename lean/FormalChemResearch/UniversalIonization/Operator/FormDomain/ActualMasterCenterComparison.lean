module

public import FormalChemResearch.UniversalIonization.Operator.Variational.Slices
public import FormalChemResearch.UniversalIonization.Operator.FormDomain.CoulombCoercivity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Adapted from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombIonization/FormDomain/ActualMasterCenterComparison.lean (Apache-2.0). Excerpt containing the Sobolev membership proof. -/



namespace OAI.CoulombAtom

open MeasureTheory

lemma graphFormVector_sobolev {N : ℕ} (F : fermionGraph N) :
    SobolevFermion (graphFormVector F) := by
  refine ⟨fun s => Lp.memLp _, fun s i a => Lp.memLp _, ?_, ?_⟩
  · intro s i a
    exact (mem_weakGraph _ _).mp (F.val s).property (i,a)
  · intro π s
    exact (mem_fermionSpace_ae _).mp (fermionGraphValue N F).property π s

end OAI.CoulombAtom
