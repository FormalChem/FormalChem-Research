module

public import FormalChemResearch.ZZUnimodality.BlockGraph

@[expose] public section
namespace FormalChemResearch.ZZ

/-- Open problem for systems outside the dual-tree class. -/
def PericondensedUnimodality : Prop :=
  ∀ H : System, IsBenzenoid H → ¬Catacondensed H → Unimodal (zzPoly H)

end FormalChemResearch.ZZ
