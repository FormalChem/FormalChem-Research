module

public import FormalChemResearch.ZZUnimodality.Benzene
public import FormalChemResearch.ZZUnimodality.Certificates.Closure
public import FormalChemResearch.ZZUnimodality.CombTheorems
public import FormalChemResearch.ZZUnimodality.Darroch
public import FormalChemResearch.ZZUnimodality.DualTree
public import FormalChemResearch.ZZUnimodality.Enumeration
public import FormalChemResearch.ZZUnimodality.Gap
public import FormalChemResearch.ZZUnimodality.Pericondensed
public import FormalChemResearch.ZZUnimodality.MarkedCovers
public import FormalChemResearch.ZZUnimodality.Analysis.SmallGraphs
public import FormalChemResearch.ZZUnimodality.Certificates.Bridge
public import FormalChemResearch.ZZUnimodality.Examples.Pinned
public import FormalChemResearch.ZZUnimodality.Examples.Forest
public import FormalChemResearch.ZZUnimodality.Examples.SellittoCensus
public import FormalChemResearch.ZZUnimodality.Unconditional

public section
namespace FormalChemResearch.ZZ

/-- The case outside the dual-tree class remains open. -/
theorem benzenoid_unimodality_iff_pericondensed :
    (∀ H : System, IsBenzenoid H → Unimodal (zzPoly H)) ↔ PericondensedUnimodality := by
  refine ⟨fun h H hh _ => h H hh, ?_⟩
  intro pericondensed H hh
  by_cases ht : Catacondensed H
  · exact catacondensed_zzPoly_unimodal_unconditional ht
  · exact pericondensed H hh ht

end FormalChemResearch.ZZ
