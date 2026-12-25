module

public import FormalChemResearch.ZZUnimodality.Certificates.Check0L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check0L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check0L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check0L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check0L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check1L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check2L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check3L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check4L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check5L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check6L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check7L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check8L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check9L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check10L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check11L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check11L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check11L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check11L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check11L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check12L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check12L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check12L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check12L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check12L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check13L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check13L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check13L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check13L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check13L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check14L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check14L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check14L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check14L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check14L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check15L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check15L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check15L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check15L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check15L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check16L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check16L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check16L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check16L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check16L8
public import FormalChemResearch.ZZUnimodality.Certificates.Check17L0
public import FormalChemResearch.ZZUnimodality.Certificates.Check17L1
public import FormalChemResearch.ZZUnimodality.Certificates.Check17L2
public import FormalChemResearch.ZZUnimodality.Certificates.Check17L4
public import FormalChemResearch.ZZUnimodality.Certificates.Check17L8

@[expose] public section
namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure

def tile (p : Sheet) := encloses p (vacant::p.cells) (vacant::p.cells) p.lo p.hi

theorem joinLengths (p : Sheet) (l0 : tile p 0 0) (l1 : tile p 1 1)
    (l2 : tile p 2 3) (l4 : tile p 4 7) (l8 : tile p 8 16) : tile p 0 16 :=
  bisectL _ _ _ _ _ 0 7 16
    (bisectL _ _ _ _ _ 0 3 7
      (bisectL _ _ _ _ _ 0 1 3 (bisectL _ _ _ _ _ 0 0 1 l0 l1) l2) l4) l8

theorem allTiles : ∀ p ∈ sheets, tile p 0 16 := by
  simp only [sheets, Certificate.panels, Certificate.variance, List.map_append,
    List.map_cons, List.map_nil, List.forall_mem_append, List.forall_mem_cons]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩,?_,by simp⟩
  · exact joinLengths _ panel0L0R0 panel0L1R1 panel0L2R3 panel0L4R7 panel0L8R16
  · exact joinLengths _ panel1L0R0 panel1L1R1 panel1L2R3 panel1L4R7 panel1L8R16
  · exact joinLengths _ panel2L0R0 panel2L1R1 panel2L2R3 panel2L4R7 panel2L8R16
  · exact joinLengths _ panel3L0R0 panel3L1R1 panel3L2R3 panel3L4R7 panel3L8R16
  · exact joinLengths _ panel4L0R0 panel4L1R1 panel4L2R3 panel4L4R7 panel4L8R16
  · exact joinLengths _ panel5L0R0 panel5L1R1 panel5L2R3 panel5L4R7 panel5L8R16
  · exact joinLengths _ panel6L0R0 panel6L1R1 panel6L2R3 panel6L4R7 panel6L8R16
  · exact joinLengths _ panel7L0R0 panel7L1R1 panel7L2R3 panel7L4R7 panel7L8R16
  · exact joinLengths _ panel8L0R0 panel8L1R1 panel8L2R3 panel8L4R7 panel8L8R16
  · exact joinLengths _ panel9L0R0 panel9L1R1 panel9L2R3 panel9L4R7 panel9L8R16
  · exact joinLengths _ panel10L0R0 panel10L1R1 panel10L2R3 panel10L4R7 panel10L8R16
  · exact joinLengths _ panel11L0R0 panel11L1R1 panel11L2R3 panel11L4R7 panel11L8R16
  · exact joinLengths _ panel12L0R0 panel12L1R1 panel12L2R3 panel12L4R7 panel12L8R16
  · exact joinLengths _ panel13L0R0 panel13L1R1 panel13L2R3 panel13L4R7 panel13L8R16
  · exact joinLengths _ panel14L0R0 panel14L1R1 panel14L2R3 panel14L4R7 panel14L8R16
  · exact joinLengths _ panel15L0R0 panel15L1R1 panel15L2R3 panel15L4R7 panel15L8R16
  · exact joinLengths _ panel16L0R0 panel16L1R1 panel16L2R3 panel16L4R7 panel16L8R16
  · exact joinLengths _ panel17L0R0 panel17L1R1 panel17L2R3 panel17L4R7 panel17L8R16

end FormalChemResearch.ZZ.Interval
