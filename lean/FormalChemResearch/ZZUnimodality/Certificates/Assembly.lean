module

public import FormalChemResearch.ZZUnimodality.Certificates.Data0
public import FormalChemResearch.ZZUnimodality.Certificates.Data1
public import FormalChemResearch.ZZUnimodality.Certificates.Data2
public import FormalChemResearch.ZZUnimodality.Certificates.Data3
public import FormalChemResearch.ZZUnimodality.Certificates.Data4
public import FormalChemResearch.ZZUnimodality.Certificates.Data5
public import FormalChemResearch.ZZUnimodality.Certificates.Data6
public import FormalChemResearch.ZZUnimodality.Certificates.Data7
public import FormalChemResearch.ZZUnimodality.Certificates.Data8

@[expose] public section
namespace FormalChemResearch.ZZ.Certificate

def variance : List Panel :=
  [panel0, panel1, panel2, panel3, panel4, panel5, panel6, panel7, panel8,
   panel9, panel10, panel11, panel12, panel13, panel14, panel15, panel16]

def panels := variance ++ [panel17]

theorem counts : panels.length = 18 ∧ (variance.map (·.data.length)).sum = 8737 ∧
    panel17.data.length = 990 ∧ (panels.map (·.data.length)).sum = 9727 := by
  decide +kernel

theorem allChecked : ∀ p ∈ panels, checked p = true := by
  simp only [panels, variance, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17]
  simp

theorem floors {p : Panel} (hp : p ∈ panels) {b : Box} (hb : b ∈ p.cells) :
    0 < b.full := positive (allChecked p hp) hb

end FormalChemResearch.ZZ.Certificate
