import BoxHardAxisHBetaPart0
import BoxHardAxisHBetaPart1
import BoxHardAxisHBetaPart2
import BoxHardAxisHBetaPart3
import BoxHardAxisHQPart0
import BoxInputH

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def BoxHardAxisHBetaLabels : List BoxQLabel := [BoxHardAxisHBeta0Label, BoxHardAxisHBeta1Label, BoxHardAxisHBeta2Label, BoxHardAxisHBeta3Label, BoxHardAxisHBeta4Label, BoxHardAxisHBeta5Label, BoxHardAxisHBeta6Label, BoxHardAxisHBeta7Label, BoxHardAxisHBeta8Label, BoxHardAxisHBeta9Label, BoxHardAxisHBeta10Label, BoxHardAxisHBeta11Label, BoxHardAxisHBeta12Label, BoxHardAxisHBeta13Label, BoxHardAxisHBeta14Label, BoxHardAxisHBeta15Label, BoxHardAxisHBeta16Label, BoxHardAxisHBeta17Label, BoxHardAxisHBeta18Label, BoxHardAxisHBeta19Label, BoxHardAxisHBeta20Label]
theorem BoxHardAxisHBetaLabelsCover : ∀ a ∈ boxInputH, a.bLabel ∈ BoxHardAxisHBetaLabels := by decide +kernel
def BoxHardAxisHBetaV (a : BoxQLabel) : Array Int :=
  if a = BoxHardAxisHBeta0Label then BoxHardAxisHBeta0V else
  if a = BoxHardAxisHBeta1Label then BoxHardAxisHBeta1V else
  if a = BoxHardAxisHBeta2Label then BoxHardAxisHBeta2V else
  if a = BoxHardAxisHBeta3Label then BoxHardAxisHBeta3V else
  if a = BoxHardAxisHBeta4Label then BoxHardAxisHBeta4V else
  if a = BoxHardAxisHBeta5Label then BoxHardAxisHBeta5V else
  if a = BoxHardAxisHBeta6Label then BoxHardAxisHBeta6V else
  if a = BoxHardAxisHBeta7Label then BoxHardAxisHBeta7V else
  if a = BoxHardAxisHBeta8Label then BoxHardAxisHBeta8V else
  if a = BoxHardAxisHBeta9Label then BoxHardAxisHBeta9V else
  if a = BoxHardAxisHBeta10Label then BoxHardAxisHBeta10V else
  if a = BoxHardAxisHBeta11Label then BoxHardAxisHBeta11V else
  if a = BoxHardAxisHBeta12Label then BoxHardAxisHBeta12V else
  if a = BoxHardAxisHBeta13Label then BoxHardAxisHBeta13V else
  if a = BoxHardAxisHBeta14Label then BoxHardAxisHBeta14V else
  if a = BoxHardAxisHBeta15Label then BoxHardAxisHBeta15V else
  if a = BoxHardAxisHBeta16Label then BoxHardAxisHBeta16V else
  if a = BoxHardAxisHBeta17Label then BoxHardAxisHBeta17V else
  if a = BoxHardAxisHBeta18Label then BoxHardAxisHBeta18V else
  if a = BoxHardAxisHBeta19Label then BoxHardAxisHBeta19V else
  BoxHardAxisHBeta20V

def BoxHardAxisHBetaM (a : BoxQLabel) : Array Int :=
  if a = BoxHardAxisHBeta0Label then BoxHardAxisHBeta0M else
  if a = BoxHardAxisHBeta1Label then BoxHardAxisHBeta1M else
  if a = BoxHardAxisHBeta2Label then BoxHardAxisHBeta2M else
  if a = BoxHardAxisHBeta3Label then BoxHardAxisHBeta3M else
  if a = BoxHardAxisHBeta4Label then BoxHardAxisHBeta4M else
  if a = BoxHardAxisHBeta5Label then BoxHardAxisHBeta5M else
  if a = BoxHardAxisHBeta6Label then BoxHardAxisHBeta6M else
  if a = BoxHardAxisHBeta7Label then BoxHardAxisHBeta7M else
  if a = BoxHardAxisHBeta8Label then BoxHardAxisHBeta8M else
  if a = BoxHardAxisHBeta9Label then BoxHardAxisHBeta9M else
  if a = BoxHardAxisHBeta10Label then BoxHardAxisHBeta10M else
  if a = BoxHardAxisHBeta11Label then BoxHardAxisHBeta11M else
  if a = BoxHardAxisHBeta12Label then BoxHardAxisHBeta12M else
  if a = BoxHardAxisHBeta13Label then BoxHardAxisHBeta13M else
  if a = BoxHardAxisHBeta14Label then BoxHardAxisHBeta14M else
  if a = BoxHardAxisHBeta15Label then BoxHardAxisHBeta15M else
  if a = BoxHardAxisHBeta16Label then BoxHardAxisHBeta16M else
  if a = BoxHardAxisHBeta17Label then BoxHardAxisHBeta17M else
  if a = BoxHardAxisHBeta18Label then BoxHardAxisHBeta18M else
  if a = BoxHardAxisHBeta19Label then BoxHardAxisHBeta19M else
  BoxHardAxisHBeta20M

theorem BoxHardAxisHBetaLookup (k : Fin 19) : ∀ a ∈ BoxHardAxisHBetaLabels, (BoxHardAxisHBetaV a)[k.val]?.getD 0 = a.jet 18 k.val 48 ((1 <<< 608 : Nat):Int) ∧ (BoxHardAxisHBetaM a)[k.val]?.getD 0 = a.mass 18 k.val 48 := by
  simp only [BoxHardAxisHBetaLabels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · exact ⟨(BoxHardAxisHBeta0Check k).1.symm,(BoxHardAxisHBeta0Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta1Check k).1.symm,(BoxHardAxisHBeta1Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta2Check k).1.symm,(BoxHardAxisHBeta2Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta3Check k).1.symm,(BoxHardAxisHBeta3Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta4Check k).1.symm,(BoxHardAxisHBeta4Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta5Check k).1.symm,(BoxHardAxisHBeta5Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta6Check k).1.symm,(BoxHardAxisHBeta6Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta7Check k).1.symm,(BoxHardAxisHBeta7Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta8Check k).1.symm,(BoxHardAxisHBeta8Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta9Check k).1.symm,(BoxHardAxisHBeta9Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta10Check k).1.symm,(BoxHardAxisHBeta10Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta11Check k).1.symm,(BoxHardAxisHBeta11Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta12Check k).1.symm,(BoxHardAxisHBeta12Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta13Check k).1.symm,(BoxHardAxisHBeta13Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta14Check k).1.symm,(BoxHardAxisHBeta14Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta15Check k).1.symm,(BoxHardAxisHBeta15Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta16Check k).1.symm,(BoxHardAxisHBeta16Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta17Check k).1.symm,(BoxHardAxisHBeta17Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta18Check k).1.symm,(BoxHardAxisHBeta18Check k).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHBeta19Check k).1.symm,(BoxHardAxisHBeta19Check k).2.symm⟩
  exact ⟨(BoxHardAxisHBeta20Check k).1.symm,(BoxHardAxisHBeta20Check k).2.symm⟩

def BoxHardAxisHQLabels : List BoxQLabel := [BoxHardAxisHQ0Label, BoxHardAxisHQ1Label, BoxHardAxisHQ2Label, BoxHardAxisHQ3Label, BoxHardAxisHQ4Label, BoxHardAxisHQ5Label]
theorem BoxHardAxisHQLabelsCover : ∀ a ∈ boxInputH, a.qLabel ∈ BoxHardAxisHQLabels := by decide +kernel
def BoxHardAxisHQV (a : BoxQLabel) : Array Int :=
  if a = BoxHardAxisHQ0Label then BoxHardAxisHQ0V else
  if a = BoxHardAxisHQ1Label then BoxHardAxisHQ1V else
  if a = BoxHardAxisHQ2Label then BoxHardAxisHQ2V else
  if a = BoxHardAxisHQ3Label then BoxHardAxisHQ3V else
  if a = BoxHardAxisHQ4Label then BoxHardAxisHQ4V else
  BoxHardAxisHQ5V

def BoxHardAxisHQM (a : BoxQLabel) : Array Int :=
  if a = BoxHardAxisHQ0Label then BoxHardAxisHQ0M else
  if a = BoxHardAxisHQ1Label then BoxHardAxisHQ1M else
  if a = BoxHardAxisHQ2Label then BoxHardAxisHQ2M else
  if a = BoxHardAxisHQ3Label then BoxHardAxisHQ3M else
  if a = BoxHardAxisHQ4Label then BoxHardAxisHQ4M else
  BoxHardAxisHQ5M

theorem BoxHardAxisHQLookup  : ∀ a ∈ BoxHardAxisHQLabels, (BoxHardAxisHQV a)[0]?.getD 0 = a.qJet 98 48 101 ((1 <<< 608 : Nat):Int) ∧ (BoxHardAxisHQM a)[0]?.getD 0 = a.qMass 98 48 := by
  simp only [BoxHardAxisHQLabels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · exact ⟨(BoxHardAxisHQ0Check).1.symm,(BoxHardAxisHQ0Check).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHQ1Check).1.symm,(BoxHardAxisHQ1Check).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHQ2Check).1.symm,(BoxHardAxisHQ2Check).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHQ3Check).1.symm,(BoxHardAxisHQ3Check).2.symm⟩
  constructor
  · exact ⟨(BoxHardAxisHQ4Check).1.symm,(BoxHardAxisHQ4Check).2.symm⟩
  exact ⟨(BoxHardAxisHQ5Check).1.symm,(BoxHardAxisHQ5Check).2.symm⟩

end RefinedBMV.AllNCubic.Interior
