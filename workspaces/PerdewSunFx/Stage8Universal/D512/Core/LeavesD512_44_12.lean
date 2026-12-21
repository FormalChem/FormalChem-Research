import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_192 : Nat := baseWord 44 192
theorem init44_192 : initialOK (boxAt 44 192) (cachedGrid 44 192) base44_192 = true ∧
    basicTree 44 192 base44_192 = true := by
  have h : (initialOK (boxAt 44 192) (cachedGrid 44 192) base44_192 &&
      basicTree 44 192 base44_192) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_192 : Prepared 44 192 := Or.inr ⟨base44_192,init44_192⟩
def base44_193 : Nat := baseWord 44 193
theorem init44_193 : initialOK (boxAt 44 193) (cachedGrid 44 193) base44_193 = true ∧
    basicTree 44 193 base44_193 = true := by
  have h : (initialOK (boxAt 44 193) (cachedGrid 44 193) base44_193 &&
      basicTree 44 193 base44_193) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_193 : Prepared 44 193 := Or.inr ⟨base44_193,init44_193⟩

end Stage8Universal.D512
