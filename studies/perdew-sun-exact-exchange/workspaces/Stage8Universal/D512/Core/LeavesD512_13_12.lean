import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_192 : Nat := baseWord 13 192
theorem init13_192 : initialOK (boxAt 13 192) (cachedGrid 13 192) base13_192 = true ∧
    basicTree 13 192 base13_192 = true := by
  have h : (initialOK (boxAt 13 192) (cachedGrid 13 192) base13_192 &&
      basicTree 13 192 base13_192) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_192 : Prepared 13 192 := Or.inr ⟨base13_192,init13_192⟩
def base13_193 : Nat := baseWord 13 193
theorem init13_193 : initialOK (boxAt 13 193) (cachedGrid 13 193) base13_193 = true ∧
    basicTree 13 193 base13_193 = true := by
  have h : (initialOK (boxAt 13 193) (cachedGrid 13 193) base13_193 &&
      basicTree 13 193 base13_193) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_193 : Prepared 13 193 := Or.inr ⟨base13_193,init13_193⟩

end Stage8Universal.D512
