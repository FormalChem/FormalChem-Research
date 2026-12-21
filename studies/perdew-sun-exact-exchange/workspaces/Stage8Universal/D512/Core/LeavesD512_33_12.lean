import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_192 : Nat := baseWord 33 192
theorem init33_192 : initialOK (boxAt 33 192) (cachedGrid 33 192) base33_192 = true ∧
    basicTree 33 192 base33_192 = true := by
  have h : (initialOK (boxAt 33 192) (cachedGrid 33 192) base33_192 &&
      basicTree 33 192 base33_192) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_192 : Prepared 33 192 := Or.inr ⟨base33_192,init33_192⟩
def base33_193 : Nat := baseWord 33 193
theorem init33_193 : initialOK (boxAt 33 193) (cachedGrid 33 193) base33_193 = true ∧
    basicTree 33 193 base33_193 = true := by
  have h : (initialOK (boxAt 33 193) (cachedGrid 33 193) base33_193 &&
      basicTree 33 193 base33_193) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_193 : Prepared 33 193 := Or.inr ⟨base33_193,init33_193⟩

end Stage8Universal.D512
