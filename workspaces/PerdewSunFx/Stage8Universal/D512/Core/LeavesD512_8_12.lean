import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_192 : Nat := baseWord 8 192
theorem init8_192 : initialOK (boxAt 8 192) (cachedGrid 8 192) base8_192 = true ∧
    basicTree 8 192 base8_192 = true := by
  have h : (initialOK (boxAt 8 192) (cachedGrid 8 192) base8_192 &&
      basicTree 8 192 base8_192) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_192 : Prepared 8 192 := Or.inr ⟨base8_192,init8_192⟩
def base8_193 : Nat := baseWord 8 193
theorem init8_193 : initialOK (boxAt 8 193) (cachedGrid 8 193) base8_193 = true ∧
    basicTree 8 193 base8_193 = true := by
  have h : (initialOK (boxAt 8 193) (cachedGrid 8 193) base8_193 &&
      basicTree 8 193 base8_193) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_193 : Prepared 8 193 := Or.inr ⟨base8_193,init8_193⟩

end Stage8Universal.D512
