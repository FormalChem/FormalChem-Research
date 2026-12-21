import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_192 : Nat := baseWord 32 192
theorem init32_192 : initialOK (boxAt 32 192) (cachedGrid 32 192) base32_192 = true ∧
    basicTree 32 192 base32_192 = true := by
  have h : (initialOK (boxAt 32 192) (cachedGrid 32 192) base32_192 &&
      basicTree 32 192 base32_192) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_192 : Prepared 32 192 := Or.inr ⟨base32_192,init32_192⟩
def base32_193 : Nat := baseWord 32 193
theorem init32_193 : initialOK (boxAt 32 193) (cachedGrid 32 193) base32_193 = true ∧
    basicTree 32 193 base32_193 = true := by
  have h : (initialOK (boxAt 32 193) (cachedGrid 32 193) base32_193 &&
      basicTree 32 193 base32_193) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_193 : Prepared 32 193 := Or.inr ⟨base32_193,init32_193⟩

end Stage8Universal.D512
