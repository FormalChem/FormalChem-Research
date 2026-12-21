import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_192 : Nat := baseWord 22 192
theorem init22_192 : initialOK (boxAt 22 192) (cachedGrid 22 192) base22_192 = true ∧
    basicTree 22 192 base22_192 = true := by
  have h : (initialOK (boxAt 22 192) (cachedGrid 22 192) base22_192 &&
      basicTree 22 192 base22_192) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_192 : Prepared 22 192 := Or.inr ⟨base22_192,init22_192⟩
def base22_193 : Nat := baseWord 22 193
theorem init22_193 : initialOK (boxAt 22 193) (cachedGrid 22 193) base22_193 = true ∧
    basicTree 22 193 base22_193 = true := by
  have h : (initialOK (boxAt 22 193) (cachedGrid 22 193) base22_193 &&
      basicTree 22 193 base22_193) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_193 : Prepared 22 193 := Or.inr ⟨base22_193,init22_193⟩

end Stage8Universal.D512
