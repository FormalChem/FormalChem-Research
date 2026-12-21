import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_192 : Nat := baseWord 21 192
theorem init21_192 : initialOK (boxAt 21 192) (cachedGrid 21 192) base21_192 = true ∧
    basicTree 21 192 base21_192 = true := by
  have h : (initialOK (boxAt 21 192) (cachedGrid 21 192) base21_192 &&
      basicTree 21 192 base21_192) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_192 : Prepared 21 192 := Or.inr ⟨base21_192,init21_192⟩
def base21_193 : Nat := baseWord 21 193
theorem init21_193 : initialOK (boxAt 21 193) (cachedGrid 21 193) base21_193 = true ∧
    basicTree 21 193 base21_193 = true := by
  have h : (initialOK (boxAt 21 193) (cachedGrid 21 193) base21_193 &&
      basicTree 21 193 base21_193) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_193 : Prepared 21 193 := Or.inr ⟨base21_193,init21_193⟩

end Stage8Universal.D512
