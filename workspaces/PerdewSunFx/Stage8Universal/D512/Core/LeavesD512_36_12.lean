import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_192 : Nat := baseWord 36 192
theorem init36_192 : initialOK (boxAt 36 192) (cachedGrid 36 192) base36_192 = true ∧
    basicTree 36 192 base36_192 = true := by
  have h : (initialOK (boxAt 36 192) (cachedGrid 36 192) base36_192 &&
      basicTree 36 192 base36_192) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_192 : Prepared 36 192 := Or.inr ⟨base36_192,init36_192⟩
def base36_193 : Nat := baseWord 36 193
theorem init36_193 : initialOK (boxAt 36 193) (cachedGrid 36 193) base36_193 = true ∧
    basicTree 36 193 base36_193 = true := by
  have h : (initialOK (boxAt 36 193) (cachedGrid 36 193) base36_193 &&
      basicTree 36 193 base36_193) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_193 : Prepared 36 193 := Or.inr ⟨base36_193,init36_193⟩

end Stage8Universal.D512
