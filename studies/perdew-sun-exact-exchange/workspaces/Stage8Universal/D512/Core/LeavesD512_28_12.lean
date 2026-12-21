import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_192 : Nat := baseWord 28 192
theorem init28_192 : initialOK (boxAt 28 192) (cachedGrid 28 192) base28_192 = true ∧
    basicTree 28 192 base28_192 = true := by
  have h : (initialOK (boxAt 28 192) (cachedGrid 28 192) base28_192 &&
      basicTree 28 192 base28_192) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_192 : Prepared 28 192 := Or.inr ⟨base28_192,init28_192⟩
def base28_193 : Nat := baseWord 28 193
theorem init28_193 : initialOK (boxAt 28 193) (cachedGrid 28 193) base28_193 = true ∧
    basicTree 28 193 base28_193 = true := by
  have h : (initialOK (boxAt 28 193) (cachedGrid 28 193) base28_193 &&
      basicTree 28 193 base28_193) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_193 : Prepared 28 193 := Or.inr ⟨base28_193,init28_193⟩

end Stage8Universal.D512
