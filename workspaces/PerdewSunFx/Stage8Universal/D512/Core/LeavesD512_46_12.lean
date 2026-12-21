import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_192 : Nat := baseWord 46 192
theorem init46_192 : initialOK (boxAt 46 192) (cachedGrid 46 192) base46_192 = true ∧
    basicTree 46 192 base46_192 = true := by
  have h : (initialOK (boxAt 46 192) (cachedGrid 46 192) base46_192 &&
      basicTree 46 192 base46_192) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_192 : Prepared 46 192 := Or.inr ⟨base46_192,init46_192⟩
def base46_193 : Nat := baseWord 46 193
theorem init46_193 : initialOK (boxAt 46 193) (cachedGrid 46 193) base46_193 = true ∧
    basicTree 46 193 base46_193 = true := by
  have h : (initialOK (boxAt 46 193) (cachedGrid 46 193) base46_193 &&
      basicTree 46 193 base46_193) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_193 : Prepared 46 193 := Or.inr ⟨base46_193,init46_193⟩

end Stage8Universal.D512
