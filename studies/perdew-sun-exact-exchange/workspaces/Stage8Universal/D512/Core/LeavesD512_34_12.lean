import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_192 : Nat := baseWord 34 192
theorem init34_192 : initialOK (boxAt 34 192) (cachedGrid 34 192) base34_192 = true ∧
    basicTree 34 192 base34_192 = true := by
  have h : (initialOK (boxAt 34 192) (cachedGrid 34 192) base34_192 &&
      basicTree 34 192 base34_192) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_192 : Prepared 34 192 := Or.inr ⟨base34_192,init34_192⟩
def base34_193 : Nat := baseWord 34 193
theorem init34_193 : initialOK (boxAt 34 193) (cachedGrid 34 193) base34_193 = true ∧
    basicTree 34 193 base34_193 = true := by
  have h : (initialOK (boxAt 34 193) (cachedGrid 34 193) base34_193 &&
      basicTree 34 193 base34_193) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_193 : Prepared 34 193 := Or.inr ⟨base34_193,init34_193⟩

end Stage8Universal.D512
