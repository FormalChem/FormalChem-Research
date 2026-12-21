import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_192 : Nat := baseWord 3 192
theorem init3_192 : initialOK (boxAt 3 192) (cachedGrid 3 192) base3_192 = true ∧
    basicTree 3 192 base3_192 = true := by
  have h : (initialOK (boxAt 3 192) (cachedGrid 3 192) base3_192 &&
      basicTree 3 192 base3_192) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_192 : Prepared 3 192 := Or.inr ⟨base3_192,init3_192⟩
def base3_193 : Nat := baseWord 3 193
theorem init3_193 : initialOK (boxAt 3 193) (cachedGrid 3 193) base3_193 = true ∧
    basicTree 3 193 base3_193 = true := by
  have h : (initialOK (boxAt 3 193) (cachedGrid 3 193) base3_193 &&
      basicTree 3 193 base3_193) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_193 : Prepared 3 193 := Or.inr ⟨base3_193,init3_193⟩

end Stage8Universal.D512
