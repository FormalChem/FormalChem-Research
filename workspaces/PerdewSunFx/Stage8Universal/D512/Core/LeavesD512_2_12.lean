import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_192 : Nat := baseWord 2 192
theorem init2_192 : initialOK (boxAt 2 192) (cachedGrid 2 192) base2_192 = true ∧
    basicTree 2 192 base2_192 = true := by
  have h : (initialOK (boxAt 2 192) (cachedGrid 2 192) base2_192 &&
      basicTree 2 192 base2_192) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_192 : Prepared 2 192 := Or.inr ⟨base2_192,init2_192⟩
def base2_193 : Nat := baseWord 2 193
theorem init2_193 : initialOK (boxAt 2 193) (cachedGrid 2 193) base2_193 = true ∧
    basicTree 2 193 base2_193 = true := by
  have h : (initialOK (boxAt 2 193) (cachedGrid 2 193) base2_193 &&
      basicTree 2 193 base2_193) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_193 : Prepared 2 193 := Or.inr ⟨base2_193,init2_193⟩

end Stage8Universal.D512
