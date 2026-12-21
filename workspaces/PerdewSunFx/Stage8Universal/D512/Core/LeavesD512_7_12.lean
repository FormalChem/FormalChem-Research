import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_192 : Nat := baseWord 7 192
theorem init7_192 : initialOK (boxAt 7 192) (cachedGrid 7 192) base7_192 = true ∧
    basicTree 7 192 base7_192 = true := by
  have h : (initialOK (boxAt 7 192) (cachedGrid 7 192) base7_192 &&
      basicTree 7 192 base7_192) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_192 : Prepared 7 192 := Or.inr ⟨base7_192,init7_192⟩
def base7_193 : Nat := baseWord 7 193
theorem init7_193 : initialOK (boxAt 7 193) (cachedGrid 7 193) base7_193 = true ∧
    basicTree 7 193 base7_193 = true := by
  have h : (initialOK (boxAt 7 193) (cachedGrid 7 193) base7_193 &&
      basicTree 7 193 base7_193) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_193 : Prepared 7 193 := Or.inr ⟨base7_193,init7_193⟩

end Stage8Universal.D512
