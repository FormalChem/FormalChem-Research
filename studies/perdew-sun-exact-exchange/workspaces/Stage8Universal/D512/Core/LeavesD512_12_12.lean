import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_192 : Nat := baseWord 12 192
theorem init12_192 : initialOK (boxAt 12 192) (cachedGrid 12 192) base12_192 = true ∧
    basicTree 12 192 base12_192 = true := by
  have h : (initialOK (boxAt 12 192) (cachedGrid 12 192) base12_192 &&
      basicTree 12 192 base12_192) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_192 : Prepared 12 192 := Or.inr ⟨base12_192,init12_192⟩
def base12_193 : Nat := baseWord 12 193
theorem init12_193 : initialOK (boxAt 12 193) (cachedGrid 12 193) base12_193 = true ∧
    basicTree 12 193 base12_193 = true := by
  have h : (initialOK (boxAt 12 193) (cachedGrid 12 193) base12_193 &&
      basicTree 12 193 base12_193) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_193 : Prepared 12 193 := Or.inr ⟨base12_193,init12_193⟩

end Stage8Universal.D512
