import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_192 : Nat := baseWord 47 192
theorem init47_192 : initialOK (boxAt 47 192) (cachedGrid 47 192) base47_192 = true ∧
    basicTree 47 192 base47_192 = true := by
  have h : (initialOK (boxAt 47 192) (cachedGrid 47 192) base47_192 &&
      basicTree 47 192 base47_192) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_192 : Prepared 47 192 := Or.inr ⟨base47_192,init47_192⟩
def base47_193 : Nat := baseWord 47 193
theorem init47_193 : initialOK (boxAt 47 193) (cachedGrid 47 193) base47_193 = true ∧
    basicTree 47 193 base47_193 = true := by
  have h : (initialOK (boxAt 47 193) (cachedGrid 47 193) base47_193 &&
      basicTree 47 193 base47_193) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_193 : Prepared 47 193 := Or.inr ⟨base47_193,init47_193⟩

end Stage8Universal.D512
