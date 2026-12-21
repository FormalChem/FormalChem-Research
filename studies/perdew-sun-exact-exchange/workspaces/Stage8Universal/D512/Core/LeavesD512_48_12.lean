import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_192 : Nat := baseWord 48 192
theorem init48_192 : initialOK (boxAt 48 192) (cachedGrid 48 192) base48_192 = true ∧
    basicTree 48 192 base48_192 = true := by
  have h : (initialOK (boxAt 48 192) (cachedGrid 48 192) base48_192 &&
      basicTree 48 192 base48_192) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_192 : Prepared 48 192 := Or.inr ⟨base48_192,init48_192⟩
def base48_193 : Nat := baseWord 48 193
theorem init48_193 : initialOK (boxAt 48 193) (cachedGrid 48 193) base48_193 = true ∧
    basicTree 48 193 base48_193 = true := by
  have h : (initialOK (boxAt 48 193) (cachedGrid 48 193) base48_193 &&
      basicTree 48 193 base48_193) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_193 : Prepared 48 193 := Or.inr ⟨base48_193,init48_193⟩

end Stage8Universal.D512
