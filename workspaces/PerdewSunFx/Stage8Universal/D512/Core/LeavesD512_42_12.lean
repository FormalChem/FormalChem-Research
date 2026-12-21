import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_192 : Nat := baseWord 42 192
theorem init42_192 : initialOK (boxAt 42 192) (cachedGrid 42 192) base42_192 = true ∧
    basicTree 42 192 base42_192 = true := by
  have h : (initialOK (boxAt 42 192) (cachedGrid 42 192) base42_192 &&
      basicTree 42 192 base42_192) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_192 : Prepared 42 192 := Or.inr ⟨base42_192,init42_192⟩
def base42_193 : Nat := baseWord 42 193
theorem init42_193 : initialOK (boxAt 42 193) (cachedGrid 42 193) base42_193 = true ∧
    basicTree 42 193 base42_193 = true := by
  have h : (initialOK (boxAt 42 193) (cachedGrid 42 193) base42_193 &&
      basicTree 42 193 base42_193) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_193 : Prepared 42 193 := Or.inr ⟨base42_193,init42_193⟩

end Stage8Universal.D512
