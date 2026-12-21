import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_192 : Nat := baseWord 43 192
theorem init43_192 : initialOK (boxAt 43 192) (cachedGrid 43 192) base43_192 = true ∧
    basicTree 43 192 base43_192 = true := by
  have h : (initialOK (boxAt 43 192) (cachedGrid 43 192) base43_192 &&
      basicTree 43 192 base43_192) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_192 : Prepared 43 192 := Or.inr ⟨base43_192,init43_192⟩
def base43_193 : Nat := baseWord 43 193
theorem init43_193 : initialOK (boxAt 43 193) (cachedGrid 43 193) base43_193 = true ∧
    basicTree 43 193 base43_193 = true := by
  have h : (initialOK (boxAt 43 193) (cachedGrid 43 193) base43_193 &&
      basicTree 43 193 base43_193) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_193 : Prepared 43 193 := Or.inr ⟨base43_193,init43_193⟩

end Stage8Universal.D512
