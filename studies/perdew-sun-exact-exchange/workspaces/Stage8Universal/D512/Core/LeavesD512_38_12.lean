import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_192 : Nat := baseWord 38 192
theorem init38_192 : initialOK (boxAt 38 192) (cachedGrid 38 192) base38_192 = true ∧
    basicTree 38 192 base38_192 = true := by
  have h : (initialOK (boxAt 38 192) (cachedGrid 38 192) base38_192 &&
      basicTree 38 192 base38_192) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_192 : Prepared 38 192 := Or.inr ⟨base38_192,init38_192⟩
def base38_193 : Nat := baseWord 38 193
theorem init38_193 : initialOK (boxAt 38 193) (cachedGrid 38 193) base38_193 = true ∧
    basicTree 38 193 base38_193 = true := by
  have h : (initialOK (boxAt 38 193) (cachedGrid 38 193) base38_193 &&
      basicTree 38 193 base38_193) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_193 : Prepared 38 193 := Or.inr ⟨base38_193,init38_193⟩

end Stage8Universal.D512
