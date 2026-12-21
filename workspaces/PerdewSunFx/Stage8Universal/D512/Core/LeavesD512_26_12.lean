import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_192 : Nat := baseWord 26 192
theorem init26_192 : initialOK (boxAt 26 192) (cachedGrid 26 192) base26_192 = true ∧
    basicTree 26 192 base26_192 = true := by
  have h : (initialOK (boxAt 26 192) (cachedGrid 26 192) base26_192 &&
      basicTree 26 192 base26_192) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_192 : Prepared 26 192 := Or.inr ⟨base26_192,init26_192⟩
def base26_193 : Nat := baseWord 26 193
theorem init26_193 : initialOK (boxAt 26 193) (cachedGrid 26 193) base26_193 = true ∧
    basicTree 26 193 base26_193 = true := by
  have h : (initialOK (boxAt 26 193) (cachedGrid 26 193) base26_193 &&
      basicTree 26 193 base26_193) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_193 : Prepared 26 193 := Or.inr ⟨base26_193,init26_193⟩

end Stage8Universal.D512
