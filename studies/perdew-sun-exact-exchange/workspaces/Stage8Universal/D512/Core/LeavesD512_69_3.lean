import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base69_48 : Nat := baseWord 69 48
theorem init69_48 : initialOK (boxAt 69 48) (cachedGrid 69 48) base69_48 = true ∧
    basicTree 69 48 base69_48 = true := by
  have h : (initialOK (boxAt 69 48) (cachedGrid 69 48) base69_48 &&
      basicTree 69 48 base69_48) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_48 : Prepared 69 48 := Or.inr ⟨base69_48,init69_48⟩
def base69_49 : Nat := baseWord 69 49
theorem init69_49 : initialOK (boxAt 69 49) (cachedGrid 69 49) base69_49 = true ∧
    basicTree 69 49 base69_49 = true := by
  have h : (initialOK (boxAt 69 49) (cachedGrid 69 49) base69_49 &&
      basicTree 69 49 base69_49) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_49 : Prepared 69 49 := Or.inr ⟨base69_49,init69_49⟩
def base69_50 : Nat := baseWord 69 50
theorem init69_50 : initialOK (boxAt 69 50) (cachedGrid 69 50) base69_50 = true ∧
    basicTree 69 50 base69_50 = true := by
  have h : (initialOK (boxAt 69 50) (cachedGrid 69 50) base69_50 &&
      basicTree 69 50 base69_50) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_50 : Prepared 69 50 := Or.inr ⟨base69_50,init69_50⟩
theorem prep69_51 : Prepared 69 51 := Or.inl (by decide +kernel)
theorem prep69_52 : Prepared 69 52 := Or.inl (by decide +kernel)
theorem prep69_53 : Prepared 69 53 := Or.inl (by decide +kernel)
theorem prep69_54 : Prepared 69 54 := Or.inl (by decide +kernel)
theorem prep69_55 : Prepared 69 55 := Or.inl (by decide +kernel)
theorem prep69_56 : Prepared 69 56 := Or.inl (by decide +kernel)
theorem prep69_57 : Prepared 69 57 := Or.inl (by decide +kernel)
theorem prep69_58 : Prepared 69 58 := Or.inl (by decide +kernel)
theorem prep69_59 : Prepared 69 59 := Or.inl (by decide +kernel)
theorem prep69_60 : Prepared 69 60 := Or.inl (by decide +kernel)
theorem prep69_61 : Prepared 69 61 := Or.inl (by decide +kernel)
theorem prep69_62 : Prepared 69 62 := Or.inl (by decide +kernel)
theorem prep69_63 : Prepared 69 63 := Or.inl (by decide +kernel)

end Stage8Universal.D512
