import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_160 : Nat := baseWord 1 160
theorem init1_160 : initialOK (boxAt 1 160) (cachedGrid 1 160) base1_160 = true ∧
    basicTree 1 160 base1_160 = true := by
  have h : (initialOK (boxAt 1 160) (cachedGrid 1 160) base1_160 &&
      basicTree 1 160 base1_160) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_160 : Prepared 1 160 := Or.inr ⟨base1_160,init1_160⟩
def base1_161 : Nat := baseWord 1 161
theorem init1_161 : initialOK (boxAt 1 161) (cachedGrid 1 161) base1_161 = true ∧
    basicTree 1 161 base1_161 = true := by
  have h : (initialOK (boxAt 1 161) (cachedGrid 1 161) base1_161 &&
      basicTree 1 161 base1_161) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_161 : Prepared 1 161 := Or.inr ⟨base1_161,init1_161⟩
def base1_162 : Nat := baseWord 1 162
theorem init1_162 : initialOK (boxAt 1 162) (cachedGrid 1 162) base1_162 = true ∧
    basicTree 1 162 base1_162 = true := by
  have h : (initialOK (boxAt 1 162) (cachedGrid 1 162) base1_162 &&
      basicTree 1 162 base1_162) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_162 : Prepared 1 162 := Or.inr ⟨base1_162,init1_162⟩
def base1_163 : Nat := baseWord 1 163
theorem init1_163 : initialOK (boxAt 1 163) (cachedGrid 1 163) base1_163 = true ∧
    basicTree 1 163 base1_163 = true := by
  have h : (initialOK (boxAt 1 163) (cachedGrid 1 163) base1_163 &&
      basicTree 1 163 base1_163) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_163 : Prepared 1 163 := Or.inr ⟨base1_163,init1_163⟩
def base1_164 : Nat := baseWord 1 164
theorem init1_164 : initialOK (boxAt 1 164) (cachedGrid 1 164) base1_164 = true ∧
    basicTree 1 164 base1_164 = true := by
  have h : (initialOK (boxAt 1 164) (cachedGrid 1 164) base1_164 &&
      basicTree 1 164 base1_164) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_164 : Prepared 1 164 := Or.inr ⟨base1_164,init1_164⟩
def base1_165 : Nat := baseWord 1 165
theorem init1_165 : initialOK (boxAt 1 165) (cachedGrid 1 165) base1_165 = true ∧
    basicTree 1 165 base1_165 = true := by
  have h : (initialOK (boxAt 1 165) (cachedGrid 1 165) base1_165 &&
      basicTree 1 165 base1_165) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_165 : Prepared 1 165 := Or.inr ⟨base1_165,init1_165⟩
def base1_166 : Nat := baseWord 1 166
theorem init1_166 : initialOK (boxAt 1 166) (cachedGrid 1 166) base1_166 = true ∧
    basicTree 1 166 base1_166 = true := by
  have h : (initialOK (boxAt 1 166) (cachedGrid 1 166) base1_166 &&
      basicTree 1 166 base1_166) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_166 : Prepared 1 166 := Or.inr ⟨base1_166,init1_166⟩
def base1_167 : Nat := baseWord 1 167
theorem init1_167 : initialOK (boxAt 1 167) (cachedGrid 1 167) base1_167 = true ∧
    basicTree 1 167 base1_167 = true := by
  have h : (initialOK (boxAt 1 167) (cachedGrid 1 167) base1_167 &&
      basicTree 1 167 base1_167) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_167 : Prepared 1 167 := Or.inr ⟨base1_167,init1_167⟩
def base1_168 : Nat := baseWord 1 168
theorem init1_168 : initialOK (boxAt 1 168) (cachedGrid 1 168) base1_168 = true ∧
    basicTree 1 168 base1_168 = true := by
  have h : (initialOK (boxAt 1 168) (cachedGrid 1 168) base1_168 &&
      basicTree 1 168 base1_168) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_168 : Prepared 1 168 := Or.inr ⟨base1_168,init1_168⟩
def base1_169 : Nat := baseWord 1 169
theorem init1_169 : initialOK (boxAt 1 169) (cachedGrid 1 169) base1_169 = true ∧
    basicTree 1 169 base1_169 = true := by
  have h : (initialOK (boxAt 1 169) (cachedGrid 1 169) base1_169 &&
      basicTree 1 169 base1_169) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_169 : Prepared 1 169 := Or.inr ⟨base1_169,init1_169⟩
def base1_170 : Nat := baseWord 1 170
theorem init1_170 : initialOK (boxAt 1 170) (cachedGrid 1 170) base1_170 = true ∧
    basicTree 1 170 base1_170 = true := by
  have h : (initialOK (boxAt 1 170) (cachedGrid 1 170) base1_170 &&
      basicTree 1 170 base1_170) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_170 : Prepared 1 170 := Or.inr ⟨base1_170,init1_170⟩
def base1_171 : Nat := baseWord 1 171
theorem init1_171 : initialOK (boxAt 1 171) (cachedGrid 1 171) base1_171 = true ∧
    basicTree 1 171 base1_171 = true := by
  have h : (initialOK (boxAt 1 171) (cachedGrid 1 171) base1_171 &&
      basicTree 1 171 base1_171) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_171 : Prepared 1 171 := Or.inr ⟨base1_171,init1_171⟩
def base1_172 : Nat := baseWord 1 172
theorem init1_172 : initialOK (boxAt 1 172) (cachedGrid 1 172) base1_172 = true ∧
    basicTree 1 172 base1_172 = true := by
  have h : (initialOK (boxAt 1 172) (cachedGrid 1 172) base1_172 &&
      basicTree 1 172 base1_172) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_172 : Prepared 1 172 := Or.inr ⟨base1_172,init1_172⟩
def base1_173 : Nat := baseWord 1 173
theorem init1_173 : initialOK (boxAt 1 173) (cachedGrid 1 173) base1_173 = true ∧
    basicTree 1 173 base1_173 = true := by
  have h : (initialOK (boxAt 1 173) (cachedGrid 1 173) base1_173 &&
      basicTree 1 173 base1_173) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_173 : Prepared 1 173 := Or.inr ⟨base1_173,init1_173⟩
def base1_174 : Nat := baseWord 1 174
theorem init1_174 : initialOK (boxAt 1 174) (cachedGrid 1 174) base1_174 = true ∧
    basicTree 1 174 base1_174 = true := by
  have h : (initialOK (boxAt 1 174) (cachedGrid 1 174) base1_174 &&
      basicTree 1 174 base1_174) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_174 : Prepared 1 174 := Or.inr ⟨base1_174,init1_174⟩
def base1_175 : Nat := baseWord 1 175
theorem init1_175 : initialOK (boxAt 1 175) (cachedGrid 1 175) base1_175 = true ∧
    basicTree 1 175 base1_175 = true := by
  have h : (initialOK (boxAt 1 175) (cachedGrid 1 175) base1_175 &&
      basicTree 1 175 base1_175) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_175 : Prepared 1 175 := Or.inr ⟨base1_175,init1_175⟩

end Stage8Universal.D512
