import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_160 : Nat := baseWord 3 160
theorem init3_160 : initialOK (boxAt 3 160) (cachedGrid 3 160) base3_160 = true ∧
    basicTree 3 160 base3_160 = true := by
  have h : (initialOK (boxAt 3 160) (cachedGrid 3 160) base3_160 &&
      basicTree 3 160 base3_160) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_160 : Prepared 3 160 := Or.inr ⟨base3_160,init3_160⟩
def base3_161 : Nat := baseWord 3 161
theorem init3_161 : initialOK (boxAt 3 161) (cachedGrid 3 161) base3_161 = true ∧
    basicTree 3 161 base3_161 = true := by
  have h : (initialOK (boxAt 3 161) (cachedGrid 3 161) base3_161 &&
      basicTree 3 161 base3_161) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_161 : Prepared 3 161 := Or.inr ⟨base3_161,init3_161⟩
def base3_162 : Nat := baseWord 3 162
theorem init3_162 : initialOK (boxAt 3 162) (cachedGrid 3 162) base3_162 = true ∧
    basicTree 3 162 base3_162 = true := by
  have h : (initialOK (boxAt 3 162) (cachedGrid 3 162) base3_162 &&
      basicTree 3 162 base3_162) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_162 : Prepared 3 162 := Or.inr ⟨base3_162,init3_162⟩
def base3_163 : Nat := baseWord 3 163
theorem init3_163 : initialOK (boxAt 3 163) (cachedGrid 3 163) base3_163 = true ∧
    basicTree 3 163 base3_163 = true := by
  have h : (initialOK (boxAt 3 163) (cachedGrid 3 163) base3_163 &&
      basicTree 3 163 base3_163) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_163 : Prepared 3 163 := Or.inr ⟨base3_163,init3_163⟩
def base3_164 : Nat := baseWord 3 164
theorem init3_164 : initialOK (boxAt 3 164) (cachedGrid 3 164) base3_164 = true ∧
    basicTree 3 164 base3_164 = true := by
  have h : (initialOK (boxAt 3 164) (cachedGrid 3 164) base3_164 &&
      basicTree 3 164 base3_164) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_164 : Prepared 3 164 := Or.inr ⟨base3_164,init3_164⟩
def base3_165 : Nat := baseWord 3 165
theorem init3_165 : initialOK (boxAt 3 165) (cachedGrid 3 165) base3_165 = true ∧
    basicTree 3 165 base3_165 = true := by
  have h : (initialOK (boxAt 3 165) (cachedGrid 3 165) base3_165 &&
      basicTree 3 165 base3_165) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_165 : Prepared 3 165 := Or.inr ⟨base3_165,init3_165⟩
def base3_166 : Nat := baseWord 3 166
theorem init3_166 : initialOK (boxAt 3 166) (cachedGrid 3 166) base3_166 = true ∧
    basicTree 3 166 base3_166 = true := by
  have h : (initialOK (boxAt 3 166) (cachedGrid 3 166) base3_166 &&
      basicTree 3 166 base3_166) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_166 : Prepared 3 166 := Or.inr ⟨base3_166,init3_166⟩
def base3_167 : Nat := baseWord 3 167
theorem init3_167 : initialOK (boxAt 3 167) (cachedGrid 3 167) base3_167 = true ∧
    basicTree 3 167 base3_167 = true := by
  have h : (initialOK (boxAt 3 167) (cachedGrid 3 167) base3_167 &&
      basicTree 3 167 base3_167) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_167 : Prepared 3 167 := Or.inr ⟨base3_167,init3_167⟩
def base3_168 : Nat := baseWord 3 168
theorem init3_168 : initialOK (boxAt 3 168) (cachedGrid 3 168) base3_168 = true ∧
    basicTree 3 168 base3_168 = true := by
  have h : (initialOK (boxAt 3 168) (cachedGrid 3 168) base3_168 &&
      basicTree 3 168 base3_168) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_168 : Prepared 3 168 := Or.inr ⟨base3_168,init3_168⟩
def base3_169 : Nat := baseWord 3 169
theorem init3_169 : initialOK (boxAt 3 169) (cachedGrid 3 169) base3_169 = true ∧
    basicTree 3 169 base3_169 = true := by
  have h : (initialOK (boxAt 3 169) (cachedGrid 3 169) base3_169 &&
      basicTree 3 169 base3_169) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_169 : Prepared 3 169 := Or.inr ⟨base3_169,init3_169⟩
def base3_170 : Nat := baseWord 3 170
theorem init3_170 : initialOK (boxAt 3 170) (cachedGrid 3 170) base3_170 = true ∧
    basicTree 3 170 base3_170 = true := by
  have h : (initialOK (boxAt 3 170) (cachedGrid 3 170) base3_170 &&
      basicTree 3 170 base3_170) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_170 : Prepared 3 170 := Or.inr ⟨base3_170,init3_170⟩
def base3_171 : Nat := baseWord 3 171
theorem init3_171 : initialOK (boxAt 3 171) (cachedGrid 3 171) base3_171 = true ∧
    basicTree 3 171 base3_171 = true := by
  have h : (initialOK (boxAt 3 171) (cachedGrid 3 171) base3_171 &&
      basicTree 3 171 base3_171) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_171 : Prepared 3 171 := Or.inr ⟨base3_171,init3_171⟩
def base3_172 : Nat := baseWord 3 172
theorem init3_172 : initialOK (boxAt 3 172) (cachedGrid 3 172) base3_172 = true ∧
    basicTree 3 172 base3_172 = true := by
  have h : (initialOK (boxAt 3 172) (cachedGrid 3 172) base3_172 &&
      basicTree 3 172 base3_172) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_172 : Prepared 3 172 := Or.inr ⟨base3_172,init3_172⟩
def base3_173 : Nat := baseWord 3 173
theorem init3_173 : initialOK (boxAt 3 173) (cachedGrid 3 173) base3_173 = true ∧
    basicTree 3 173 base3_173 = true := by
  have h : (initialOK (boxAt 3 173) (cachedGrid 3 173) base3_173 &&
      basicTree 3 173 base3_173) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_173 : Prepared 3 173 := Or.inr ⟨base3_173,init3_173⟩
def base3_174 : Nat := baseWord 3 174
theorem init3_174 : initialOK (boxAt 3 174) (cachedGrid 3 174) base3_174 = true ∧
    basicTree 3 174 base3_174 = true := by
  have h : (initialOK (boxAt 3 174) (cachedGrid 3 174) base3_174 &&
      basicTree 3 174 base3_174) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_174 : Prepared 3 174 := Or.inr ⟨base3_174,init3_174⟩
def base3_175 : Nat := baseWord 3 175
theorem init3_175 : initialOK (boxAt 3 175) (cachedGrid 3 175) base3_175 = true ∧
    basicTree 3 175 base3_175 = true := by
  have h : (initialOK (boxAt 3 175) (cachedGrid 3 175) base3_175 &&
      basicTree 3 175 base3_175) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_175 : Prepared 3 175 := Or.inr ⟨base3_175,init3_175⟩

end Stage8Universal.D512
