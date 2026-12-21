import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_160 : Nat := baseWord 2 160
theorem init2_160 : initialOK (boxAt 2 160) (cachedGrid 2 160) base2_160 = true ∧
    basicTree 2 160 base2_160 = true := by
  have h : (initialOK (boxAt 2 160) (cachedGrid 2 160) base2_160 &&
      basicTree 2 160 base2_160) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_160 : Prepared 2 160 := Or.inr ⟨base2_160,init2_160⟩
def base2_161 : Nat := baseWord 2 161
theorem init2_161 : initialOK (boxAt 2 161) (cachedGrid 2 161) base2_161 = true ∧
    basicTree 2 161 base2_161 = true := by
  have h : (initialOK (boxAt 2 161) (cachedGrid 2 161) base2_161 &&
      basicTree 2 161 base2_161) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_161 : Prepared 2 161 := Or.inr ⟨base2_161,init2_161⟩
def base2_162 : Nat := baseWord 2 162
theorem init2_162 : initialOK (boxAt 2 162) (cachedGrid 2 162) base2_162 = true ∧
    basicTree 2 162 base2_162 = true := by
  have h : (initialOK (boxAt 2 162) (cachedGrid 2 162) base2_162 &&
      basicTree 2 162 base2_162) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_162 : Prepared 2 162 := Or.inr ⟨base2_162,init2_162⟩
def base2_163 : Nat := baseWord 2 163
theorem init2_163 : initialOK (boxAt 2 163) (cachedGrid 2 163) base2_163 = true ∧
    basicTree 2 163 base2_163 = true := by
  have h : (initialOK (boxAt 2 163) (cachedGrid 2 163) base2_163 &&
      basicTree 2 163 base2_163) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_163 : Prepared 2 163 := Or.inr ⟨base2_163,init2_163⟩
def base2_164 : Nat := baseWord 2 164
theorem init2_164 : initialOK (boxAt 2 164) (cachedGrid 2 164) base2_164 = true ∧
    basicTree 2 164 base2_164 = true := by
  have h : (initialOK (boxAt 2 164) (cachedGrid 2 164) base2_164 &&
      basicTree 2 164 base2_164) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_164 : Prepared 2 164 := Or.inr ⟨base2_164,init2_164⟩
def base2_165 : Nat := baseWord 2 165
theorem init2_165 : initialOK (boxAt 2 165) (cachedGrid 2 165) base2_165 = true ∧
    basicTree 2 165 base2_165 = true := by
  have h : (initialOK (boxAt 2 165) (cachedGrid 2 165) base2_165 &&
      basicTree 2 165 base2_165) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_165 : Prepared 2 165 := Or.inr ⟨base2_165,init2_165⟩
def base2_166 : Nat := baseWord 2 166
theorem init2_166 : initialOK (boxAt 2 166) (cachedGrid 2 166) base2_166 = true ∧
    basicTree 2 166 base2_166 = true := by
  have h : (initialOK (boxAt 2 166) (cachedGrid 2 166) base2_166 &&
      basicTree 2 166 base2_166) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_166 : Prepared 2 166 := Or.inr ⟨base2_166,init2_166⟩
def base2_167 : Nat := baseWord 2 167
theorem init2_167 : initialOK (boxAt 2 167) (cachedGrid 2 167) base2_167 = true ∧
    basicTree 2 167 base2_167 = true := by
  have h : (initialOK (boxAt 2 167) (cachedGrid 2 167) base2_167 &&
      basicTree 2 167 base2_167) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_167 : Prepared 2 167 := Or.inr ⟨base2_167,init2_167⟩
def base2_168 : Nat := baseWord 2 168
theorem init2_168 : initialOK (boxAt 2 168) (cachedGrid 2 168) base2_168 = true ∧
    basicTree 2 168 base2_168 = true := by
  have h : (initialOK (boxAt 2 168) (cachedGrid 2 168) base2_168 &&
      basicTree 2 168 base2_168) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_168 : Prepared 2 168 := Or.inr ⟨base2_168,init2_168⟩
def base2_169 : Nat := baseWord 2 169
theorem init2_169 : initialOK (boxAt 2 169) (cachedGrid 2 169) base2_169 = true ∧
    basicTree 2 169 base2_169 = true := by
  have h : (initialOK (boxAt 2 169) (cachedGrid 2 169) base2_169 &&
      basicTree 2 169 base2_169) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_169 : Prepared 2 169 := Or.inr ⟨base2_169,init2_169⟩
def base2_170 : Nat := baseWord 2 170
theorem init2_170 : initialOK (boxAt 2 170) (cachedGrid 2 170) base2_170 = true ∧
    basicTree 2 170 base2_170 = true := by
  have h : (initialOK (boxAt 2 170) (cachedGrid 2 170) base2_170 &&
      basicTree 2 170 base2_170) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_170 : Prepared 2 170 := Or.inr ⟨base2_170,init2_170⟩
def base2_171 : Nat := baseWord 2 171
theorem init2_171 : initialOK (boxAt 2 171) (cachedGrid 2 171) base2_171 = true ∧
    basicTree 2 171 base2_171 = true := by
  have h : (initialOK (boxAt 2 171) (cachedGrid 2 171) base2_171 &&
      basicTree 2 171 base2_171) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_171 : Prepared 2 171 := Or.inr ⟨base2_171,init2_171⟩
def base2_172 : Nat := baseWord 2 172
theorem init2_172 : initialOK (boxAt 2 172) (cachedGrid 2 172) base2_172 = true ∧
    basicTree 2 172 base2_172 = true := by
  have h : (initialOK (boxAt 2 172) (cachedGrid 2 172) base2_172 &&
      basicTree 2 172 base2_172) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_172 : Prepared 2 172 := Or.inr ⟨base2_172,init2_172⟩
def base2_173 : Nat := baseWord 2 173
theorem init2_173 : initialOK (boxAt 2 173) (cachedGrid 2 173) base2_173 = true ∧
    basicTree 2 173 base2_173 = true := by
  have h : (initialOK (boxAt 2 173) (cachedGrid 2 173) base2_173 &&
      basicTree 2 173 base2_173) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_173 : Prepared 2 173 := Or.inr ⟨base2_173,init2_173⟩
def base2_174 : Nat := baseWord 2 174
theorem init2_174 : initialOK (boxAt 2 174) (cachedGrid 2 174) base2_174 = true ∧
    basicTree 2 174 base2_174 = true := by
  have h : (initialOK (boxAt 2 174) (cachedGrid 2 174) base2_174 &&
      basicTree 2 174 base2_174) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_174 : Prepared 2 174 := Or.inr ⟨base2_174,init2_174⟩
def base2_175 : Nat := baseWord 2 175
theorem init2_175 : initialOK (boxAt 2 175) (cachedGrid 2 175) base2_175 = true ∧
    basicTree 2 175 base2_175 = true := by
  have h : (initialOK (boxAt 2 175) (cachedGrid 2 175) base2_175 &&
      basicTree 2 175 base2_175) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_175 : Prepared 2 175 := Or.inr ⟨base2_175,init2_175⟩

end Stage8Universal.D512
