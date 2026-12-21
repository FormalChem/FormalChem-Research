import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_160 : Nat := baseWord 6 160
theorem init6_160 : initialOK (boxAt 6 160) (cachedGrid 6 160) base6_160 = true ∧
    basicTree 6 160 base6_160 = true := by
  have h : (initialOK (boxAt 6 160) (cachedGrid 6 160) base6_160 &&
      basicTree 6 160 base6_160) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_160 : Prepared 6 160 := Or.inr ⟨base6_160,init6_160⟩
def base6_161 : Nat := baseWord 6 161
theorem init6_161 : initialOK (boxAt 6 161) (cachedGrid 6 161) base6_161 = true ∧
    basicTree 6 161 base6_161 = true := by
  have h : (initialOK (boxAt 6 161) (cachedGrid 6 161) base6_161 &&
      basicTree 6 161 base6_161) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_161 : Prepared 6 161 := Or.inr ⟨base6_161,init6_161⟩
def base6_162 : Nat := baseWord 6 162
theorem init6_162 : initialOK (boxAt 6 162) (cachedGrid 6 162) base6_162 = true ∧
    basicTree 6 162 base6_162 = true := by
  have h : (initialOK (boxAt 6 162) (cachedGrid 6 162) base6_162 &&
      basicTree 6 162 base6_162) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_162 : Prepared 6 162 := Or.inr ⟨base6_162,init6_162⟩
def base6_163 : Nat := baseWord 6 163
theorem init6_163 : initialOK (boxAt 6 163) (cachedGrid 6 163) base6_163 = true ∧
    basicTree 6 163 base6_163 = true := by
  have h : (initialOK (boxAt 6 163) (cachedGrid 6 163) base6_163 &&
      basicTree 6 163 base6_163) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_163 : Prepared 6 163 := Or.inr ⟨base6_163,init6_163⟩
def base6_164 : Nat := baseWord 6 164
theorem init6_164 : initialOK (boxAt 6 164) (cachedGrid 6 164) base6_164 = true ∧
    basicTree 6 164 base6_164 = true := by
  have h : (initialOK (boxAt 6 164) (cachedGrid 6 164) base6_164 &&
      basicTree 6 164 base6_164) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_164 : Prepared 6 164 := Or.inr ⟨base6_164,init6_164⟩
def base6_165 : Nat := baseWord 6 165
theorem init6_165 : initialOK (boxAt 6 165) (cachedGrid 6 165) base6_165 = true ∧
    basicTree 6 165 base6_165 = true := by
  have h : (initialOK (boxAt 6 165) (cachedGrid 6 165) base6_165 &&
      basicTree 6 165 base6_165) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_165 : Prepared 6 165 := Or.inr ⟨base6_165,init6_165⟩
def base6_166 : Nat := baseWord 6 166
theorem init6_166 : initialOK (boxAt 6 166) (cachedGrid 6 166) base6_166 = true ∧
    basicTree 6 166 base6_166 = true := by
  have h : (initialOK (boxAt 6 166) (cachedGrid 6 166) base6_166 &&
      basicTree 6 166 base6_166) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_166 : Prepared 6 166 := Or.inr ⟨base6_166,init6_166⟩
def base6_167 : Nat := baseWord 6 167
theorem init6_167 : initialOK (boxAt 6 167) (cachedGrid 6 167) base6_167 = true ∧
    basicTree 6 167 base6_167 = true := by
  have h : (initialOK (boxAt 6 167) (cachedGrid 6 167) base6_167 &&
      basicTree 6 167 base6_167) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_167 : Prepared 6 167 := Or.inr ⟨base6_167,init6_167⟩
def base6_168 : Nat := baseWord 6 168
theorem init6_168 : initialOK (boxAt 6 168) (cachedGrid 6 168) base6_168 = true ∧
    basicTree 6 168 base6_168 = true := by
  have h : (initialOK (boxAt 6 168) (cachedGrid 6 168) base6_168 &&
      basicTree 6 168 base6_168) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_168 : Prepared 6 168 := Or.inr ⟨base6_168,init6_168⟩
def base6_169 : Nat := baseWord 6 169
theorem init6_169 : initialOK (boxAt 6 169) (cachedGrid 6 169) base6_169 = true ∧
    basicTree 6 169 base6_169 = true := by
  have h : (initialOK (boxAt 6 169) (cachedGrid 6 169) base6_169 &&
      basicTree 6 169 base6_169) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_169 : Prepared 6 169 := Or.inr ⟨base6_169,init6_169⟩
def base6_170 : Nat := baseWord 6 170
theorem init6_170 : initialOK (boxAt 6 170) (cachedGrid 6 170) base6_170 = true ∧
    basicTree 6 170 base6_170 = true := by
  have h : (initialOK (boxAt 6 170) (cachedGrid 6 170) base6_170 &&
      basicTree 6 170 base6_170) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_170 : Prepared 6 170 := Or.inr ⟨base6_170,init6_170⟩
def base6_171 : Nat := baseWord 6 171
theorem init6_171 : initialOK (boxAt 6 171) (cachedGrid 6 171) base6_171 = true ∧
    basicTree 6 171 base6_171 = true := by
  have h : (initialOK (boxAt 6 171) (cachedGrid 6 171) base6_171 &&
      basicTree 6 171 base6_171) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_171 : Prepared 6 171 := Or.inr ⟨base6_171,init6_171⟩
def base6_172 : Nat := baseWord 6 172
theorem init6_172 : initialOK (boxAt 6 172) (cachedGrid 6 172) base6_172 = true ∧
    basicTree 6 172 base6_172 = true := by
  have h : (initialOK (boxAt 6 172) (cachedGrid 6 172) base6_172 &&
      basicTree 6 172 base6_172) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_172 : Prepared 6 172 := Or.inr ⟨base6_172,init6_172⟩
def base6_173 : Nat := baseWord 6 173
theorem init6_173 : initialOK (boxAt 6 173) (cachedGrid 6 173) base6_173 = true ∧
    basicTree 6 173 base6_173 = true := by
  have h : (initialOK (boxAt 6 173) (cachedGrid 6 173) base6_173 &&
      basicTree 6 173 base6_173) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_173 : Prepared 6 173 := Or.inr ⟨base6_173,init6_173⟩
def base6_174 : Nat := baseWord 6 174
theorem init6_174 : initialOK (boxAt 6 174) (cachedGrid 6 174) base6_174 = true ∧
    basicTree 6 174 base6_174 = true := by
  have h : (initialOK (boxAt 6 174) (cachedGrid 6 174) base6_174 &&
      basicTree 6 174 base6_174) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_174 : Prepared 6 174 := Or.inr ⟨base6_174,init6_174⟩
def base6_175 : Nat := baseWord 6 175
theorem init6_175 : initialOK (boxAt 6 175) (cachedGrid 6 175) base6_175 = true ∧
    basicTree 6 175 base6_175 = true := by
  have h : (initialOK (boxAt 6 175) (cachedGrid 6 175) base6_175 &&
      basicTree 6 175 base6_175) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_175 : Prepared 6 175 := Or.inr ⟨base6_175,init6_175⟩

end Stage8Universal.D512
