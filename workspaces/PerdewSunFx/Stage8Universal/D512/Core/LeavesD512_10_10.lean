import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_160 : Nat := baseWord 10 160
theorem init10_160 : initialOK (boxAt 10 160) (cachedGrid 10 160) base10_160 = true ∧
    basicTree 10 160 base10_160 = true := by
  have h : (initialOK (boxAt 10 160) (cachedGrid 10 160) base10_160 &&
      basicTree 10 160 base10_160) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_160 : Prepared 10 160 := Or.inr ⟨base10_160,init10_160⟩
def base10_161 : Nat := baseWord 10 161
theorem init10_161 : initialOK (boxAt 10 161) (cachedGrid 10 161) base10_161 = true ∧
    basicTree 10 161 base10_161 = true := by
  have h : (initialOK (boxAt 10 161) (cachedGrid 10 161) base10_161 &&
      basicTree 10 161 base10_161) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_161 : Prepared 10 161 := Or.inr ⟨base10_161,init10_161⟩
def base10_162 : Nat := baseWord 10 162
theorem init10_162 : initialOK (boxAt 10 162) (cachedGrid 10 162) base10_162 = true ∧
    basicTree 10 162 base10_162 = true := by
  have h : (initialOK (boxAt 10 162) (cachedGrid 10 162) base10_162 &&
      basicTree 10 162 base10_162) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_162 : Prepared 10 162 := Or.inr ⟨base10_162,init10_162⟩
def base10_163 : Nat := baseWord 10 163
theorem init10_163 : initialOK (boxAt 10 163) (cachedGrid 10 163) base10_163 = true ∧
    basicTree 10 163 base10_163 = true := by
  have h : (initialOK (boxAt 10 163) (cachedGrid 10 163) base10_163 &&
      basicTree 10 163 base10_163) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_163 : Prepared 10 163 := Or.inr ⟨base10_163,init10_163⟩
def base10_164 : Nat := baseWord 10 164
theorem init10_164 : initialOK (boxAt 10 164) (cachedGrid 10 164) base10_164 = true ∧
    basicTree 10 164 base10_164 = true := by
  have h : (initialOK (boxAt 10 164) (cachedGrid 10 164) base10_164 &&
      basicTree 10 164 base10_164) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_164 : Prepared 10 164 := Or.inr ⟨base10_164,init10_164⟩
def base10_165 : Nat := baseWord 10 165
theorem init10_165 : initialOK (boxAt 10 165) (cachedGrid 10 165) base10_165 = true ∧
    basicTree 10 165 base10_165 = true := by
  have h : (initialOK (boxAt 10 165) (cachedGrid 10 165) base10_165 &&
      basicTree 10 165 base10_165) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_165 : Prepared 10 165 := Or.inr ⟨base10_165,init10_165⟩
def base10_166 : Nat := baseWord 10 166
theorem init10_166 : initialOK (boxAt 10 166) (cachedGrid 10 166) base10_166 = true ∧
    basicTree 10 166 base10_166 = true := by
  have h : (initialOK (boxAt 10 166) (cachedGrid 10 166) base10_166 &&
      basicTree 10 166 base10_166) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_166 : Prepared 10 166 := Or.inr ⟨base10_166,init10_166⟩
def base10_167 : Nat := baseWord 10 167
theorem init10_167 : initialOK (boxAt 10 167) (cachedGrid 10 167) base10_167 = true ∧
    basicTree 10 167 base10_167 = true := by
  have h : (initialOK (boxAt 10 167) (cachedGrid 10 167) base10_167 &&
      basicTree 10 167 base10_167) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_167 : Prepared 10 167 := Or.inr ⟨base10_167,init10_167⟩
def base10_168 : Nat := baseWord 10 168
theorem init10_168 : initialOK (boxAt 10 168) (cachedGrid 10 168) base10_168 = true ∧
    basicTree 10 168 base10_168 = true := by
  have h : (initialOK (boxAt 10 168) (cachedGrid 10 168) base10_168 &&
      basicTree 10 168 base10_168) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_168 : Prepared 10 168 := Or.inr ⟨base10_168,init10_168⟩
def base10_169 : Nat := baseWord 10 169
theorem init10_169 : initialOK (boxAt 10 169) (cachedGrid 10 169) base10_169 = true ∧
    basicTree 10 169 base10_169 = true := by
  have h : (initialOK (boxAt 10 169) (cachedGrid 10 169) base10_169 &&
      basicTree 10 169 base10_169) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_169 : Prepared 10 169 := Or.inr ⟨base10_169,init10_169⟩
def base10_170 : Nat := baseWord 10 170
theorem init10_170 : initialOK (boxAt 10 170) (cachedGrid 10 170) base10_170 = true ∧
    basicTree 10 170 base10_170 = true := by
  have h : (initialOK (boxAt 10 170) (cachedGrid 10 170) base10_170 &&
      basicTree 10 170 base10_170) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_170 : Prepared 10 170 := Or.inr ⟨base10_170,init10_170⟩
def base10_171 : Nat := baseWord 10 171
theorem init10_171 : initialOK (boxAt 10 171) (cachedGrid 10 171) base10_171 = true ∧
    basicTree 10 171 base10_171 = true := by
  have h : (initialOK (boxAt 10 171) (cachedGrid 10 171) base10_171 &&
      basicTree 10 171 base10_171) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_171 : Prepared 10 171 := Or.inr ⟨base10_171,init10_171⟩
def base10_172 : Nat := baseWord 10 172
theorem init10_172 : initialOK (boxAt 10 172) (cachedGrid 10 172) base10_172 = true ∧
    basicTree 10 172 base10_172 = true := by
  have h : (initialOK (boxAt 10 172) (cachedGrid 10 172) base10_172 &&
      basicTree 10 172 base10_172) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_172 : Prepared 10 172 := Or.inr ⟨base10_172,init10_172⟩
def base10_173 : Nat := baseWord 10 173
theorem init10_173 : initialOK (boxAt 10 173) (cachedGrid 10 173) base10_173 = true ∧
    basicTree 10 173 base10_173 = true := by
  have h : (initialOK (boxAt 10 173) (cachedGrid 10 173) base10_173 &&
      basicTree 10 173 base10_173) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_173 : Prepared 10 173 := Or.inr ⟨base10_173,init10_173⟩
def base10_174 : Nat := baseWord 10 174
theorem init10_174 : initialOK (boxAt 10 174) (cachedGrid 10 174) base10_174 = true ∧
    basicTree 10 174 base10_174 = true := by
  have h : (initialOK (boxAt 10 174) (cachedGrid 10 174) base10_174 &&
      basicTree 10 174 base10_174) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_174 : Prepared 10 174 := Or.inr ⟨base10_174,init10_174⟩
def base10_175 : Nat := baseWord 10 175
theorem init10_175 : initialOK (boxAt 10 175) (cachedGrid 10 175) base10_175 = true ∧
    basicTree 10 175 base10_175 = true := by
  have h : (initialOK (boxAt 10 175) (cachedGrid 10 175) base10_175 &&
      basicTree 10 175 base10_175) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_175 : Prepared 10 175 := Or.inr ⟨base10_175,init10_175⟩

end Stage8Universal.D512
