import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_160 : Nat := baseWord 9 160
theorem init9_160 : initialOK (boxAt 9 160) (cachedGrid 9 160) base9_160 = true ∧
    basicTree 9 160 base9_160 = true := by
  have h : (initialOK (boxAt 9 160) (cachedGrid 9 160) base9_160 &&
      basicTree 9 160 base9_160) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_160 : Prepared 9 160 := Or.inr ⟨base9_160,init9_160⟩
def base9_161 : Nat := baseWord 9 161
theorem init9_161 : initialOK (boxAt 9 161) (cachedGrid 9 161) base9_161 = true ∧
    basicTree 9 161 base9_161 = true := by
  have h : (initialOK (boxAt 9 161) (cachedGrid 9 161) base9_161 &&
      basicTree 9 161 base9_161) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_161 : Prepared 9 161 := Or.inr ⟨base9_161,init9_161⟩
def base9_162 : Nat := baseWord 9 162
theorem init9_162 : initialOK (boxAt 9 162) (cachedGrid 9 162) base9_162 = true ∧
    basicTree 9 162 base9_162 = true := by
  have h : (initialOK (boxAt 9 162) (cachedGrid 9 162) base9_162 &&
      basicTree 9 162 base9_162) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_162 : Prepared 9 162 := Or.inr ⟨base9_162,init9_162⟩
def base9_163 : Nat := baseWord 9 163
theorem init9_163 : initialOK (boxAt 9 163) (cachedGrid 9 163) base9_163 = true ∧
    basicTree 9 163 base9_163 = true := by
  have h : (initialOK (boxAt 9 163) (cachedGrid 9 163) base9_163 &&
      basicTree 9 163 base9_163) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_163 : Prepared 9 163 := Or.inr ⟨base9_163,init9_163⟩
def base9_164 : Nat := baseWord 9 164
theorem init9_164 : initialOK (boxAt 9 164) (cachedGrid 9 164) base9_164 = true ∧
    basicTree 9 164 base9_164 = true := by
  have h : (initialOK (boxAt 9 164) (cachedGrid 9 164) base9_164 &&
      basicTree 9 164 base9_164) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_164 : Prepared 9 164 := Or.inr ⟨base9_164,init9_164⟩
def base9_165 : Nat := baseWord 9 165
theorem init9_165 : initialOK (boxAt 9 165) (cachedGrid 9 165) base9_165 = true ∧
    basicTree 9 165 base9_165 = true := by
  have h : (initialOK (boxAt 9 165) (cachedGrid 9 165) base9_165 &&
      basicTree 9 165 base9_165) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_165 : Prepared 9 165 := Or.inr ⟨base9_165,init9_165⟩
def base9_166 : Nat := baseWord 9 166
theorem init9_166 : initialOK (boxAt 9 166) (cachedGrid 9 166) base9_166 = true ∧
    basicTree 9 166 base9_166 = true := by
  have h : (initialOK (boxAt 9 166) (cachedGrid 9 166) base9_166 &&
      basicTree 9 166 base9_166) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_166 : Prepared 9 166 := Or.inr ⟨base9_166,init9_166⟩
def base9_167 : Nat := baseWord 9 167
theorem init9_167 : initialOK (boxAt 9 167) (cachedGrid 9 167) base9_167 = true ∧
    basicTree 9 167 base9_167 = true := by
  have h : (initialOK (boxAt 9 167) (cachedGrid 9 167) base9_167 &&
      basicTree 9 167 base9_167) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_167 : Prepared 9 167 := Or.inr ⟨base9_167,init9_167⟩
def base9_168 : Nat := baseWord 9 168
theorem init9_168 : initialOK (boxAt 9 168) (cachedGrid 9 168) base9_168 = true ∧
    basicTree 9 168 base9_168 = true := by
  have h : (initialOK (boxAt 9 168) (cachedGrid 9 168) base9_168 &&
      basicTree 9 168 base9_168) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_168 : Prepared 9 168 := Or.inr ⟨base9_168,init9_168⟩
def base9_169 : Nat := baseWord 9 169
theorem init9_169 : initialOK (boxAt 9 169) (cachedGrid 9 169) base9_169 = true ∧
    basicTree 9 169 base9_169 = true := by
  have h : (initialOK (boxAt 9 169) (cachedGrid 9 169) base9_169 &&
      basicTree 9 169 base9_169) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_169 : Prepared 9 169 := Or.inr ⟨base9_169,init9_169⟩
def base9_170 : Nat := baseWord 9 170
theorem init9_170 : initialOK (boxAt 9 170) (cachedGrid 9 170) base9_170 = true ∧
    basicTree 9 170 base9_170 = true := by
  have h : (initialOK (boxAt 9 170) (cachedGrid 9 170) base9_170 &&
      basicTree 9 170 base9_170) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_170 : Prepared 9 170 := Or.inr ⟨base9_170,init9_170⟩
def base9_171 : Nat := baseWord 9 171
theorem init9_171 : initialOK (boxAt 9 171) (cachedGrid 9 171) base9_171 = true ∧
    basicTree 9 171 base9_171 = true := by
  have h : (initialOK (boxAt 9 171) (cachedGrid 9 171) base9_171 &&
      basicTree 9 171 base9_171) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_171 : Prepared 9 171 := Or.inr ⟨base9_171,init9_171⟩
def base9_172 : Nat := baseWord 9 172
theorem init9_172 : initialOK (boxAt 9 172) (cachedGrid 9 172) base9_172 = true ∧
    basicTree 9 172 base9_172 = true := by
  have h : (initialOK (boxAt 9 172) (cachedGrid 9 172) base9_172 &&
      basicTree 9 172 base9_172) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_172 : Prepared 9 172 := Or.inr ⟨base9_172,init9_172⟩
def base9_173 : Nat := baseWord 9 173
theorem init9_173 : initialOK (boxAt 9 173) (cachedGrid 9 173) base9_173 = true ∧
    basicTree 9 173 base9_173 = true := by
  have h : (initialOK (boxAt 9 173) (cachedGrid 9 173) base9_173 &&
      basicTree 9 173 base9_173) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_173 : Prepared 9 173 := Or.inr ⟨base9_173,init9_173⟩
def base9_174 : Nat := baseWord 9 174
theorem init9_174 : initialOK (boxAt 9 174) (cachedGrid 9 174) base9_174 = true ∧
    basicTree 9 174 base9_174 = true := by
  have h : (initialOK (boxAt 9 174) (cachedGrid 9 174) base9_174 &&
      basicTree 9 174 base9_174) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_174 : Prepared 9 174 := Or.inr ⟨base9_174,init9_174⟩
def base9_175 : Nat := baseWord 9 175
theorem init9_175 : initialOK (boxAt 9 175) (cachedGrid 9 175) base9_175 = true ∧
    basicTree 9 175 base9_175 = true := by
  have h : (initialOK (boxAt 9 175) (cachedGrid 9 175) base9_175 &&
      basicTree 9 175 base9_175) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_175 : Prepared 9 175 := Or.inr ⟨base9_175,init9_175⟩

end Stage8Universal.D512
