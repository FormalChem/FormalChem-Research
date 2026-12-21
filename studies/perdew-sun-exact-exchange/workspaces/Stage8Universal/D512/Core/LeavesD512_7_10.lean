import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_160 : Nat := baseWord 7 160
theorem init7_160 : initialOK (boxAt 7 160) (cachedGrid 7 160) base7_160 = true ∧
    basicTree 7 160 base7_160 = true := by
  have h : (initialOK (boxAt 7 160) (cachedGrid 7 160) base7_160 &&
      basicTree 7 160 base7_160) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_160 : Prepared 7 160 := Or.inr ⟨base7_160,init7_160⟩
def base7_161 : Nat := baseWord 7 161
theorem init7_161 : initialOK (boxAt 7 161) (cachedGrid 7 161) base7_161 = true ∧
    basicTree 7 161 base7_161 = true := by
  have h : (initialOK (boxAt 7 161) (cachedGrid 7 161) base7_161 &&
      basicTree 7 161 base7_161) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_161 : Prepared 7 161 := Or.inr ⟨base7_161,init7_161⟩
def base7_162 : Nat := baseWord 7 162
theorem init7_162 : initialOK (boxAt 7 162) (cachedGrid 7 162) base7_162 = true ∧
    basicTree 7 162 base7_162 = true := by
  have h : (initialOK (boxAt 7 162) (cachedGrid 7 162) base7_162 &&
      basicTree 7 162 base7_162) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_162 : Prepared 7 162 := Or.inr ⟨base7_162,init7_162⟩
def base7_163 : Nat := baseWord 7 163
theorem init7_163 : initialOK (boxAt 7 163) (cachedGrid 7 163) base7_163 = true ∧
    basicTree 7 163 base7_163 = true := by
  have h : (initialOK (boxAt 7 163) (cachedGrid 7 163) base7_163 &&
      basicTree 7 163 base7_163) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_163 : Prepared 7 163 := Or.inr ⟨base7_163,init7_163⟩
def base7_164 : Nat := baseWord 7 164
theorem init7_164 : initialOK (boxAt 7 164) (cachedGrid 7 164) base7_164 = true ∧
    basicTree 7 164 base7_164 = true := by
  have h : (initialOK (boxAt 7 164) (cachedGrid 7 164) base7_164 &&
      basicTree 7 164 base7_164) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_164 : Prepared 7 164 := Or.inr ⟨base7_164,init7_164⟩
def base7_165 : Nat := baseWord 7 165
theorem init7_165 : initialOK (boxAt 7 165) (cachedGrid 7 165) base7_165 = true ∧
    basicTree 7 165 base7_165 = true := by
  have h : (initialOK (boxAt 7 165) (cachedGrid 7 165) base7_165 &&
      basicTree 7 165 base7_165) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_165 : Prepared 7 165 := Or.inr ⟨base7_165,init7_165⟩
def base7_166 : Nat := baseWord 7 166
theorem init7_166 : initialOK (boxAt 7 166) (cachedGrid 7 166) base7_166 = true ∧
    basicTree 7 166 base7_166 = true := by
  have h : (initialOK (boxAt 7 166) (cachedGrid 7 166) base7_166 &&
      basicTree 7 166 base7_166) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_166 : Prepared 7 166 := Or.inr ⟨base7_166,init7_166⟩
def base7_167 : Nat := baseWord 7 167
theorem init7_167 : initialOK (boxAt 7 167) (cachedGrid 7 167) base7_167 = true ∧
    basicTree 7 167 base7_167 = true := by
  have h : (initialOK (boxAt 7 167) (cachedGrid 7 167) base7_167 &&
      basicTree 7 167 base7_167) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_167 : Prepared 7 167 := Or.inr ⟨base7_167,init7_167⟩
def base7_168 : Nat := baseWord 7 168
theorem init7_168 : initialOK (boxAt 7 168) (cachedGrid 7 168) base7_168 = true ∧
    basicTree 7 168 base7_168 = true := by
  have h : (initialOK (boxAt 7 168) (cachedGrid 7 168) base7_168 &&
      basicTree 7 168 base7_168) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_168 : Prepared 7 168 := Or.inr ⟨base7_168,init7_168⟩
def base7_169 : Nat := baseWord 7 169
theorem init7_169 : initialOK (boxAt 7 169) (cachedGrid 7 169) base7_169 = true ∧
    basicTree 7 169 base7_169 = true := by
  have h : (initialOK (boxAt 7 169) (cachedGrid 7 169) base7_169 &&
      basicTree 7 169 base7_169) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_169 : Prepared 7 169 := Or.inr ⟨base7_169,init7_169⟩
def base7_170 : Nat := baseWord 7 170
theorem init7_170 : initialOK (boxAt 7 170) (cachedGrid 7 170) base7_170 = true ∧
    basicTree 7 170 base7_170 = true := by
  have h : (initialOK (boxAt 7 170) (cachedGrid 7 170) base7_170 &&
      basicTree 7 170 base7_170) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_170 : Prepared 7 170 := Or.inr ⟨base7_170,init7_170⟩
def base7_171 : Nat := baseWord 7 171
theorem init7_171 : initialOK (boxAt 7 171) (cachedGrid 7 171) base7_171 = true ∧
    basicTree 7 171 base7_171 = true := by
  have h : (initialOK (boxAt 7 171) (cachedGrid 7 171) base7_171 &&
      basicTree 7 171 base7_171) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_171 : Prepared 7 171 := Or.inr ⟨base7_171,init7_171⟩
def base7_172 : Nat := baseWord 7 172
theorem init7_172 : initialOK (boxAt 7 172) (cachedGrid 7 172) base7_172 = true ∧
    basicTree 7 172 base7_172 = true := by
  have h : (initialOK (boxAt 7 172) (cachedGrid 7 172) base7_172 &&
      basicTree 7 172 base7_172) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_172 : Prepared 7 172 := Or.inr ⟨base7_172,init7_172⟩
def base7_173 : Nat := baseWord 7 173
theorem init7_173 : initialOK (boxAt 7 173) (cachedGrid 7 173) base7_173 = true ∧
    basicTree 7 173 base7_173 = true := by
  have h : (initialOK (boxAt 7 173) (cachedGrid 7 173) base7_173 &&
      basicTree 7 173 base7_173) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_173 : Prepared 7 173 := Or.inr ⟨base7_173,init7_173⟩
def base7_174 : Nat := baseWord 7 174
theorem init7_174 : initialOK (boxAt 7 174) (cachedGrid 7 174) base7_174 = true ∧
    basicTree 7 174 base7_174 = true := by
  have h : (initialOK (boxAt 7 174) (cachedGrid 7 174) base7_174 &&
      basicTree 7 174 base7_174) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_174 : Prepared 7 174 := Or.inr ⟨base7_174,init7_174⟩
def base7_175 : Nat := baseWord 7 175
theorem init7_175 : initialOK (boxAt 7 175) (cachedGrid 7 175) base7_175 = true ∧
    basicTree 7 175 base7_175 = true := by
  have h : (initialOK (boxAt 7 175) (cachedGrid 7 175) base7_175 &&
      basicTree 7 175 base7_175) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_175 : Prepared 7 175 := Or.inr ⟨base7_175,init7_175⟩

end Stage8Universal.D512
