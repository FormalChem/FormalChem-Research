import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_160 : Nat := baseWord 5 160
theorem init5_160 : initialOK (boxAt 5 160) (cachedGrid 5 160) base5_160 = true ∧
    basicTree 5 160 base5_160 = true := by
  have h : (initialOK (boxAt 5 160) (cachedGrid 5 160) base5_160 &&
      basicTree 5 160 base5_160) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_160 : Prepared 5 160 := Or.inr ⟨base5_160,init5_160⟩
def base5_161 : Nat := baseWord 5 161
theorem init5_161 : initialOK (boxAt 5 161) (cachedGrid 5 161) base5_161 = true ∧
    basicTree 5 161 base5_161 = true := by
  have h : (initialOK (boxAt 5 161) (cachedGrid 5 161) base5_161 &&
      basicTree 5 161 base5_161) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_161 : Prepared 5 161 := Or.inr ⟨base5_161,init5_161⟩
def base5_162 : Nat := baseWord 5 162
theorem init5_162 : initialOK (boxAt 5 162) (cachedGrid 5 162) base5_162 = true ∧
    basicTree 5 162 base5_162 = true := by
  have h : (initialOK (boxAt 5 162) (cachedGrid 5 162) base5_162 &&
      basicTree 5 162 base5_162) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_162 : Prepared 5 162 := Or.inr ⟨base5_162,init5_162⟩
def base5_163 : Nat := baseWord 5 163
theorem init5_163 : initialOK (boxAt 5 163) (cachedGrid 5 163) base5_163 = true ∧
    basicTree 5 163 base5_163 = true := by
  have h : (initialOK (boxAt 5 163) (cachedGrid 5 163) base5_163 &&
      basicTree 5 163 base5_163) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_163 : Prepared 5 163 := Or.inr ⟨base5_163,init5_163⟩
def base5_164 : Nat := baseWord 5 164
theorem init5_164 : initialOK (boxAt 5 164) (cachedGrid 5 164) base5_164 = true ∧
    basicTree 5 164 base5_164 = true := by
  have h : (initialOK (boxAt 5 164) (cachedGrid 5 164) base5_164 &&
      basicTree 5 164 base5_164) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_164 : Prepared 5 164 := Or.inr ⟨base5_164,init5_164⟩
def base5_165 : Nat := baseWord 5 165
theorem init5_165 : initialOK (boxAt 5 165) (cachedGrid 5 165) base5_165 = true ∧
    basicTree 5 165 base5_165 = true := by
  have h : (initialOK (boxAt 5 165) (cachedGrid 5 165) base5_165 &&
      basicTree 5 165 base5_165) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_165 : Prepared 5 165 := Or.inr ⟨base5_165,init5_165⟩
def base5_166 : Nat := baseWord 5 166
theorem init5_166 : initialOK (boxAt 5 166) (cachedGrid 5 166) base5_166 = true ∧
    basicTree 5 166 base5_166 = true := by
  have h : (initialOK (boxAt 5 166) (cachedGrid 5 166) base5_166 &&
      basicTree 5 166 base5_166) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_166 : Prepared 5 166 := Or.inr ⟨base5_166,init5_166⟩
def base5_167 : Nat := baseWord 5 167
theorem init5_167 : initialOK (boxAt 5 167) (cachedGrid 5 167) base5_167 = true ∧
    basicTree 5 167 base5_167 = true := by
  have h : (initialOK (boxAt 5 167) (cachedGrid 5 167) base5_167 &&
      basicTree 5 167 base5_167) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_167 : Prepared 5 167 := Or.inr ⟨base5_167,init5_167⟩
def base5_168 : Nat := baseWord 5 168
theorem init5_168 : initialOK (boxAt 5 168) (cachedGrid 5 168) base5_168 = true ∧
    basicTree 5 168 base5_168 = true := by
  have h : (initialOK (boxAt 5 168) (cachedGrid 5 168) base5_168 &&
      basicTree 5 168 base5_168) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_168 : Prepared 5 168 := Or.inr ⟨base5_168,init5_168⟩
def base5_169 : Nat := baseWord 5 169
theorem init5_169 : initialOK (boxAt 5 169) (cachedGrid 5 169) base5_169 = true ∧
    basicTree 5 169 base5_169 = true := by
  have h : (initialOK (boxAt 5 169) (cachedGrid 5 169) base5_169 &&
      basicTree 5 169 base5_169) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_169 : Prepared 5 169 := Or.inr ⟨base5_169,init5_169⟩
def base5_170 : Nat := baseWord 5 170
theorem init5_170 : initialOK (boxAt 5 170) (cachedGrid 5 170) base5_170 = true ∧
    basicTree 5 170 base5_170 = true := by
  have h : (initialOK (boxAt 5 170) (cachedGrid 5 170) base5_170 &&
      basicTree 5 170 base5_170) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_170 : Prepared 5 170 := Or.inr ⟨base5_170,init5_170⟩
def base5_171 : Nat := baseWord 5 171
theorem init5_171 : initialOK (boxAt 5 171) (cachedGrid 5 171) base5_171 = true ∧
    basicTree 5 171 base5_171 = true := by
  have h : (initialOK (boxAt 5 171) (cachedGrid 5 171) base5_171 &&
      basicTree 5 171 base5_171) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_171 : Prepared 5 171 := Or.inr ⟨base5_171,init5_171⟩
def base5_172 : Nat := baseWord 5 172
theorem init5_172 : initialOK (boxAt 5 172) (cachedGrid 5 172) base5_172 = true ∧
    basicTree 5 172 base5_172 = true := by
  have h : (initialOK (boxAt 5 172) (cachedGrid 5 172) base5_172 &&
      basicTree 5 172 base5_172) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_172 : Prepared 5 172 := Or.inr ⟨base5_172,init5_172⟩
def base5_173 : Nat := baseWord 5 173
theorem init5_173 : initialOK (boxAt 5 173) (cachedGrid 5 173) base5_173 = true ∧
    basicTree 5 173 base5_173 = true := by
  have h : (initialOK (boxAt 5 173) (cachedGrid 5 173) base5_173 &&
      basicTree 5 173 base5_173) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_173 : Prepared 5 173 := Or.inr ⟨base5_173,init5_173⟩
def base5_174 : Nat := baseWord 5 174
theorem init5_174 : initialOK (boxAt 5 174) (cachedGrid 5 174) base5_174 = true ∧
    basicTree 5 174 base5_174 = true := by
  have h : (initialOK (boxAt 5 174) (cachedGrid 5 174) base5_174 &&
      basicTree 5 174 base5_174) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_174 : Prepared 5 174 := Or.inr ⟨base5_174,init5_174⟩
def base5_175 : Nat := baseWord 5 175
theorem init5_175 : initialOK (boxAt 5 175) (cachedGrid 5 175) base5_175 = true ∧
    basicTree 5 175 base5_175 = true := by
  have h : (initialOK (boxAt 5 175) (cachedGrid 5 175) base5_175 &&
      basicTree 5 175 base5_175) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_175 : Prepared 5 175 := Or.inr ⟨base5_175,init5_175⟩

end Stage8Universal.D512
