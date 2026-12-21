import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_160 : Nat := baseWord 8 160
theorem init8_160 : initialOK (boxAt 8 160) (cachedGrid 8 160) base8_160 = true ∧
    basicTree 8 160 base8_160 = true := by
  have h : (initialOK (boxAt 8 160) (cachedGrid 8 160) base8_160 &&
      basicTree 8 160 base8_160) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_160 : Prepared 8 160 := Or.inr ⟨base8_160,init8_160⟩
def base8_161 : Nat := baseWord 8 161
theorem init8_161 : initialOK (boxAt 8 161) (cachedGrid 8 161) base8_161 = true ∧
    basicTree 8 161 base8_161 = true := by
  have h : (initialOK (boxAt 8 161) (cachedGrid 8 161) base8_161 &&
      basicTree 8 161 base8_161) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_161 : Prepared 8 161 := Or.inr ⟨base8_161,init8_161⟩
def base8_162 : Nat := baseWord 8 162
theorem init8_162 : initialOK (boxAt 8 162) (cachedGrid 8 162) base8_162 = true ∧
    basicTree 8 162 base8_162 = true := by
  have h : (initialOK (boxAt 8 162) (cachedGrid 8 162) base8_162 &&
      basicTree 8 162 base8_162) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_162 : Prepared 8 162 := Or.inr ⟨base8_162,init8_162⟩
def base8_163 : Nat := baseWord 8 163
theorem init8_163 : initialOK (boxAt 8 163) (cachedGrid 8 163) base8_163 = true ∧
    basicTree 8 163 base8_163 = true := by
  have h : (initialOK (boxAt 8 163) (cachedGrid 8 163) base8_163 &&
      basicTree 8 163 base8_163) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_163 : Prepared 8 163 := Or.inr ⟨base8_163,init8_163⟩
def base8_164 : Nat := baseWord 8 164
theorem init8_164 : initialOK (boxAt 8 164) (cachedGrid 8 164) base8_164 = true ∧
    basicTree 8 164 base8_164 = true := by
  have h : (initialOK (boxAt 8 164) (cachedGrid 8 164) base8_164 &&
      basicTree 8 164 base8_164) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_164 : Prepared 8 164 := Or.inr ⟨base8_164,init8_164⟩
def base8_165 : Nat := baseWord 8 165
theorem init8_165 : initialOK (boxAt 8 165) (cachedGrid 8 165) base8_165 = true ∧
    basicTree 8 165 base8_165 = true := by
  have h : (initialOK (boxAt 8 165) (cachedGrid 8 165) base8_165 &&
      basicTree 8 165 base8_165) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_165 : Prepared 8 165 := Or.inr ⟨base8_165,init8_165⟩
def base8_166 : Nat := baseWord 8 166
theorem init8_166 : initialOK (boxAt 8 166) (cachedGrid 8 166) base8_166 = true ∧
    basicTree 8 166 base8_166 = true := by
  have h : (initialOK (boxAt 8 166) (cachedGrid 8 166) base8_166 &&
      basicTree 8 166 base8_166) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_166 : Prepared 8 166 := Or.inr ⟨base8_166,init8_166⟩
def base8_167 : Nat := baseWord 8 167
theorem init8_167 : initialOK (boxAt 8 167) (cachedGrid 8 167) base8_167 = true ∧
    basicTree 8 167 base8_167 = true := by
  have h : (initialOK (boxAt 8 167) (cachedGrid 8 167) base8_167 &&
      basicTree 8 167 base8_167) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_167 : Prepared 8 167 := Or.inr ⟨base8_167,init8_167⟩
def base8_168 : Nat := baseWord 8 168
theorem init8_168 : initialOK (boxAt 8 168) (cachedGrid 8 168) base8_168 = true ∧
    basicTree 8 168 base8_168 = true := by
  have h : (initialOK (boxAt 8 168) (cachedGrid 8 168) base8_168 &&
      basicTree 8 168 base8_168) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_168 : Prepared 8 168 := Or.inr ⟨base8_168,init8_168⟩
def base8_169 : Nat := baseWord 8 169
theorem init8_169 : initialOK (boxAt 8 169) (cachedGrid 8 169) base8_169 = true ∧
    basicTree 8 169 base8_169 = true := by
  have h : (initialOK (boxAt 8 169) (cachedGrid 8 169) base8_169 &&
      basicTree 8 169 base8_169) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_169 : Prepared 8 169 := Or.inr ⟨base8_169,init8_169⟩
def base8_170 : Nat := baseWord 8 170
theorem init8_170 : initialOK (boxAt 8 170) (cachedGrid 8 170) base8_170 = true ∧
    basicTree 8 170 base8_170 = true := by
  have h : (initialOK (boxAt 8 170) (cachedGrid 8 170) base8_170 &&
      basicTree 8 170 base8_170) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_170 : Prepared 8 170 := Or.inr ⟨base8_170,init8_170⟩
def base8_171 : Nat := baseWord 8 171
theorem init8_171 : initialOK (boxAt 8 171) (cachedGrid 8 171) base8_171 = true ∧
    basicTree 8 171 base8_171 = true := by
  have h : (initialOK (boxAt 8 171) (cachedGrid 8 171) base8_171 &&
      basicTree 8 171 base8_171) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_171 : Prepared 8 171 := Or.inr ⟨base8_171,init8_171⟩
def base8_172 : Nat := baseWord 8 172
theorem init8_172 : initialOK (boxAt 8 172) (cachedGrid 8 172) base8_172 = true ∧
    basicTree 8 172 base8_172 = true := by
  have h : (initialOK (boxAt 8 172) (cachedGrid 8 172) base8_172 &&
      basicTree 8 172 base8_172) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_172 : Prepared 8 172 := Or.inr ⟨base8_172,init8_172⟩
def base8_173 : Nat := baseWord 8 173
theorem init8_173 : initialOK (boxAt 8 173) (cachedGrid 8 173) base8_173 = true ∧
    basicTree 8 173 base8_173 = true := by
  have h : (initialOK (boxAt 8 173) (cachedGrid 8 173) base8_173 &&
      basicTree 8 173 base8_173) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_173 : Prepared 8 173 := Or.inr ⟨base8_173,init8_173⟩
def base8_174 : Nat := baseWord 8 174
theorem init8_174 : initialOK (boxAt 8 174) (cachedGrid 8 174) base8_174 = true ∧
    basicTree 8 174 base8_174 = true := by
  have h : (initialOK (boxAt 8 174) (cachedGrid 8 174) base8_174 &&
      basicTree 8 174 base8_174) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_174 : Prepared 8 174 := Or.inr ⟨base8_174,init8_174⟩
def base8_175 : Nat := baseWord 8 175
theorem init8_175 : initialOK (boxAt 8 175) (cachedGrid 8 175) base8_175 = true ∧
    basicTree 8 175 base8_175 = true := by
  have h : (initialOK (boxAt 8 175) (cachedGrid 8 175) base8_175 &&
      basicTree 8 175 base8_175) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_175 : Prepared 8 175 := Or.inr ⟨base8_175,init8_175⟩

end Stage8Universal.D512
