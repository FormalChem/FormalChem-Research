import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_160 : Nat := baseWord 11 160
theorem init11_160 : initialOK (boxAt 11 160) (cachedGrid 11 160) base11_160 = true ∧
    basicTree 11 160 base11_160 = true := by
  have h : (initialOK (boxAt 11 160) (cachedGrid 11 160) base11_160 &&
      basicTree 11 160 base11_160) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_160 : Prepared 11 160 := Or.inr ⟨base11_160,init11_160⟩
def base11_161 : Nat := baseWord 11 161
theorem init11_161 : initialOK (boxAt 11 161) (cachedGrid 11 161) base11_161 = true ∧
    basicTree 11 161 base11_161 = true := by
  have h : (initialOK (boxAt 11 161) (cachedGrid 11 161) base11_161 &&
      basicTree 11 161 base11_161) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_161 : Prepared 11 161 := Or.inr ⟨base11_161,init11_161⟩
def base11_162 : Nat := baseWord 11 162
theorem init11_162 : initialOK (boxAt 11 162) (cachedGrid 11 162) base11_162 = true ∧
    basicTree 11 162 base11_162 = true := by
  have h : (initialOK (boxAt 11 162) (cachedGrid 11 162) base11_162 &&
      basicTree 11 162 base11_162) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_162 : Prepared 11 162 := Or.inr ⟨base11_162,init11_162⟩
def base11_163 : Nat := baseWord 11 163
theorem init11_163 : initialOK (boxAt 11 163) (cachedGrid 11 163) base11_163 = true ∧
    basicTree 11 163 base11_163 = true := by
  have h : (initialOK (boxAt 11 163) (cachedGrid 11 163) base11_163 &&
      basicTree 11 163 base11_163) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_163 : Prepared 11 163 := Or.inr ⟨base11_163,init11_163⟩
def base11_164 : Nat := baseWord 11 164
theorem init11_164 : initialOK (boxAt 11 164) (cachedGrid 11 164) base11_164 = true ∧
    basicTree 11 164 base11_164 = true := by
  have h : (initialOK (boxAt 11 164) (cachedGrid 11 164) base11_164 &&
      basicTree 11 164 base11_164) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_164 : Prepared 11 164 := Or.inr ⟨base11_164,init11_164⟩
def base11_165 : Nat := baseWord 11 165
theorem init11_165 : initialOK (boxAt 11 165) (cachedGrid 11 165) base11_165 = true ∧
    basicTree 11 165 base11_165 = true := by
  have h : (initialOK (boxAt 11 165) (cachedGrid 11 165) base11_165 &&
      basicTree 11 165 base11_165) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_165 : Prepared 11 165 := Or.inr ⟨base11_165,init11_165⟩
def base11_166 : Nat := baseWord 11 166
theorem init11_166 : initialOK (boxAt 11 166) (cachedGrid 11 166) base11_166 = true ∧
    basicTree 11 166 base11_166 = true := by
  have h : (initialOK (boxAt 11 166) (cachedGrid 11 166) base11_166 &&
      basicTree 11 166 base11_166) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_166 : Prepared 11 166 := Or.inr ⟨base11_166,init11_166⟩
def base11_167 : Nat := baseWord 11 167
theorem init11_167 : initialOK (boxAt 11 167) (cachedGrid 11 167) base11_167 = true ∧
    basicTree 11 167 base11_167 = true := by
  have h : (initialOK (boxAt 11 167) (cachedGrid 11 167) base11_167 &&
      basicTree 11 167 base11_167) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_167 : Prepared 11 167 := Or.inr ⟨base11_167,init11_167⟩
def base11_168 : Nat := baseWord 11 168
theorem init11_168 : initialOK (boxAt 11 168) (cachedGrid 11 168) base11_168 = true ∧
    basicTree 11 168 base11_168 = true := by
  have h : (initialOK (boxAt 11 168) (cachedGrid 11 168) base11_168 &&
      basicTree 11 168 base11_168) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_168 : Prepared 11 168 := Or.inr ⟨base11_168,init11_168⟩
def base11_169 : Nat := baseWord 11 169
theorem init11_169 : initialOK (boxAt 11 169) (cachedGrid 11 169) base11_169 = true ∧
    basicTree 11 169 base11_169 = true := by
  have h : (initialOK (boxAt 11 169) (cachedGrid 11 169) base11_169 &&
      basicTree 11 169 base11_169) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_169 : Prepared 11 169 := Or.inr ⟨base11_169,init11_169⟩
def base11_170 : Nat := baseWord 11 170
theorem init11_170 : initialOK (boxAt 11 170) (cachedGrid 11 170) base11_170 = true ∧
    basicTree 11 170 base11_170 = true := by
  have h : (initialOK (boxAt 11 170) (cachedGrid 11 170) base11_170 &&
      basicTree 11 170 base11_170) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_170 : Prepared 11 170 := Or.inr ⟨base11_170,init11_170⟩
def base11_171 : Nat := baseWord 11 171
theorem init11_171 : initialOK (boxAt 11 171) (cachedGrid 11 171) base11_171 = true ∧
    basicTree 11 171 base11_171 = true := by
  have h : (initialOK (boxAt 11 171) (cachedGrid 11 171) base11_171 &&
      basicTree 11 171 base11_171) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_171 : Prepared 11 171 := Or.inr ⟨base11_171,init11_171⟩
def base11_172 : Nat := baseWord 11 172
theorem init11_172 : initialOK (boxAt 11 172) (cachedGrid 11 172) base11_172 = true ∧
    basicTree 11 172 base11_172 = true := by
  have h : (initialOK (boxAt 11 172) (cachedGrid 11 172) base11_172 &&
      basicTree 11 172 base11_172) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_172 : Prepared 11 172 := Or.inr ⟨base11_172,init11_172⟩
def base11_173 : Nat := baseWord 11 173
theorem init11_173 : initialOK (boxAt 11 173) (cachedGrid 11 173) base11_173 = true ∧
    basicTree 11 173 base11_173 = true := by
  have h : (initialOK (boxAt 11 173) (cachedGrid 11 173) base11_173 &&
      basicTree 11 173 base11_173) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_173 : Prepared 11 173 := Or.inr ⟨base11_173,init11_173⟩
def base11_174 : Nat := baseWord 11 174
theorem init11_174 : initialOK (boxAt 11 174) (cachedGrid 11 174) base11_174 = true ∧
    basicTree 11 174 base11_174 = true := by
  have h : (initialOK (boxAt 11 174) (cachedGrid 11 174) base11_174 &&
      basicTree 11 174 base11_174) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_174 : Prepared 11 174 := Or.inr ⟨base11_174,init11_174⟩
def base11_175 : Nat := baseWord 11 175
theorem init11_175 : initialOK (boxAt 11 175) (cachedGrid 11 175) base11_175 = true ∧
    basicTree 11 175 base11_175 = true := by
  have h : (initialOK (boxAt 11 175) (cachedGrid 11 175) base11_175 &&
      basicTree 11 175 base11_175) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_175 : Prepared 11 175 := Or.inr ⟨base11_175,init11_175⟩

end Stage8Universal.D512
