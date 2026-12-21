import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_160 : Nat := baseWord 4 160
theorem init4_160 : initialOK (boxAt 4 160) (cachedGrid 4 160) base4_160 = true ∧
    basicTree 4 160 base4_160 = true := by
  have h : (initialOK (boxAt 4 160) (cachedGrid 4 160) base4_160 &&
      basicTree 4 160 base4_160) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_160 : Prepared 4 160 := Or.inr ⟨base4_160,init4_160⟩
def base4_161 : Nat := baseWord 4 161
theorem init4_161 : initialOK (boxAt 4 161) (cachedGrid 4 161) base4_161 = true ∧
    basicTree 4 161 base4_161 = true := by
  have h : (initialOK (boxAt 4 161) (cachedGrid 4 161) base4_161 &&
      basicTree 4 161 base4_161) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_161 : Prepared 4 161 := Or.inr ⟨base4_161,init4_161⟩
def base4_162 : Nat := baseWord 4 162
theorem init4_162 : initialOK (boxAt 4 162) (cachedGrid 4 162) base4_162 = true ∧
    basicTree 4 162 base4_162 = true := by
  have h : (initialOK (boxAt 4 162) (cachedGrid 4 162) base4_162 &&
      basicTree 4 162 base4_162) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_162 : Prepared 4 162 := Or.inr ⟨base4_162,init4_162⟩
def base4_163 : Nat := baseWord 4 163
theorem init4_163 : initialOK (boxAt 4 163) (cachedGrid 4 163) base4_163 = true ∧
    basicTree 4 163 base4_163 = true := by
  have h : (initialOK (boxAt 4 163) (cachedGrid 4 163) base4_163 &&
      basicTree 4 163 base4_163) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_163 : Prepared 4 163 := Or.inr ⟨base4_163,init4_163⟩
def base4_164 : Nat := baseWord 4 164
theorem init4_164 : initialOK (boxAt 4 164) (cachedGrid 4 164) base4_164 = true ∧
    basicTree 4 164 base4_164 = true := by
  have h : (initialOK (boxAt 4 164) (cachedGrid 4 164) base4_164 &&
      basicTree 4 164 base4_164) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_164 : Prepared 4 164 := Or.inr ⟨base4_164,init4_164⟩
def base4_165 : Nat := baseWord 4 165
theorem init4_165 : initialOK (boxAt 4 165) (cachedGrid 4 165) base4_165 = true ∧
    basicTree 4 165 base4_165 = true := by
  have h : (initialOK (boxAt 4 165) (cachedGrid 4 165) base4_165 &&
      basicTree 4 165 base4_165) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_165 : Prepared 4 165 := Or.inr ⟨base4_165,init4_165⟩
def base4_166 : Nat := baseWord 4 166
theorem init4_166 : initialOK (boxAt 4 166) (cachedGrid 4 166) base4_166 = true ∧
    basicTree 4 166 base4_166 = true := by
  have h : (initialOK (boxAt 4 166) (cachedGrid 4 166) base4_166 &&
      basicTree 4 166 base4_166) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_166 : Prepared 4 166 := Or.inr ⟨base4_166,init4_166⟩
def base4_167 : Nat := baseWord 4 167
theorem init4_167 : initialOK (boxAt 4 167) (cachedGrid 4 167) base4_167 = true ∧
    basicTree 4 167 base4_167 = true := by
  have h : (initialOK (boxAt 4 167) (cachedGrid 4 167) base4_167 &&
      basicTree 4 167 base4_167) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_167 : Prepared 4 167 := Or.inr ⟨base4_167,init4_167⟩
def base4_168 : Nat := baseWord 4 168
theorem init4_168 : initialOK (boxAt 4 168) (cachedGrid 4 168) base4_168 = true ∧
    basicTree 4 168 base4_168 = true := by
  have h : (initialOK (boxAt 4 168) (cachedGrid 4 168) base4_168 &&
      basicTree 4 168 base4_168) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_168 : Prepared 4 168 := Or.inr ⟨base4_168,init4_168⟩
def base4_169 : Nat := baseWord 4 169
theorem init4_169 : initialOK (boxAt 4 169) (cachedGrid 4 169) base4_169 = true ∧
    basicTree 4 169 base4_169 = true := by
  have h : (initialOK (boxAt 4 169) (cachedGrid 4 169) base4_169 &&
      basicTree 4 169 base4_169) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_169 : Prepared 4 169 := Or.inr ⟨base4_169,init4_169⟩
def base4_170 : Nat := baseWord 4 170
theorem init4_170 : initialOK (boxAt 4 170) (cachedGrid 4 170) base4_170 = true ∧
    basicTree 4 170 base4_170 = true := by
  have h : (initialOK (boxAt 4 170) (cachedGrid 4 170) base4_170 &&
      basicTree 4 170 base4_170) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_170 : Prepared 4 170 := Or.inr ⟨base4_170,init4_170⟩
def base4_171 : Nat := baseWord 4 171
theorem init4_171 : initialOK (boxAt 4 171) (cachedGrid 4 171) base4_171 = true ∧
    basicTree 4 171 base4_171 = true := by
  have h : (initialOK (boxAt 4 171) (cachedGrid 4 171) base4_171 &&
      basicTree 4 171 base4_171) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_171 : Prepared 4 171 := Or.inr ⟨base4_171,init4_171⟩
def base4_172 : Nat := baseWord 4 172
theorem init4_172 : initialOK (boxAt 4 172) (cachedGrid 4 172) base4_172 = true ∧
    basicTree 4 172 base4_172 = true := by
  have h : (initialOK (boxAt 4 172) (cachedGrid 4 172) base4_172 &&
      basicTree 4 172 base4_172) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_172 : Prepared 4 172 := Or.inr ⟨base4_172,init4_172⟩
def base4_173 : Nat := baseWord 4 173
theorem init4_173 : initialOK (boxAt 4 173) (cachedGrid 4 173) base4_173 = true ∧
    basicTree 4 173 base4_173 = true := by
  have h : (initialOK (boxAt 4 173) (cachedGrid 4 173) base4_173 &&
      basicTree 4 173 base4_173) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_173 : Prepared 4 173 := Or.inr ⟨base4_173,init4_173⟩
def base4_174 : Nat := baseWord 4 174
theorem init4_174 : initialOK (boxAt 4 174) (cachedGrid 4 174) base4_174 = true ∧
    basicTree 4 174 base4_174 = true := by
  have h : (initialOK (boxAt 4 174) (cachedGrid 4 174) base4_174 &&
      basicTree 4 174 base4_174) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_174 : Prepared 4 174 := Or.inr ⟨base4_174,init4_174⟩
def base4_175 : Nat := baseWord 4 175
theorem init4_175 : initialOK (boxAt 4 175) (cachedGrid 4 175) base4_175 = true ∧
    basicTree 4 175 base4_175 = true := by
  have h : (initialOK (boxAt 4 175) (cachedGrid 4 175) base4_175 &&
      basicTree 4 175 base4_175) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_175 : Prepared 4 175 := Or.inr ⟨base4_175,init4_175⟩

end Stage8Universal.D512
