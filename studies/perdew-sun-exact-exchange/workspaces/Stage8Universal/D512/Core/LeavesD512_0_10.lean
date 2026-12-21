import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_160 : Nat := baseWord 0 160
theorem init0_160 : initialOK (boxAt 0 160) (cachedGrid 0 160) base0_160 = true ∧
    basicTree 0 160 base0_160 = true := by
  have h : (initialOK (boxAt 0 160) (cachedGrid 0 160) base0_160 &&
      basicTree 0 160 base0_160) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 160 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_160 : Prepared 0 160 := Or.inr ⟨base0_160,init0_160⟩
def base0_161 : Nat := baseWord 0 161
theorem init0_161 : initialOK (boxAt 0 161) (cachedGrid 0 161) base0_161 = true ∧
    basicTree 0 161 base0_161 = true := by
  have h : (initialOK (boxAt 0 161) (cachedGrid 0 161) base0_161 &&
      basicTree 0 161 base0_161) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_161 : Prepared 0 161 := Or.inr ⟨base0_161,init0_161⟩
def base0_162 : Nat := baseWord 0 162
theorem init0_162 : initialOK (boxAt 0 162) (cachedGrid 0 162) base0_162 = true ∧
    basicTree 0 162 base0_162 = true := by
  have h : (initialOK (boxAt 0 162) (cachedGrid 0 162) base0_162 &&
      basicTree 0 162 base0_162) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_162 : Prepared 0 162 := Or.inr ⟨base0_162,init0_162⟩
def base0_163 : Nat := baseWord 0 163
theorem init0_163 : initialOK (boxAt 0 163) (cachedGrid 0 163) base0_163 = true ∧
    basicTree 0 163 base0_163 = true := by
  have h : (initialOK (boxAt 0 163) (cachedGrid 0 163) base0_163 &&
      basicTree 0 163 base0_163) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_163 : Prepared 0 163 := Or.inr ⟨base0_163,init0_163⟩
def base0_164 : Nat := baseWord 0 164
theorem init0_164 : initialOK (boxAt 0 164) (cachedGrid 0 164) base0_164 = true ∧
    basicTree 0 164 base0_164 = true := by
  have h : (initialOK (boxAt 0 164) (cachedGrid 0 164) base0_164 &&
      basicTree 0 164 base0_164) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_164 : Prepared 0 164 := Or.inr ⟨base0_164,init0_164⟩
def base0_165 : Nat := baseWord 0 165
theorem init0_165 : initialOK (boxAt 0 165) (cachedGrid 0 165) base0_165 = true ∧
    basicTree 0 165 base0_165 = true := by
  have h : (initialOK (boxAt 0 165) (cachedGrid 0 165) base0_165 &&
      basicTree 0 165 base0_165) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_165 : Prepared 0 165 := Or.inr ⟨base0_165,init0_165⟩
def base0_166 : Nat := baseWord 0 166
theorem init0_166 : initialOK (boxAt 0 166) (cachedGrid 0 166) base0_166 = true ∧
    basicTree 0 166 base0_166 = true := by
  have h : (initialOK (boxAt 0 166) (cachedGrid 0 166) base0_166 &&
      basicTree 0 166 base0_166) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_166 : Prepared 0 166 := Or.inr ⟨base0_166,init0_166⟩
def base0_167 : Nat := baseWord 0 167
theorem init0_167 : initialOK (boxAt 0 167) (cachedGrid 0 167) base0_167 = true ∧
    basicTree 0 167 base0_167 = true := by
  have h : (initialOK (boxAt 0 167) (cachedGrid 0 167) base0_167 &&
      basicTree 0 167 base0_167) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_167 : Prepared 0 167 := Or.inr ⟨base0_167,init0_167⟩
def base0_168 : Nat := baseWord 0 168
theorem init0_168 : initialOK (boxAt 0 168) (cachedGrid 0 168) base0_168 = true ∧
    basicTree 0 168 base0_168 = true := by
  have h : (initialOK (boxAt 0 168) (cachedGrid 0 168) base0_168 &&
      basicTree 0 168 base0_168) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_168 : Prepared 0 168 := Or.inr ⟨base0_168,init0_168⟩
def base0_169 : Nat := baseWord 0 169
theorem init0_169 : initialOK (boxAt 0 169) (cachedGrid 0 169) base0_169 = true ∧
    basicTree 0 169 base0_169 = true := by
  have h : (initialOK (boxAt 0 169) (cachedGrid 0 169) base0_169 &&
      basicTree 0 169 base0_169) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_169 : Prepared 0 169 := Or.inr ⟨base0_169,init0_169⟩
def base0_170 : Nat := baseWord 0 170
theorem init0_170 : initialOK (boxAt 0 170) (cachedGrid 0 170) base0_170 = true ∧
    basicTree 0 170 base0_170 = true := by
  have h : (initialOK (boxAt 0 170) (cachedGrid 0 170) base0_170 &&
      basicTree 0 170 base0_170) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_170 : Prepared 0 170 := Or.inr ⟨base0_170,init0_170⟩
def base0_171 : Nat := baseWord 0 171
theorem init0_171 : initialOK (boxAt 0 171) (cachedGrid 0 171) base0_171 = true ∧
    basicTree 0 171 base0_171 = true := by
  have h : (initialOK (boxAt 0 171) (cachedGrid 0 171) base0_171 &&
      basicTree 0 171 base0_171) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_171 : Prepared 0 171 := Or.inr ⟨base0_171,init0_171⟩
def base0_172 : Nat := baseWord 0 172
theorem init0_172 : initialOK (boxAt 0 172) (cachedGrid 0 172) base0_172 = true ∧
    basicTree 0 172 base0_172 = true := by
  have h : (initialOK (boxAt 0 172) (cachedGrid 0 172) base0_172 &&
      basicTree 0 172 base0_172) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_172 : Prepared 0 172 := Or.inr ⟨base0_172,init0_172⟩
def base0_173 : Nat := baseWord 0 173
theorem init0_173 : initialOK (boxAt 0 173) (cachedGrid 0 173) base0_173 = true ∧
    basicTree 0 173 base0_173 = true := by
  have h : (initialOK (boxAt 0 173) (cachedGrid 0 173) base0_173 &&
      basicTree 0 173 base0_173) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_173 : Prepared 0 173 := Or.inr ⟨base0_173,init0_173⟩
def base0_174 : Nat := baseWord 0 174
theorem init0_174 : initialOK (boxAt 0 174) (cachedGrid 0 174) base0_174 = true ∧
    basicTree 0 174 base0_174 = true := by
  have h : (initialOK (boxAt 0 174) (cachedGrid 0 174) base0_174 &&
      basicTree 0 174 base0_174) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_174 : Prepared 0 174 := Or.inr ⟨base0_174,init0_174⟩
def base0_175 : Nat := baseWord 0 175
theorem init0_175 : initialOK (boxAt 0 175) (cachedGrid 0 175) base0_175 = true ∧
    basicTree 0 175 base0_175 = true := by
  have h : (initialOK (boxAt 0 175) (cachedGrid 0 175) base0_175 &&
      basicTree 0 175 base0_175) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_175 : Prepared 0 175 := Or.inr ⟨base0_175,init0_175⟩

end Stage8Universal.D512
