import BoxMaterialColumns

namespace RefinedBMV.AllNCubic.Interior

def BoxSeedLayout.listRound (c : BoxSeedLayout) (k : ℕ) (major : Bool) (xs : List ℤ) : ℤ :=
  xs.zipIdx.foldr (fun p acc =>
    c.materialRound (p.1 % ((2:ℤ)^(c.sourceWidth*(c.degree+1)))) k major p.2 +
      (((1 <<< c.jetWidth:ℕ):ℤ)^c.jetStride)*acc) 0

private theorem indexed (xs : List ℤ) :
    xs.zipIdx=(List.range xs.length).map (fun i => (xs[i]?.getD 0,i)) := by
  apply List.ext_getElem
  · simp
  · intro i ha hb
    have h : i<xs.length := by simpa using ha
    simp [List.getElem_zipIdx,h]

theorem box_list_round (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (major : Bool) (xs : List ℤ)
    (n : xs.length=c.qCap+1)
    (h : ∀ l, l<c.qCap+1 → c.sourceColumn raw l=xs[l]?.getD 0 % ((2:ℤ)^(c.sourceWidth*(c.degree+1)))) :
    c.roundedWord raw k major=c.listRound k major xs := by
  rw [box_material_round c raw k major _ h,BoxSeedLayout.listRound,indexed,List.foldr_map,←n] <;> rfl

theorem box_array_round_linear (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (major : Bool) (xs : Array ℤ)
    (n : xs.size=c.qCap+1)
    (h : ∀ l, l<c.qCap+1 → c.sourceColumn raw l=xs[l]?.getD 0 % ((2:ℤ)^(c.sourceWidth*(c.degree+1)))) :
    c.roundedWord raw k major=c.listRound k major xs.toList := by
  apply box_list_round c raw k major xs.toList (by simpa using n)
  intro l hl
  simpa only [Array.getElem?_toList] using h l hl

end RefinedBMV.AllNCubic.Interior
