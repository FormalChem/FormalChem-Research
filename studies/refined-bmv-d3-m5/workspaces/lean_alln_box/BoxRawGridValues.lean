import BoxRawGridData

namespace RefinedBMV.AllNCubic.Interior

theorem box_grid_columns_from_rows (w : ℕ) (grid : Array (Array ℤ)) (vals : Array ℤ)
    (hs : grid.size=vals.size) (h : ∀ i : Fin grid.size,
      boxShiftedColumn w (boxGridRow grid i.val)=vals[i.val]?.getD 0) :
    boxGridColumns w grid = vals := by
  apply Array.ext (by simpa [boxGridColumns] using hs)
  intro i hi hj
  have hi' : i<grid.size := by simpa [boxGridColumns] using hi
  simpa only [boxGridColumns,Array.getElem_map,boxGridRow,Array.getElem?_eq_getElem hi',
    Array.getElem?_eq_getElem hj,Option.getD_some] using h ⟨i,hi'⟩

end RefinedBMV.AllNCubic.Interior
