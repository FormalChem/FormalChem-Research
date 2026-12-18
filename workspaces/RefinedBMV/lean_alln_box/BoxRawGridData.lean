import BoxKernelData

namespace RefinedBMV.AllNCubic.Interior

def boxGridRow (grid : Array (Array ℤ)) (l : ℕ) := grid[l]?.getD #[]

def boxShiftedColumn (w : ℕ) (row : Array ℤ) : ℤ :=
  row.foldr (fun z a => z+((1 <<< w:ℕ):ℤ)/2+(a <<< w)) 0

def boxGridColumns (w : ℕ) (grid : Array (Array ℤ)) := grid.map (boxShiftedColumn w)

def boxShiftedColumns (w : ℕ) (xs : Array ℤ) : ℤ := xs.foldr (fun z a => z+(a <<< w)) 0

structure BoxRawGrid (w stride d L : ℕ) (raw : ℤ) (grid : Array (Array ℤ)) : Prop where
  stride_ok : d+1≤stride
  size_ok : L+1≤grid.size
  bounds : ∀ z ∈ (boxGridColumns w grid).toList, 0≤z ∧ z<(2:ℤ)^(w*stride)
  packed : raw+boxLaneBias w (stride*(L+1)) = boxShiftedColumns (w*stride) (boxGridColumns w grid)
  digits : ∀ l, l<L+1 → d<(boxGridRow grid l).size ∧ ∀ z ∈ (boxGridRow grid l).toList,
    0≤z+((1 <<< w:ℕ):ℤ)/2 ∧ z+((1 <<< w:ℕ):ℤ)/2<((1 <<< w:ℕ):ℤ)

end RefinedBMV.AllNCubic.Interior
