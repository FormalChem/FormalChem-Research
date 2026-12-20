import Phase4APlacement

namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

def axesInRange (a : AxisTable) (start n : Nat) : List AxisLabel :=
  (List.range' start n).map a.get

theorem target_axes_append {a : AxisTable} {x y : List Target} {s m n : Nat}
    (left : x.map Target.axis = axesInRange a s m)
    (right : y.map Target.axis = axesInRange a (s+m) n) :
    (x++y).map Target.axis = axesInRange a s (m+n) := by
  rw [List.map_append,left,right]
  unfold axesInRange
  rw [← List.map_append,List.range'_append_1]

theorem target_axes_array {a : AxisTable} {xs : List Target}
    (h : xs.map Target.axis = axesInRange a 0 a.size) :
    (xs.map Target.axis).toArray = a.asArray := by
  rw [h]
  apply Array.ext
  · simp [axesInRange,AxisTable.asArray]
  · intro i hi hj
    simp [axesInRange,AxisTable.asArray]

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
