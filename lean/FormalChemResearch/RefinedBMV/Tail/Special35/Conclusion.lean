module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect13_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect13_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect13_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect13_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect13_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect17_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect17_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect17_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect17_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect17_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect23_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect23_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect23_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect23_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect23_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect28_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect28_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect28_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect28_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect28_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect33_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect33_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect33_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect33_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect33_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect38_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect38_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect38_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect38_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect38_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect43_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect43_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect43_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect43_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect43_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect48_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect48_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect48_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect48_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect48_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect4_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect4_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect4_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect4_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect4_56
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect50_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect50_6
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect50_7
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect51_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect9_12
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect9_28
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect9_4
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect9_42
public import FormalChemResearch.RefinedBMV.Tail.Special35.Rect9_56

public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Clearing

theorem verified : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 4 4 53 71 :=
  (((((((rect4_4.horizontal rect4_12).horizontal (rect4_28.horizontal rect4_42)).horizontal rect4_56).vertical (((rect9_4.horizontal rect9_12).horizontal (rect9_28.horizontal rect9_42)).horizontal rect9_56)).vertical ((((rect13_4.horizontal rect13_12).horizontal (rect13_28.horizontal rect13_42)).horizontal rect13_56).vertical (((rect17_4.horizontal rect17_12).horizontal (rect17_28.horizontal rect17_42)).horizontal rect17_56))).vertical (((((rect23_4.horizontal rect23_12).horizontal (rect23_28.horizontal rect23_42)).horizontal rect23_56).vertical (((rect28_4.horizontal rect28_12).horizontal (rect28_28.horizontal rect28_42)).horizontal rect28_56)).vertical ((((rect33_4.horizontal rect33_12).horizontal (rect33_28.horizontal rect33_42)).horizontal rect33_56).vertical (((rect38_4.horizontal rect38_12).horizontal (rect38_28.horizontal rect38_42)).horizontal rect38_56)))).vertical ((((rect43_4.horizontal rect43_12).horizontal (rect43_28.horizontal rect43_42)).horizontal rect43_56).vertical (((((rect48_4.vertical ((rect50_4.horizontal rect50_6).horizontal rect50_7)).vertical rect51_4).horizontal rect48_12).horizontal (rect48_28.horizontal rect48_42)).horizontal rect48_56)))

theorem closed {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 5 := by
  apply panel35_sound _ hn
  apply with_boundary panel35_matches panel35_covered
  exact fun i hi li j hj lj => verified i li hi j lj hj

end FormalChemResearch.RefinedBMV.Sweep.Special35
