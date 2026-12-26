module

public import FormalChemResearch.RefinedBMV.Tail.Special20.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special21.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special22.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special23.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special24.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special25.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special30.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special31.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special32.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special33.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special34.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special35.Conclusion

public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton

structure Remaining : Prop where
  bound00 : Outside rates0 panel00Y panel00 (fun _ _ => false)
  bound01 : Outside rates0 panel01Y panel01 (fun _ _ => false)
  bound02 : Outside rates0 panel02Y panel02 (fun _ _ => false)
  bound03 : Outside rates4 panel03Y panel03 (fun _ _ => false)
  bound04 : Outside rates4 panel04Y panel04 (fun _ _ => false)
  bound05 : Outside rates5 panel05Y panel05 (fun _ _ => false)
  bound10 : Outside rates0 panel10Y panel10 (fun _ _ => false)
  bound11 : Outside rates0 panel11Y panel11 (fun _ _ => false)
  bound12 : Outside rates0 panel12Y panel12 (fun _ _ => false)
  bound13 : Outside rates4 panel13Y panel13 (fun _ _ => false)
  bound14 : Outside rates4 panel14Y panel14 (fun _ _ => false)
  bound15 : Outside rates5 panel15Y panel15 (fun _ _ => false)
  bound20 : Outside rates6 panel20Y panel20 Special20.touched
  bound21 : Outside rates6 panel21Y panel21 Special21.touched
  bound22 : Outside rates6 panel22Y panel22 Special22.touched
  bound23 : Outside rates10 panel23Y panel23 Special23.touched
  bound24 : Outside rates10 panel24Y panel24 Special24.touched
  bound25 : Outside rates11 panel25Y panel25 Special25.touched

theorem Remaining.assemble (h : Remaining) : InnerBounds where
  bound00 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound00
  bound01 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound01
  bound02 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound02
  bound03 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound03
  bound04 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound04
  bound05 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound05
  bound10 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound10
  bound11 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound11
  bound12 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound12
  bound13 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound13
  bound14 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound14
  bound15 := remove_funded (g := fun _ _ => false) (by simp [funded,moves,tailMoves]) (by simp) h.bound15
  bound20 := Special20.inside h.bound20
  bound21 := Special21.inside h.bound21
  bound22 := Special22.inside h.bound22
  bound23 := Special23.inside h.bound23
  bound24 := Special24.inside h.bound24
  bound25 := Special25.inside h.bound25
  bound30 := fun i hi li j hj lj => Special30.verified i li hi j lj hj
  bound31 := fun i hi li j hj lj => Special31.verified i li hi j lj hj
  bound32 := fun i hi li j hj lj => Special32.verified i li hi j lj hj
  bound33 := fun i hi li j hj lj => Special33.verified i li hi j lj hj
  bound34 := fun i hi li j hj lj => Special34.verified i li hi j lj hj
  bound35 := fun i hi li j hj lj => Special35.verified i li hi j lj hj

theorem tail_cones {n : ℕ} (hn : 51 ≤ n) {q : Fin 7} (hq : 3 ≤ q) (i : Fin 6) :
    Clearing.ClearedBound n q i := by
  rcases eq_or_lt_of_le hq with h|h
  · subst q
    fin_cases i
    · exact Special30.closed hn
    · exact Special31.closed hn
    · exact Special32.closed hn
    · exact Special33.closed hn
    · exact Special34.closed hn
    · exact Special35.closed hn
  · exact units hn (by omega) i

end FormalChemResearch.RefinedBMV.Sweep
