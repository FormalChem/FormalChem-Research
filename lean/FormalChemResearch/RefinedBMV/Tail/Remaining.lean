module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special32.Conclusion
public import FormalChemResearch.RefinedBMV.Tail.Special35.Conclusion

public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton

structure Remaining : Prop where
  bound00 : Inside rates0 panel00Y panel00 (tailMoves (moves 0 0))
  bound01 : Inside rates0 panel01Y panel01 (tailMoves (moves 0 1))
  bound02 : Inside rates0 panel02Y panel02 (tailMoves (moves 0 2))
  bound03 : Inside rates4 panel03Y panel03 (tailMoves (moves 0 3))
  bound04 : Inside rates4 panel04Y panel04 (tailMoves (moves 0 4))
  bound05 : Inside rates5 panel05Y panel05 (tailMoves (moves 0 5))
  bound10 : Inside rates0 panel10Y panel10 (tailMoves (moves 1 0))
  bound11 : Inside rates0 panel11Y panel11 (tailMoves (moves 1 1))
  bound12 : Inside rates0 panel12Y panel12 (tailMoves (moves 1 2))
  bound13 : Inside rates4 panel13Y panel13 (tailMoves (moves 1 3))
  bound14 : Inside rates4 panel14Y panel14 (tailMoves (moves 1 4))
  bound15 : Inside rates5 panel15Y panel15 (tailMoves (moves 1 5))
  bound20 : Inside rates6 panel20Y panel20 (tailMoves (moves 2 0))
  bound21 : Inside rates6 panel21Y panel21 (tailMoves (moves 2 1))
  bound22 : Inside rates6 panel22Y panel22 (tailMoves (moves 2 2))
  bound23 : Inside rates10 panel23Y panel23 (tailMoves (moves 2 3))
  bound24 : Inside rates10 panel24Y panel24 (tailMoves (moves 2 4))
  bound25 : Inside rates11 panel25Y panel25 (tailMoves (moves 2 5))
  bound31 : Inside rates6 panel31Y panel31 (tailMoves (moves 3 1))
  bound33 : Inside rates10 panel33Y panel33 (tailMoves (moves 3 3))
  bound34 : Inside rates10 panel34Y panel34 (tailMoves (moves 3 4))

theorem Remaining.assemble (h : Remaining) : InnerBounds where
  bound00 := h.bound00
  bound01 := h.bound01
  bound02 := h.bound02
  bound03 := h.bound03
  bound04 := h.bound04
  bound05 := h.bound05
  bound10 := h.bound10
  bound11 := h.bound11
  bound12 := h.bound12
  bound13 := h.bound13
  bound14 := h.bound14
  bound15 := h.bound15
  bound20 := h.bound20
  bound21 := h.bound21
  bound22 := h.bound22
  bound23 := h.bound23
  bound24 := h.bound24
  bound25 := h.bound25
  bound30 := fun i hi li j hj lj => Special30.verified i li hi j lj hj
  bound31 := h.bound31
  bound32 := fun i hi li j hj lj => Special32.verified i li hi j lj hj
  bound33 := h.bound33
  bound34 := h.bound34
  bound35 := fun i hi li j hj lj => Special35.verified i li hi j lj hj

end FormalChemResearch.RefinedBMV.Sweep
