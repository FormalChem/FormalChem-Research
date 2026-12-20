import BoxTileEval

namespace RefinedBMV.AllNCubic.Interior

theorem box_f1_from_second_rows (m : Int) (g h p q : Array Int) (k : Nat)
    (signed : Bool) (pos neg : Int)
    (hg : boxSecondRow m g h k=pos) (hp : boxSecondRow m p q k=neg) :
    boxStageF1 m g h p q k signed = (if signed then pos-neg else pos+neg) := by
  simp only [boxStageF1,hg,hp]

end RefinedBMV.AllNCubic.Interior
