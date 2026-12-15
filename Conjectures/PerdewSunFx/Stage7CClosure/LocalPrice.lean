import Stage7CClosure.InteriorGrid

namespace Stage7C.Dyad

def atRadius (u : Nat) := u * (2^18 * radix)

/-- Check just the intersected price segments. This also covers
subintervals beyond the last precomputed floor at radius 768. -/
def localFloor (w : Window) (lo : Nat) : List Segment → Bool
  | [] => false
  | s :: ss =>
    let hi := min s.stop w.hi
    decide (s.start ≤ lo) && decide (lo < hi) &&
      endpoint s w lo && endpoint s w hi &&
      (decide (w.hi ≤ s.stop) || localFloor w hi ss)

def localPrice (lo hi word : Nat) :=
  if word < 2^142 then priceOK lo hi word
  else localFloor ⟨atRadius hi,limb word 120 0,2^120⟩ (atRadius lo)
    (segments.drop (limb (word >>> 120) 11 0))

end Stage7C.Dyad
