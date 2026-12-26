module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Boxes
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Candidate123

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot
namespace Pure3DLJ8.Replay
noncomputable section
set_option maxRecDepth 32768

/-- Along the path 0,1,5,9,11,19,85,103,123 every split takes the
lower child. The final cut on edge 21 implies the first one. -/
theorem candidate_exterior_123 (X : Config 8) (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ U8) (hm : HasMask X 153240326)
    (h21 : (sqDist X 3 7) ≤ ((3274632151544509/1125899906842624 : ℚ):ℝ))
    (h27 : (sqDist X 6 7) ≤ ((763364247529321/281474976710656 : ℚ):ℝ))
    (h17 : (sqDist X 2 7) ≤ ((763364247529321/281474976710656 : ℚ):ℝ))
    (h24 : (sqDist X 4 7) ≤ ((763364247529321/281474976710656 : ℚ):ℝ))
    (h25 : (sqDist X 5 6) ≤ ((5137535883495345/4503599627370496 : ℚ):ℝ))
    (h8 : (sqDist X 1 3) ≤ ((763364247529321/281474976710656 : ℚ):ℝ))
    (h2 : (sqDist X 0 3) ≤ ((763364247529321/281474976710656 : ℚ):ℝ))
    : False := by
  have c := context X hf hs he
  have r := root_box hf hs he hm
  have b0 : Range 81234169 195430578 (sqDist X 0 1) := r 0 1 (by decide)
  have b1 : Range 195430577 616379929 (sqDist X 0 2) := r 0 2 (by decide)
  have b2 : Range 195430577 271201461 (sqDist X 0 3) := narrow_hi (r 0 3 (by decide)) h2 271201461 (by decide +kernel)
  have b3 : Range 81234169 195430578 (sqDist X 0 4) := r 0 4 (by decide)
  have b4 : Range 81234169 195430578 (sqDist X 0 5) := r 0 5 (by decide)
  have b5 : Range 81234169 195430578 (sqDist X 0 6) := r 0 6 (by decide)
  have b6 : Range 81234169 195430578 (sqDist X 0 7) := r 0 7 (by decide)
  have b7 : Range 81234169 195430578 (sqDist X 1 2) := r 1 2 (by decide)
  have b8 : Range 195430577 271201461 (sqDist X 1 3) := narrow_hi (r 1 3 (by decide)) h8 271201461 (by decide +kernel)
  have b9 : Range 195430577 616379929 (sqDist X 1 4) := r 1 4 (by decide)
  have b10 : Range 81234169 195430578 (sqDist X 1 5) := r 1 5 (by decide)
  have b11 : Range 81234169 195430578 (sqDist X 1 6) := r 1 6 (by decide)
  have b12 : Range 81234169 195430578 (sqDist X 1 7) := r 1 7 (by decide)
  have b13 : Range 81234169 195430578 (sqDist X 2 3) := r 2 3 (by decide)
  have b14 : Range 195430577 616379929 (sqDist X 2 4) := r 2 4 (by decide)
  have b15 : Range 81234169 195430578 (sqDist X 2 5) := r 2 5 (by decide)
  have b16 : Range 81234169 195430578 (sqDist X 2 6) := r 2 6 (by decide)
  have b17 : Range 195430577 271201461 (sqDist X 2 7) := narrow_hi (r 2 7 (by decide)) h17 271201461 (by decide +kernel)
  have b18 : Range 81234169 195430578 (sqDist X 3 4) := r 3 4 (by decide)
  have b19 : Range 81234169 195430578 (sqDist X 3 5) := r 3 5 (by decide)
  have b20 : Range 81234169 195430578 (sqDist X 3 6) := r 3 6 (by decide)
  have b21 : Range 195430577 290845761 (sqDist X 3 7) := narrow_hi (r 3 7 (by decide)) h21 290845761 (by decide +kernel)
  have b22 : Range 81234169 195430578 (sqDist X 4 5) := r 4 5 (by decide)
  have b23 : Range 81234169 195430578 (sqDist X 4 6) := r 4 6 (by decide)
  have b24 : Range 195430577 271201461 (sqDist X 4 7) := narrow_hi (r 4 7 (by decide)) h24 271201461 (by decide +kernel)
  have b25 : Range 81234169 114076213 (sqDist X 5 6) := narrow_hi (r 5 6 (by decide)) h25 114076213 (by decide +kernel)
  have b26 : Range 81234169 195430578 (sqDist X 5 7) := r 5 7 (by decide)
  have b27 : Range 195430577 271201461 (sqDist X 6 7) := narrow_hi (r 6 7 (by decide)) h27 271201461 (by decide +kernel)
  exact leaf123 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27

end
end Pure3DLJ8.Replay
