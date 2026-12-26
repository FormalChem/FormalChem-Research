module

public import FormalChemResearch.RefinedBMV.Tail.Special25.Extra1
public import FormalChemResearch.RefinedBMV.Tail.Support24

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special24
open Newton Radix Special25
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
set_option Elab.async false
variable (f : Format)

def polys (xs ys : Axis) : List Piece :=
  [⟨3,2,0,(plus (times (atom f (3:ℤ) 0 0) (W230_0 f xs ys)) (atom f 0 0 0))⟩,
   ⟨3,1,1,(plus (times (atom f (2:ℤ) 0 0) (W131_1 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W230_1 f xs ys)) (atom f 0 0 0)))⟩,
   ⟨3,0,2,(plus (times (atom f (1:ℤ) 0 0) (W032_2 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W131_2 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W230_2 f xs ys)) (atom f 0 0 0))))⟩,
   ⟨2,3,0,(plus (times (atom f (9:ℤ) 0 0) (W230_0 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W320_0 f xs ys)) (atom f 0 0 0)))⟩,
   ⟨2,2,1,(plus (times (atom f (6:ℤ) 0 0) (W131_1 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W221_1 f xs ys)) (plus (times (atom f (27:ℤ) 0 0) (W230_1 f xs ys)) (plus (times (atom f (9:ℤ) 0 0) (W320_1 f xs ys)) (atom f 0 0 0)))))⟩,
   ⟨2,1,2,(plus (times (atom f (3:ℤ) 0 0) (W032_2 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W122_2 f xs ys)) (plus (times (atom f (12:ℤ) 0 0) (W131_2 f xs ys)) (plus (times (atom f (-8:ℤ) 0 0) (W221_2 f xs ys)) (plus (times (atom f (27:ℤ) 0 0) (W230_2 f xs ys)) (plus (times (atom f (9:ℤ) 0 0) (W320_2 f xs ys)) (atom f 0 0 0)))))))⟩,
   ⟨2,0,3,(plus (times (atom f (2:ℤ) 0 0) (W023_3 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W032_3 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W122_3 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W131_3 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W221_3 f xs ys)) (plus (times (atom f (9:ℤ) 0 0) (W230_3 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W320_3 f xs ys)) (atom f 0 0 0))))))))⟩,
   ⟨1,4,0,(plus (times (atom f (9:ℤ) 0 0) (W230_0 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W320_0 f xs ys)) (atom f 0 0 0)))⟩,
   ⟨1,3,1,(plus (times (atom f (6:ℤ) 0 0) (W131_1 f xs ys)) (plus (times (atom f (-8:ℤ) 0 0) (W221_1 f xs ys)) (plus (times (atom f (36:ℤ) 0 0) (W230_1 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W311_1 f xs ys)) (plus (times (atom f (24:ℤ) 0 0) (W320_1 f xs ys)) (atom f 0 0 0))))))⟩,
   ⟨1,2,2,(plus (times (atom f (3:ℤ) 0 0) (W032_2 f xs ys)) (plus (times (atom f (-2:ℤ) 0 0) (W122_2 f xs ys)) (plus (times (atom f (18:ℤ) 0 0) (W131_2 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W212_2 f xs ys)) (plus (times (atom f (-24:ℤ) 0 0) (W221_2 f xs ys)) (plus (times (atom f (54:ℤ) 0 0) (W230_2 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W311_2 f xs ys)) (plus (times (atom f (36:ℤ) 0 0) (W320_2 f xs ys)) (atom f 0 0 0)))))))))⟩,
   ⟨1,1,3,(plus (times (atom f (4:ℤ) 0 0) (W023_3 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W032_3 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W113_3 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W122_3 f xs ys)) (plus (times (atom f (18:ℤ) 0 0) (W131_3 f xs ys)) (plus (times (atom f (-2:ℤ) 0 0) (W212_3 f xs ys)) (plus (times (atom f (-24:ℤ) 0 0) (W221_3 f xs ys)) (plus (times (atom f (36:ℤ) 0 0) (W230_3 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W311_3 f xs ys)) (plus (times (atom f (24:ℤ) 0 0) (W320_3 f xs ys)) (atom f 0 0 0)))))))))))⟩,
   ⟨1,0,4,(plus (times (atom f (3:ℤ) 0 0) (W014_4 f xs ys)) (plus (times (atom f (4:ℤ) 0 0) (W023_4 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W032_4 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W113_4 f xs ys)) (plus (times (atom f (-2:ℤ) 0 0) (W122_4 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W131_4 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W212_4 f xs ys)) (plus (times (atom f (-8:ℤ) 0 0) (W221_4 f xs ys)) (plus (times (atom f (9:ℤ) 0 0) (W230_4 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W311_4 f xs ys)) (plus (times (atom f (6:ℤ) 0 0) (W320_4 f xs ys)) (atom f 0 0 0))))))))))))⟩,
   ⟨0,5,0,(plus (times (atom f (3:ℤ) 0 0) (W230_0 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W320_0 f xs ys)) (atom f 0 0 0)))⟩,
   ⟨0,4,1,(plus (times (atom f (2:ℤ) 0 0) (W131_1 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W221_1 f xs ys)) (plus (times (atom f (15:ℤ) 0 0) (W230_1 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W311_1 f xs ys)) (plus (times (atom f (15:ℤ) 0 0) (W320_1 f xs ys)) (atom f 0 0 0))))))⟩,
   ⟨0,3,2,(plus (times (atom f (1:ℤ) 0 0) (W032_2 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W122_2 f xs ys)) (plus (times (atom f (8:ℤ) 0 0) (W131_2 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W212_2 f xs ys)) (plus (times (atom f (-16:ℤ) 0 0) (W221_2 f xs ys)) (plus (times (atom f (30:ℤ) 0 0) (W230_2 f xs ys)) (plus (times (atom f (1:ℤ) 0 0) (W302_2 f xs ys)) (plus (times (atom f (8:ℤ) 0 0) (W311_2 f xs ys)) (plus (times (atom f (30:ℤ) 0 0) (W320_2 f xs ys)) (atom f 0 0 0))))))))))⟩,
   ⟨0,2,3,(plus (times (atom f (2:ℤ) 0 0) (W023_3 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W032_3 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W113_3 f xs ys)) (plus (times (atom f (-3:ℤ) 0 0) (W122_3 f xs ys)) (plus (times (atom f (12:ℤ) 0 0) (W131_3 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W203_3 f xs ys)) (plus (times (atom f (-3:ℤ) 0 0) (W212_3 f xs ys)) (plus (times (atom f (-24:ℤ) 0 0) (W221_3 f xs ys)) (plus (times (atom f (30:ℤ) 0 0) (W230_3 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W302_3 f xs ys)) (plus (times (atom f (12:ℤ) 0 0) (W311_3 f xs ys)) (plus (times (atom f (30:ℤ) 0 0) (W320_3 f xs ys)) (atom f 0 0 0)))))))))))))⟩,
   ⟨0,1,4,(plus (times (atom f (3:ℤ) 0 0) (W014_4 f xs ys)) (plus (times (atom f (4:ℤ) 0 0) (W023_4 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W032_4 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W104_4 f xs ys)) (plus (times (atom f (-8:ℤ) 0 0) (W113_4 f xs ys)) (plus (times (atom f (-3:ℤ) 0 0) (W122_4 f xs ys)) (plus (times (atom f (8:ℤ) 0 0) (W131_4 f xs ys)) (plus (times (atom f (4:ℤ) 0 0) (W203_4 f xs ys)) (plus (times (atom f (-3:ℤ) 0 0) (W212_4 f xs ys)) (plus (times (atom f (-16:ℤ) 0 0) (W221_4 f xs ys)) (plus (times (atom f (15:ℤ) 0 0) (W230_4 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W302_4 f xs ys)) (plus (times (atom f (8:ℤ) 0 0) (W311_4 f xs ys)) (plus (times (atom f (15:ℤ) 0 0) (W320_4 f xs ys)) (atom f 0 0 0)))))))))))))))⟩,
   ⟨0,0,5,(plus (times (atom f (3:ℤ) 0 0) (W014_5 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W023_5 f xs ys)) (plus (times (atom f (1:ℤ) 0 0) (W032_5 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W104_5 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W113_5 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W122_5 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W131_5 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W203_5 f xs ys)) (plus (times (atom f (-1:ℤ) 0 0) (W212_5 f xs ys)) (plus (times (atom f (-4:ℤ) 0 0) (W221_5 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W230_5 f xs ys)) (plus (times (atom f (1:ℤ) 0 0) (W302_5 f xs ys)) (plus (times (atom f (2:ℤ) 0 0) (W311_5 f xs ys)) (plus (times (atom f (3:ℤ) 0 0) (W320_5 f xs ys)) (atom f 0 0 0)))))))))))))))⟩]

theorem same (xs ys : Axis) : polys f xs ys = sparse f xs ys panel24 := by rfl

end FormalChemResearch.RefinedBMV.Sweep.Special24
