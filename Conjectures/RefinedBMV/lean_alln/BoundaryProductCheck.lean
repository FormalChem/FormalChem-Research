import BoundaryTerms
namespace RefinedBMV.AllNCubic
open SparseTerm BoundaryTable

def rawProduct (xs ys : List SparseTerm) := xs.flatMap fun x => ys.map (combine x)

def rawSquare : List SparseTerm :=
  scaled 162 (rawProduct zSquared hCubed) ++ scaled (-1) (rawProduct pTerms pTerms)

def bucket (r : Nat) (xs : List SparseTerm) := xs.filter (fun t => t.pow.rate%16 == r)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem z_product : product zTerms zTerms = zSquared := by decide +kernel
theorem h_product : product hTerms hTerms = hSquared := by decide +kernel
theorem h_cube : product hSquared hTerms = hCubed := by decide +kernel
theorem square_bucket0 : canonical (bucket 0 rawSquare) = bucket 0 squareTerms := by decide +kernel
theorem square_bucket1 : canonical (bucket 1 rawSquare) = bucket 1 squareTerms := by decide +kernel
theorem square_bucket2 : canonical (bucket 2 rawSquare) = bucket 2 squareTerms := by decide +kernel
theorem square_bucket3 : canonical (bucket 3 rawSquare) = bucket 3 squareTerms := by decide +kernel
theorem square_bucket4 : canonical (bucket 4 rawSquare) = bucket 4 squareTerms := by decide +kernel
theorem square_bucket5 : canonical (bucket 5 rawSquare) = bucket 5 squareTerms := by decide +kernel
theorem square_bucket6 : canonical (bucket 6 rawSquare) = bucket 6 squareTerms := by decide +kernel
theorem square_bucket7 : canonical (bucket 7 rawSquare) = bucket 7 squareTerms := by decide +kernel
theorem square_bucket8 : canonical (bucket 8 rawSquare) = bucket 8 squareTerms := by decide +kernel
theorem square_bucket9 : canonical (bucket 9 rawSquare) = bucket 9 squareTerms := by decide +kernel
theorem square_bucket10 : canonical (bucket 10 rawSquare) = bucket 10 squareTerms := by decide +kernel
theorem square_bucket11 : canonical (bucket 11 rawSquare) = bucket 11 squareTerms := by decide +kernel
theorem square_bucket12 : canonical (bucket 12 rawSquare) = bucket 12 squareTerms := by decide +kernel
theorem square_bucket13 : canonical (bucket 13 rawSquare) = bucket 13 squareTerms := by decide +kernel
theorem square_bucket14 : canonical (bucket 14 rawSquare) = bucket 14 squareTerms := by decide +kernel
theorem square_bucket15 : canonical (bucket 15 rawSquare) = bucket 15 squareTerms := by decide +kernel
end RefinedBMV.AllNCubic
