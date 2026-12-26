module

public import FormalChemResearch.RefinedBMV.Stream.Source

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream

/-- Generate candidate data by balanced radix division. Only `match_sound` authenticates it. -/
def chunks (width : ℕ) (z : ℤ) (n : ℕ) :=
  let B := (2:ℤ)^width
  let half := B/2
  let rec loop (v : ℤ) : ℕ → List ℤ
    | 0 => []
    | d+1 =>
      if v == 0 then [] else
        let q := (v+half)/B
        (v-q*B) :: loop q d
  loop z n

def entries (w n : ℕ) (v : ℤ) :=
  (chunks w v n).zipIdx.filterMap fun e =>
    if e.1 == 0 then none else some (e.2,e.1)

def extract (z : ℤ) : MatrixData :=
  (entries 86400 180 z).map fun y => (y.1,
    (entries 800 108 y.2).map fun x => (x.1,chunks 80 x.2 10))

end FormalChemResearch.RefinedBMV.Stream
