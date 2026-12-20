import Lean

namespace Phase4A

def shift (x : Int) (s : Nat) : Int :=
  let magnitude := (x.natAbs <<< s : Nat)
  if x < 0 then -(magnitude : Int) else magnitude

def digits (xs : List (Nat × Int)) : Int :=
  xs.foldr (fun (offset, value) rest => value + shift rest offset) 0

-- r is the outer convolution index, absent from every packed integer.
def get (xs : Array Int) (i : Nat) : Int :=
  xs[i]?.getD 0

def convolution (r : Nat) (xs ys : Array Int) : Int :=
  (List.range (r+1)).foldl (fun acc i => acc + get xs i * get ys (r-i)) 0

def seriesMul (limit : Nat) (xs ys : Array Int) : Array Int :=
  (List.range (min limit (xs.size + ys.size - 1))).toArray.map
    (fun r => convolution r xs ys)

def source (r : Nat) (z a b p : Array Int) (q4 : Int) : Int :=
  let zz := seriesMul (r+1) z z
  let pos := convolution r zz a * get b 0 ^ (3:Nat)
  let neg := convolution r p p * q4
  pos - neg

def insertGroups (xs ys : List (Nat × Nat × Int)) (m r : Nat) : Int :=
  xs.foldl (fun sum (i,j,v) => sum + ys.foldl (fun acc (k,l,w) =>
    if i+k == m && j+l == r then acc+v*w else acc) 0) 0

def sourceSlice (z2a b3 p : List (Nat × Nat × Int)) (q4 : Int) (m r : Nat) : Int :=
  insertGroups z2a b3 m r - insertGroups p p m r * q4

end Phase4A
