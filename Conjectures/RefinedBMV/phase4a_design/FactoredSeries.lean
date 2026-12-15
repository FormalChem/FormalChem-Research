import PackedIdentity

namespace Phase4A

structure Layout where
  bits : Nat
  jet : Nat
  orders : Nat
  cols : Nat
  deriving Inhabited

def ones (base n : Nat) : Nat := (base^n-1)/(base-1)

def onesPow2 (stride n : Nat) : Nat :=
  ((1 <<< (stride*n))-1)/((1 <<< stride)-1)

def signedMask (x : Int) (mask : Nat) : Nat :=
  if x < 0 then mask ^^^ ((x.natAbs-1) &&& mask)
  else x.toNat &&& mask

def keep (x : Int) (bits block rows cols inner : Nat) : Int :=
  let jetWord := (1 <<< (bits*inner) : Nat)-1
  let stride := bits*block
  let mask := jetWord * onesPow2 stride cols * onesPow2 (stride*(2*cols-1)) rows
  let slots := block*((rows-1)*(2*cols-1)+cols)
  let half : Nat := 1 <<< (bits-1)
  let bias := half*onesPow2 bits slots
  ((signedMask (x + (bias : Int)) mask) : Int) - ((bias &&& mask) : Int)

def symClip (l : Layout) (x : Int) : Int :=
  keep x (l.bits) (2*l.jet+1) l.orders 1 (l.jet+1)

def boxClip (l : Layout) (x : Int) : Int :=
  keep x (l.bits) (2*l.jet+1) l.orders l.cols (l.jet+1)

def boxProduct (l : Layout) (z a b p q4 : Int) (balance : Nat) : Int :=
  let zz := boxClip l (z*z)
  let bb := boxClip l (b*b)
  let bbb := boxClip l (bb*b)
  let pos := boxClip l ((boxClip l (zz*a))*bbb)
  let neg := boxClip l ((boxClip l (p*p))*q4)
  pos - neg*(balance : Int)

abbrev Symbolic := List (Nat × Int)

-- Each output label has an explicit list of (left,right) pairs. The list is
-- checked separately against componentwise addition of the three exponents.
def scheduled (l : Layout) (xs ys : Array Int)
    (plan : Array (List (Nat × Nat))) : Array Int :=
  plan.map fun pairs =>
    symClip l (pairs.foldl (fun acc (i,j) => acc + get xs i * get ys j) 0)

def boxRowsClip (l : Layout) (x : Int) : Int :=
  keep x l.bits (2*l.jet+1) 1 l.cols (l.jet+1)

def boxRowMul (l : Layout) (xs ys : Array Int) : Array Int :=
  (List.range l.orders).toArray.map fun k => boxRowsClip l (convolution k xs ys)

def boxRowProduct (l : Layout) (z a b p q4 : Array Int) (balance : Nat) : Array Int :=
  let zz := boxRowMul l z z
  let bb := boxRowMul l b b
  let bbb := boxRowMul l bb b
  let pos := boxRowMul l (boxRowMul l zz a) bbb
  let neg := boxRowMul l (boxRowMul l p p) q4
  (List.range l.orders).toArray.map fun k => get pos k - get neg k * (balance : Int)

def signedChunk (x : Int) (offset width : Nat) : Int :=
  let round := if offset == 0 then 0 else (1 <<< (offset-1) : Nat)
  let rounded := x + (round : Int)
  let div : Int := if rounded < 0 then -((((rounded.natAbs-1) >>> offset)+1 : Nat) : Int)
    else ((rounded.natAbs >>> offset : Nat) : Int)
  let half := (1 <<< (width-1) : Nat)
  (signedMask (div + (half : Int)) ((1 <<< width)-1) : Int) - (half : Int)

def boxProduct3 (l : Layout) (g h p q4 : Int) : Int :=
  boxClip l (boxClip l (g*g) * h) - boxClip l (boxClip l (p*p) * q4)

def boxRowsProduct3 (l : Layout) (g h p q4 : Array Int) : Array Int :=
  let pos := boxRowMul l (boxRowMul l g g) h
  let neg := boxRowMul l (boxRowMul l p p) q4
  (List.range l.orders).toArray.map fun k => get pos k - get neg k

end Phase4A
