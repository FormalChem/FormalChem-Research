import BoxTileEval

namespace RefinedBMV.AllNCubic.Interior

def boxPrefixProduct (m a b : ℤ) : ℤ :=
  let v := b%m
  if v=0 then 0 else (a%m)*v

def boxPrefixSecond (m : ℤ) (sq other : Array ℤ) (k : ℕ) : ℤ :=
  boxModSum m (k+1) fun i => boxPrefixProduct m (sq[i]?.getD 0) (other[k-i]?.getD 0)

def boxPrefixF1 (m : ℤ) (g h p q : Array ℤ) (k : ℕ) (signed : Bool) : ℤ :=
  let a := boxPrefixSecond m g h k
  let b := boxPrefixSecond m p q k
  if signed then a-b else a+b

end RefinedBMV.AllNCubic.Interior
