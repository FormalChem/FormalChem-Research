import Std

namespace RefinedBMV.AllNCubic

structure Powers where
  rate : Nat
  step : Nat
  gap : Nat
  eps : Nat
  deriving DecidableEq

structure SparseTerm where
  pow : Powers
  coeff : Int
  deriving DecidableEq

namespace SparseTerm

def combine (a b : SparseTerm) : SparseTerm :=
  ⟨⟨a.pow.rate+b.pow.rate, a.pow.step+b.pow.step, a.pow.gap+b.pow.gap, a.pow.eps+b.pow.eps⟩,
    a.coeff*b.coeff⟩

def mergeHead (t : SparseTerm) : List SparseTerm → List SparseTerm
  | [] => if t.coeff = 0 then [] else [t]
  | h::rest => if t.pow = h.pow then
      if t.coeff+h.coeff = 0 then rest else ⟨t.pow,t.coeff+h.coeff⟩::rest
    else if t.coeff = 0 then h::rest else t::h::rest

def key (t : SparseTerm) :=
  ((t.pow.rate*32+t.pow.step)*32+t.pow.gap)*32+t.pow.eps

def merge : Nat → List SparseTerm → List SparseTerm → List SparseTerm
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if key x ≤ key y then x :: merge k xs (y::ys) else y :: merge k (x::xs) ys

def sort : Nat → List SparseTerm → List SparseTerm
  | 0, xs => xs
  | k+1, xs =>
    let n := xs.length
    if n ≤ 1 then xs else merge n (sort k (xs.take (n/2))) (sort k (xs.drop (n/2)))

def canonical (xs : List SparseTerm) :=
  (sort (xs.length.log2+1) xs).foldr mergeHead []

def product (xs ys : List SparseTerm) := canonical (xs.flatMap fun x => ys.map (combine x))

def scaled (c : Int) (xs : List SparseTerm) := xs.map fun t => {t with coeff := c*t.coeff}

theorem combine_coeff (p q : SparseTerm) : (combine p q).coeff = p.coeff*q.coeff := rfl

end SparseTerm
end RefinedBMV.AllNCubic
