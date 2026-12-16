import Stage7CClosure.Sign80Arithmetic

namespace Stage7C.Sign80
open Phase
set_option exponentiation.threshold 1024

def roundedG (g : Gaussian) : Gaussian :=
  ⟨narrow g.rate, g.degree, tab g.degree fun k => narrow (g.coeff k)⟩

/-- Retain the exact phase interval for detecting confluent rates. All
radial coefficients, including the exceptional ones, are rounded out. -/
structure Frame80 where
  t : Box
  left : Table Gaussian
  right : Table Gaussian
  both : Table (Table Gaussian)
  yl : Table Box
  yr : Table Box
  exceptional : Table (Table Box)

def rounded (f : Frame) : Frame80 :=
  ⟨f.t, tab 8 (fun i => roundedG (f.left i)), tab 8 (fun i => roundedG (f.right i)),
   tab 8 (fun i => tab 8 fun j => roundedG (f.both i j)),
   tab 14 (fun i => narrow (f.yl i)), tab 14 (fun i => narrow (f.yr i)),
   tab 14 (fun i => tab 14 fun j => narrow (f.exceptional i j))⟩

def tailWeight80 (g : Gaussian) :=
  total (fun k => (g.coeff k).radius * 64^k) g.degree * tail64 / unit + 1

def evaluateG80 (g : Gaussian) (uu : Box) :=
  let x := mul80 g.rate uu
  if x.lo ≥ 64*(unit80:Int) then (point 0).inflate (tailWeight80 g)
  else mul80 (Horner80.eval x g.coeff g.degree) (exp80 x)

def gauss80 (r : Frame80) (u : Box) :=
  let f := fun g => evaluateG80 g (mul80 u u)
  let row := fun i => ((f (r.left i)).add (f (r.right i))).add (Signed.sum (fun j => f (r.both i j)) 8)
  mul80 (Signed.sum row 8) u

def screened80 (r : Frame80) (u : Box) :=
  let p := tab 14 fun i => exp80 (mul80 (narrow (screenRate i)) u)
  let q := tab 14 fun j => exp80 (mul80 (narrow (mul (screenRate j) r.t)) u)
  let v := (Signed.sum (fun i => mul80 (r.yl i) (p i)) 14).add
    (Signed.sum (fun j => mul80 (r.yr j) (q j)) 14)
  v.add (Signed.sum (fun i => Signed.sum (fun j =>
    if confluent (ySep r.t i j) then mul80 (mul80 (r.exceptional i j) u) (hull (p i) (q j))
    else point 0) 14) 14)

def value80 (r : Frame80) (u : Box) :=
  let t := narrow r.t
  let a := narrow (point (51222766366769*2^210))
  let g := (gauss80 r u).add (screened80 r u)
  let one := point unit80
  mul80 (narrow (mul r.t r.t)) ((mul80 t (one.sub (mul80 (mul80 a (one.add t)) u))).add (g.scale 2))

end Stage7C.Sign80
