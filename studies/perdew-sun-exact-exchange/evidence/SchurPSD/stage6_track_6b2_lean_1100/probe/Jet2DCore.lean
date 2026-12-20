import PerdewSunSchurPSD6Cert.AnchorCore
set_option autoImplicit false
namespace PerdewSunSchurPSD6Cert.Gate
open M1IntExp

structure Box where
  a : Nat
  b : Nat
  c : Nat
  h : Nat

structure Group where
  a : Nat
  b : Nat
  c : Nat

structure Hints where
  low : Nat
  midLo : Nat
  midHi : Nat
  high : Nat

structure Interval where
  l : Int
  h : Int

def plus (x y : Interval) : Interval := ⟨x.l + y.l, x.h + y.h⟩
def mag (x : Interval) := max x.l.natAbs x.h.natAbs

def times (x : Interval) (l h : Nat) : Interval :=
  ⟨x.l * Int.ofNat (if x.l < 0 then h else l),
   x.h * Int.ofNat (if x.h < 0 then l else h)⟩

def roundOut (x : Interval) (d : Nat) : Interval :=
  ⟨x.l.ediv (Int.ofNat d), -((-x.h).ediv (Int.ofNat d))⟩

def Group.denom (g : Group) (t : Nat) := g.a*q*q + g.b*t*t
def Group.atPoint (g : Group) (t u pl ph : Nat) : Point :=
  ⟨g.c*t*t, g.denom t*q, u, pl, ph⟩

def valid (g : Group) (b : Box) (h : Hints) : Bool :=
  let l := g.atPoint b.a b.c h.low (h.low+2)
  let r := g.atPoint b.b b.h (h.high-2) h.high
  let m := g.atPoint ((b.a+b.b)/2) ((b.c+b.h)/2) h.midLo h.midHi
  -- The pi interval can span more than one unit at scale 2^80.
  (g.atPoint b.a b.c l.pl h.high).valid &&
  (g.atPoint b.b b.h h.low r.ph).valid && m.valid

structure Domain where
  t0 : Nat
  t1 : Nat
  u0 : Nat
  u1 : Nat
  x : Nat
  y : Nat
  lo : Point
  hi : Point
  wl : Nat
  wh : Nat

def domain (g : Group) (b : Box) (h : Hints) (center : Bool) : Domain :=
  let t := (b.a+b.b)/2
  let u := (b.c+b.h)/2
  let l := if center then t else b.a
  let r := if center then t else b.b
  let v := if center then u else b.c
  let w := if center then u else b.h
  let p := g.atPoint l v (if center then h.midLo else h.low) h.midHi
  let s := g.atPoint r w h.midLo (if center then h.midHi else h.high)
  ⟨l,r,v,w,b.b-t,b.h-u,p,s,g.b*l*l*q/g.denom l, up (g.b*r*r*q) (g.denom r)⟩

-- One universal differentiated Gram polynomial per (group,i,j), independent
-- of the panel.  The r-th block holds k=0..4+i in increasing order.
structure Row where
  i : Nat
  j : Nat
  fac : Nat
  count : Nat
  pos : Nat
  neg : Nat

def laneBits : Nat := 320
def laneMask : Nat := (1 <<< laneBits)-1

def packBasis (w v m : Nat) (upperBound : Bool) : Nat :=
  let den := Nat.pow q (m-1)
  ((List.range (m+1)).map fun k =>
    let n := Nat.pow w k * Nat.pow v (m-k)
    let f := if upperBound then up n den else n/den
    f <<< ((m-k)*laneBits)).foldl Nat.add 0

def extract (x m r : Nat) :=
  (x >>> ((m+r*(m+1))*laneBits)) &&& laneMask

def radial (d : Domain) (n : Nat) : List (Nat × Nat) :=
  let a := d.lo.zn
  let b := d.lo.zd
  let c := d.hi.zn
  let f := d.hi.zd
  let l := decayLo c f
  let h := decayHi a b
  let dl := Nat.pow scale (power c f)
  let dh := Nat.pow scale (power a b)
  (List.range n).map fun r =>
    (l*q*Nat.pow a r/(dl*Nat.pow b r), up (h*q*Nat.pow c r) (dh*Nat.pow f r))

def angular (d : Domain) (m : Nat) :=
  (packBasis d.wl (q-d.wh) m false, packBasis d.wh (q-d.wl) m true)

def evalRow (d : Domain) (rad : List (Nat × Nat)) (row : Row) : Interval :=
  let i := row.i
  let j := row.j
  let m := 4+i
  let basis := angular d m
  let lp := basis.1*row.pos
  let ln := basis.2*row.neg
  let hp := basis.2*row.pos
  let hn := basis.1*row.neg
  let sum := ((List.range row.count).zipWith (fun r e =>
    let l := Int.ofNat (extract lp m r) - Int.ofNat (extract ln m r)
    let h := Int.ofNat (extract hp m r) - Int.ofNat (extract hn m r)
    times ⟨l,h⟩ e.1 e.2) rad).foldl plus ⟨0,0⟩
  let k := j/2
  let l := d.lo.pl * Nat.pow (d.lo.num*q/d.lo.den) k * (if j%2 == 0 then d.u0 else q)
  let h := d.hi.ph * Nat.pow (up (d.hi.num*q) d.hi.den) k * (if j%2 == 0 then d.u1 else q)
  let num := Nat.pow d.x i * Nat.pow d.y j
  let den := 8 * scale * row.fac * Nat.pow q (3+k+j)
  -- Gram entries use 80 bits. The output also uses 80 bits.
  let z := times sum l h
  let s := times z (num*Nat.pow d.t0 i) (num*Nat.pow d.t1 i)
  roundOut s (den*Nat.pow (d.t0*d.t1) i)

structure Table where
  group : Group
  center : List Row
  tail : List Row

def evalGroup (b : Box) (n : Nat) (t : Table) (h : Hints) : List Interval :=
  let c := domain t.group b h true
  let f := domain t.group b h false
  t.center.map (evalRow c (radial c n)) ++ t.tail.map (evalRow f (radial f n))

def rows (b : Box) (n : Nat) (tables : List Table) (hs : List Hints) : List Interval :=
  (tables.zipWith (evalGroup b n) hs).foldl (List.zipWith plus)
    (List.replicate (n*n) ⟨0,0⟩)

def validBox (b : Box) : Bool :=
  Nat.blt 0 b.a && Nat.blt b.a b.b && Nat.ble b.b q && Nat.blt b.c b.h &&
    Nat.beq ((b.b-b.a)%2) 0 && Nat.beq ((b.h-b.c)%2) 0

def base (b : Box) (alpha i j : Nat) : Interval :=
  let t := (b.a+b.b)/2
  let u := (b.c+b.h)/2
  let x := b.b-t
  let y := b.h-u
  let s := if i == 0 then t else x
  let pos := if i ≤ 1 && j == 0 then s*q*q*q else 0
  let neg := if i ≤ 2 && j ≤ 1 then
    alpha * (if i == 2 then x*x else s*(q+(i+1)*t)) * (if j == 0 then u else y) else 0
  let val := (Int.ofNat pos - Int.ofNat neg) * Int.ofNat scale
  roundOut ⟨val,val⟩ (q*q*q*q)

def enclose (b : Box) (alpha n : Nat) (tabs : List Table) (hs : List Hints) :=
  let data := rows b n tabs hs
  let ctr := (tabs.headD ⟨⟨0,0,0⟩,[],[]⟩).center
  let coeff := ctr.zipWith (fun r v => plus (base b alpha r.i r.j) v) data
  let err := (coeff.map fun v => (v.h-v.l).toNat).foldl Nat.add 0
  let rem := ((data.drop ctr.length).map mag).foldl Nat.add 0
  (coeff.map (fun v => v.l),err,rem)

def validData (b : Box) (tabs : List Table) (hs : List Hints) :=
  validBox b && Nat.beq tabs.length 24 && Nat.beq hs.length 24 &&
    (tabs.zipWith (fun t h => valid t.group b h) hs).all id

def jetOK (b : Box) (alpha n : Nat) (tabs : List Table) (hs : List Hints)
    (packed err rem : Nat) : Bool :=
  let r := enclose b alpha n tabs hs
  let bias := Int.ofNat (1 <<< 95)
  validData b tabs hs && Nat.beq r.2.1 err && Nat.beq r.2.2 rem &&
    (r.1.zipWith (fun v i =>
      decide (v = Int.ofNat ((packed >>> (96*i)) &&& ((1 <<< 96)-1))-bias))
      (List.range r.1.length)).all id

end PerdewSunSchurPSD6Cert.Gate
