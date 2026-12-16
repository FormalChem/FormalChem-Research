import Stage7CClosure.GeneralEval

namespace Stage7C.General
open Signed Factored

def waveRange (w : Table) (a b : Nat) (f : Family) (i : Nat) :=
  horner (delta w.m a b) (term f w.m w.r w.rows.length i) 0 w.rows.length

def waveY (w : Table) (a b i : Nat) :=
  (((waveRange w a b Full.high i).scale (2^64)).add (waveRange w a b Full.low i)).down (2^58)

def amp (word i : Nat) := ((limb word 80 i : Int) - 2^79) * 2^80

def checkWave (w : Table) (a b word : Nat) :=
  safe w a b && each (fun i =>
    let y := amp word i
    decide ((waveY w a b i).hi*1000 ≤ y * (if y < 0 then 12568 else 12564))) 15

structure Window (w : Table) where
  a : Nat
  b : Nat
  word : Nat
  checked : checkWave w a b word = true

def yPrice (c d word : Nat) :=
  (sum (fun i => weighted ((Full.yEdge c d (i+1)).sub (Full.yEdge c d i)) (amp word i)) 15).down unit

def liftE (b : Nat) :=
  let s := ((point b).mul (point b)).scale 20000
  (((point (79600*unit:Nat)).add ((point b).scale 541000000)).add (s.scale 400000000)).add ((s.mul s).scale 24000000000)

def fee (a b c d h word g : Nat) : Int :=
  let T : Range := ⟨a,b⟩
  let tt := T.mul T
  let z := (yPrice c d word).add ((T.mul (point (↑(d*2^111:Nat) : Int))).scale g)
  (tt.mul (z.sub (tt.mul (point (↑(h*2^31:Nat) : Int))))).hi

def scaledPrice (a b c d h idx : Nat) :=
  h == 0 || line ((a:Rat)*c/2^145) ((b:Rat)*d/2^145) 0 ((h:Rat)/2^96) (segments.drop idx)

abbrev Slices (w : Table) := List (Window w × Nat × Bool)

def sweep (w : Table) (p : Cache) (U : Jet) (a b c d h q z : Nat) : Slices w → List Bool
  | [] => [a == b]
  | (s,g,right)::xs =>
    (a == s.a && decide ((liftE s.b).hi ≤ (↑(g*unit:Nat):Int)) &&
      decide ((timeBound w p U (fee s.a s.b c d h s.word g) s.a s.b right).hi +
        (↑q:Int)*2^28 ≤ (↑z:Int)*2^8)) :: sweep w p U s.b b c d h q z xs

def far (a b c : Nat) (k : Int) :=
  let T : Range := ⟨a,b⟩
  let z := one.sub ((alpha.mul (one.add T)).mul (point (↑(c*2^111:Nat) : Int)))
  (T.mul T).mul ((T.mul z).add ((point k).scale 2))

abbrev Local (w : Table) := Nat × Nat × Nat × Bool × Cache × Slices w
abbrev Part (w : Table) := Nat × Nat × Nat × (Local w ⊕ (Window w × Nat))

def checkLocal (w : Table) (a b c d h q : Nat) (l : Local w) :=
  let (code,z,idx,right,p,ts) := l
  let U := argU c d right
  validAt code p U && productsAt code p 0 w.rows p.values &&
    priced c d z idx right (slopeBound w p a b) &&
    (sweep w p U a b c d h q z ts).all id

def checkFar (w : Table) (a b c d h q : Nat) (r : Window w × Nat) :=
  let (s,g) := r
  a == s.a && b == s.b && decide (768*2^17 ≤ c) && decide ((liftE b).hi ≤ (↑(g*unit:Nat):Int)) &&
    decide ((far a b c (fee a b c d h s.word g)).hi + (↑q:Int)*2^28 ≤ 0)

def check (w : Table) (a b c q : Nat) (p : Part w) :=
  let (d,h,idx,r) := p
  scaledPrice a b c d h idx && Sum.elim (checkLocal w a b c d h q) (checkFar w a b c d h q) r

structure Record (w : Table) (a b : Nat) where
  lo : Nat
  q : Nat
  part : Part w
  ok : check w a b lo q part = true

def record {w : Table} {a b c q : Nat} {p : Part w}
    (hp : check w a b c q p = true) : Record w a b := ⟨c,q,p,hp⟩

def chain {w : Table} {a b : Nat} (c d q : Nat) :
    List (Record w a b) → Bool
  | [] => c == d
  | r::rs => c == r.lo && q == r.q && chain r.part.1 d q rs

def matchesCells {w : Table} {a b : Nat}
    (ps : List (List (Record w a b))) (lo code : Nat) : List Cell → Bool
  | [] => true
  | z::zs =>
    let i := limb code 144 0
    (i == 0 || chain lo z.hi (z.negTop-z.err) (ps[i-1]?.getD [])) &&
      matchesCells ps z.hi (code >>> 144) zs

structure BandProof (s : Signed.RowPlan) where
  w : Table

  a : Nat
  b : Nat
  code : Nat
  ps : List (List (Record w a b))
  table_ok : w.ok = true
  ha : a = s.1.1.1.left * 2^97
  hb : b = s.1.1.1.right * 2^97
  bounds : safe w a b = true
  cells : matchesCells ps 0 code s.1.1.1.cells = true

end Stage7C.General
