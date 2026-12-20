import Stage7CClosure.AdaptivePacking

namespace Stage7C.Adaptive
open Factored Signed

/-- A radial basis depends on the radius interval and expansion origin,
so the same proof can be used in several time bands. -/
structure Basis where
  c : Nat
  d : Nat
  code : Nat
  side : Bool
  endpoint : Coeff
  secant : Coeff
  checked : General.validAt code ⟨endpoint,secant,[]⟩ (argU c d side) = true

structure Columns (w : Table) where
  code : Nat
  rows : List Packed.Words
  checked : Packed.valid code w.rows rows = true

structure Job (w : Table) where
  radial : Basis
  cols : Option (Columns w)
  values : List (Range × Range)
  height : Nat
  idx : ScaledLine
  z : Nat
  line : Nat
  slices : Slices w

def Job.cache {w : Table} (j : Job w) : Cache :=
  ⟨j.radial.endpoint,j.radial.secant,j.values⟩

def Job.part {w : Table} (j : Job w) : Part w :=
  (j.radial.d,j.height,j.idx,.inl (j.radial.code,j.z,j.line,j.radial.side,j.cache,j.slices))

def calculate (w : Table) (j : Job w) :=
  match j.cols with
  | none => General.productsAt j.radial.code j.cache 0 w.rows j.values
  | some cs =>
    let e := load j.radial.endpoint
    let s := load j.radial.secant
    cs.code == j.radial.code && Packed.bounded e && Packed.bounded s &&
      Packed.products (Packed.make Packed.left e) (Packed.make Packed.left s) 0 cs.rows j.values

def run (w : Table) (a b q : Nat) (j : Job w) :=
  let c := j.radial.c
  let d := j.radial.d
  scaledPrice a b c d j.height j.idx &&
    calculate w j && priced c d j.z j.line j.radial.side (slopeBound w j.cache a b) &&
    (sweep w j.cache (argU c d j.radial.side) a b c d j.height q j.z j.slices).all id

def Accepted (w : Table) (a b c q : Nat) (p : Part w) : Prop :=
  check w a b c q p = true ∨
    ∃ j : Job w, c = j.radial.c ∧ p = j.part ∧ run w a b q j = true

structure Record (w : Table) (a b : Nat) where
  lo : Nat
  q : Nat
  part : Part w
  ok : Accepted w a b lo q part

def record {w : Table} {a b c q : Nat} {p : Part w}
    (hp : check w a b c q p = true) : Record w a b := ⟨c,q,p,.inl hp⟩

def certified {w : Table} {a b q : Nat} {j : Job w}
    (h : run w a b q j = true) : Record w a b :=
  ⟨j.radial.c,q,j.part,.inr ⟨j,rfl,rfl,h⟩⟩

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

end Stage7C.Adaptive
