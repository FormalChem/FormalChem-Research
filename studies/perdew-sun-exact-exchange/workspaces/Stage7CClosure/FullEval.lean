import Stage7CClosure.FullData
import Stage7CClosure.FactoredGrid
import Stage7CClosure.SignedGrid

namespace Stage7C.Full
open Factored Signed

/-- The two words store a bound in units of t³u, and fifteen bounds
in units of t² / 2³². The bounds are verified once per strip. -/
structure Caps where
  g : Nat
  y : Nat

def Caps.amplitude (h : Caps) (i : Nat) := limb h.y 64 i * 2^96

def phaseRange (w : Table) (f : Family) (i : Nat) :=
  horner ⟨-w.r,w.r⟩ (fun j => term f w.m w.r w.rows.length i j) 0 w.rows.length

def hermRange (w : Table) :=
  sum (fun j => (phaseRange w hermite j).mul (pPref j)) 8

def yukRange (w : Table) (i : Nat) :=
  (((phaseRange w high i).scale (2^64)).add (phaseRange w low i)).down (2^58)

def checkY (w : Table) (h : Caps) (i : Nat) :=
  decide ((yukRange w i).hi ≤ (h.amplitude i : Int) * 12)

def checkCaps (w : Table) (h : Caps) :=
  decide ((hermRange w).hi + 382000 * (unit : Int) ≤ (↑(h.g * unit : Nat) : Int)) &&
    each (checkY w h) 15

def yShape (c d i : Nat) :=
  one.sub (decay60 ((yVal i).mul ⟨↑(c*2^111 : Nat),↑(d*2^111 : Nat)⟩))

def yEdge (c d : Nat) : Nat → Range
  | 0 => point 0
  | i+1 => if i < 14 then yShape c d i else one

def yukCap (h : Caps) (c d : Nat) :=
  (sum (fun i => ((yEdge c d (i+1)).sub (yEdge c d i)).scale (h.amplitude i)) 15).down unit

def amount (h : Caps) (b c d : Nat) :=
  let t := point b
  ((t.mul t).mul ((yukCap h c d).add ((t.mul (point (↑(d*2^111 : Nat) : Int))).scale h.g))).hi

def short (b d : Nat) := decide (b * 2^17 ≤ unit) && decide (b * d ≤ 80 * unit)

def checkPiece (w : Table) (h : Caps) (a b c q : Nat) (p : Piece) :=
  let (r,z,idx,right,v,xs) := p
  let U := argU c r right
  short b r && valid v U && products v 0 w.rows v.values &&
    priced c r z idx right (slopeBound w v a b) &&
    (sweepT w v U z q (amount h b c r) a b xs).all id

theorem piece_ok {w : Table} {h : Caps} {a b c q r z idx : Nat}
    {right : Bool} {v : Cache} {xs : Times}
    (hs : short b r = true)
    (hv : valid v (argU c r right) = true) (hp : products v 0 w.rows v.values = true)
    (hl : priced c r z idx right (slopeBound w v a b) = true)
    (ht : (sweepT w v (argU c r right) z q (amount h b c r) a b xs).all id = true) :
    checkPiece w h a b c q (r,z,idx,right,v,xs) = true := by
  simp only [checkPiece,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hs,hv⟩,hp⟩,hl⟩,ht⟩

structure Record (w : Table) (h : Caps) (a b : Nat) where
  lo : Nat
  q : Nat
  part : Piece
  ok : checkPiece w h a b lo q part = true

def record {w : Table} {h : Caps} {a b c q : Nat} {p : Piece}
    (hp : checkPiece w h a b c q p = true) : Record w h a b := ⟨c,q,p,hp⟩

def chain {w : Table} {h : Caps} {a b : Nat} (c d q : Nat) :
    List (Record w h a b) → Bool
  | [] => c == d
  | r::rs => c == r.lo && q == r.q && chain r.part.1 d q rs

def matchesCells {w : Table} {h : Caps} {a b : Nat}
    (ps : List (List (Record w h a b))) (lo code : Nat) : List Cell → Bool
  | [] => true
  | z::zs =>
    let i := limb code 144 0
    (i == 0 || chain lo z.hi (z.negTop-z.err) (ps[i-1]?.getD [])) &&
      matchesCells ps z.hi (code >>> 144) zs

structure BandProof (s : Signed.RowPlan) where
  w : Table
  h : Caps
  a : Nat
  b : Nat
  code : Nat
  ps : List (List (Record w h a b))
  table_ok : w.ok = true
  caps_ok : checkCaps w h = true
  ha : a = s.1.1.1.left * 2^97
  hb : b = s.1.1.1.right * 2^97
  bounds : safe w a b = true
  cells : matchesCells ps 0 code s.1.1.1.cells = true

end Stage7C.Full
