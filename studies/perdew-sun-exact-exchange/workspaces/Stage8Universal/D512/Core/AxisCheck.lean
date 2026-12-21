import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core Contraction

def vec (n : Nat) (f : Nat → Int) := (List.range n).map f
def left (n i : Nat) (a : Table) :=
  encode (8737*(i+1)) (vec n fun k => a k i)
def right (n i : Nat) (a : Table) :=
  encode (6667*(i+1)) (vec n fun k => a k i).reverse
def front (a : Table) := (List.range 61).map fun i => left 514 i a
def back (n : Nat) (a : Table) := (List.range 61).map fun i => right n i a

namespace AxisCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

abbrev Data := List Nat
def mask100 : Nat := nat_lit 1267650600228229401496703205375
def off98 : Int := Int.ofNat (nat_lit 316912650057057350374175801344)
def readNat (x : Nat) (j : Nat) : Int :=
  ((Nat.land (Nat.shiftRight x (100*j)) mask100 : Nat) : Int) - off98
def read (ds : Data) (i j : Nat) : Int := readNat (ds[i]?.getD 0) j
def old (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => f i

def validGrid (z : Interval) (c h : Int) : Bool :=
  decide (c*Q = ((z.1:Int)+z.2)*gridScale ∧ h*Q = ((z.2:Int)-z.1)*gridScale ∧
    c.natAbs ≤ 2*gridScale ∧ z.1 ≤ Q ∧ z.2 ≤ Q)

def xcell (i : Nat) := radialGrid[i]?.getD (0,0)
def ycell (i : Nat) := angleGrid[i%97]?.getD (0,0)
def flip (i : Nat) := decide (97 ≤ i)
def bounded (f : Nat → Int) (n m : Nat) :=
  every (fun i => decide ((f i).natAbs ≤ m)) n

def radStep (c : Int) (h : Nat) (f : Table) (i : Nat) :=
  every (fun k => f (i+2) k ==
    radialCoeff c h (f i k) (f (i+1) k) (old (f (i+1)) k)) 61

def radCharge (h : Nat) (f : Table) :=
  ((List.range 1025).map fun i => (1025-i)*radialCharge 60 h (f (i+1) 60)).sum

def radialOK (z : Interval) (f : Table) :=
  let c := (grid z).1
  let h := (grid z).2.toNat
  validGrid z c h &&
    every (fun k => f 0 k == (if k = 0 then 2^79 else 0) &&
      f 1 k == (if k = 0 then 2^64*c else if k = 1 then (2:Int)^64*h else 0)) 61 &&
    every (radStep c h f) 1025 &&
    decide (radCharge h f ≤ 35883151)

def initX (a : Table) (k : Nat) := if k = 0 then (2:Int)^79 else a (k-1) 0
def initY (b : Table) (k : Nat) := if k = 0 then (0:Int) else b (k-1) 0

def angStep (c h : Int) (a b : Table) (k : Nat) :=
  let x := initX a k
  let y := initY b k
  let u := 4*(gridScale:Int)^2 - c^2
  let v := 4*(gridScale:Int)*c
  let d := 4*(gridScale:Int)^2 + c^2
  a k 0 == (x*u-y*v).tdiv d && b k 0 == (y*u+x*v).tdiv d &&
    a k 59 == 0 && b k 59 == 0 && a k 60 == 0 && b k 60 == 0 &&
    every (fun i =>
      a k (i+1) == angleCoeff c h (k+1:Nat) i (a k i) (old (a k) i) (-b k i) &&
      b k (i+1) == angleCoeff c h (k+1:Nat) i (b k i) (old (b k) i) (a k i)) 60

def angularOK (z : Interval) (a b : Table) :=
  let c := (grid z).1
  let h := (grid z).2
  validGrid z c h && every (angStep c h a b) 1026

def bias (z : Int) := (z + 2^97).toNat
def pack (a : List Int) :=
  a.foldr (fun z r => Nat.add (bias z) (Nat.shiftLeft r 216)) 0

def taylor (f : Nat → Int) : Nat × Nat :=
  let v := vec 61 f
  (pack v, (v.sum + 61*2^97).toNat)

def weights (p : Nat) : Nat × Nat :=
  let v := vec 61 (bern p)
  (pack v.reverse, (v.sum + 61*2^97).toNat)

def dotParts (v w : Nat × Nat) : Bool × Nat :=
  let M := middle 216 61 v.1 w.1
  let X := M + 61 * 2^194
  let Y := 2^97 * (v.2 + w.2)
  if Y ≤ X then (false, (X - Y) >>> 115)
  else (true, (((Y - X) - 1) >>> 115) + 1)

def dot (v w : Nat × Nat) : Int :=
  let p := dotParts v w
  if p.1 then -(p.2 : Int) else (p.2 : Int)

def project (ws : List (Nat × Nat)) (f : Table) (k p : Nat) :=
  dot (taylor (f k)) (ws[p]?.getD (0,0))

def orient (inv : Bool) (a : Table) (k p : Nat) :=
  if inv then (-1:Int)^k * a k p else a k p

def evenRows (f : Table) (i : Nat) := f (2*i)

def intermediateOK (ys : List Row) :=
  ys.all fun v => packedC.all fun x =>
    let z := entry 144 1028 66 x.1 x.2 v.1 v.2
    decide (2^63 - 2^61 ≤ z ∧ z ≤ 2^63 + 2^61)

end AxisCheck
end Stage8Universal.D512.Basis

namespace Stage8Universal.D512.Basis.AxisCheck
open Core

def block (f : Nat → Bool) (i n : Nat) := every (fun j => f (i+j)) n

theorem join {f : Nat → Bool} {i n m : Nat}
    (a : block f i n = true) (b : block f (i+n) m = true) :
    block f i (n+m) = true := by
  unfold block at *
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [every, Bool.and_eq_true] at b
    rw [← Nat.add_assoc, every, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨ih b.1,b.2⟩

theorem full {f : Nat → Bool} {n : Nat} (h : block f 0 n = true) :
    every f n = true := by simpa only [block, Nat.zero_add] using h

theorem block_succ {f : Nat → Bool} (s n : Nat) :
    block f s (n+1) = (f s && block f (s+1) n) := by
  unfold block
  induction n generalizing s with
  | zero => simp [every]
  | succ n ih =>
    have hL : every (fun j => f (s + j)) (n + 2) =
        (every (fun j => f (s + j)) (n + 1) && f (s + (n + 1))) := by
      rw [show n + 2 = (n + 1) + 1 by omega]
      rfl
    rw [hL, ih s]
    have hR : every (fun j => f (s + 1 + j)) (n + 1) =
        (every (fun j => f (s + 1 + j)) n && f (s + 1 + n)) := rfl
    rw [hR, Bool.and_assoc]
    apply congrArg (fun b => f s && b)
    apply congrArg (fun b => every (fun j => f (s + 1 + j)) n && b)
    have : s + (n + 1) = s + 1 + n := by omega
    rw [this]

theorem every_of_forall {f : Nat → Bool} :
    ∀ {n}, (∀ i < n, f i = true) → every f n = true
  | 0, _ => by simp [every]
  | n+1, h => by
    rw [every]
    have h1 : every f n = true := every_of_forall (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [h1, h n (Nat.lt_succ_self n)]
    rfl


def radChecks (i : Nat) (ds : Data) :=
  radStep (grid (xcell i)).1 (grid (xcell i)).2.toNat (read ds)

def angChecks (j : Nat) (as bs : Data) :=
  angStep (grid (ycell j)).1 (grid (ycell j)).2 (read as) (read bs)

end Stage8Universal.D512.Basis.AxisCheck

namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768

theorem merge {f : Nat → Bool} {n i j k : Nat}
    (a : block f 0 i = true) (b : block f j k = true)
    (hj : j = i) (hn : n = i+k) : block f 0 n = true := by
  subst j n
  exact join a (by simpa only [Nat.zero_add] using b)

def radEnds (i : Nat) (ds : Data) :=
  let z := xcell i
  let c := (grid z).1
  let h := (grid z).2.toNat
  let f := read ds
  validGrid z c h &&
    every (fun k => f 0 k == (if k = 0 then 2^79 else 0) &&
      f 1 k == (if k = 0 then 2^64*c else if k = 1 then (2:Int)^64*h else 0)) 61 &&
    decide (radCharge h f ≤ 35883151)

theorem radFull {i : Nat} {ds : Data} (h : block (radChecks i ds) 0 1025 = true)
    (he : radEnds i ds = true) : radialOK (xcell i) (read ds) = true := by
  have hh := full h
  simp only [radialOK, radEnds, Bool.and_eq_true] at he ⊢
  exact ⟨⟨⟨he.1.1, he.1.2⟩, hh⟩, he.2⟩

theorem angFull {i : Nat} {as bs : Data} (h : block (angChecks i as bs) 0 1026 = true)
    (he : validGrid (ycell i) (grid (ycell i)).1 (grid (ycell i)).2 = true) :
    angularOK (ycell i) (read as) (read bs) = true :=
  Bool.and_eq_true_iff.mpr ⟨he, full h⟩

abbrev PackedRows := List (Nat × Nat)

def taylorOK (f : Table) (vs : PackedRows) (k : Nat) :=
  bounded (f k) 61 (2^97) && vs[k]? == some (taylor (f k))

def convert (inv : Bool) (w : Nat × Nat) : PackedRows → Nat → List Int
  | [], _ => []
  | v :: vs, k => (if inv then (-1:Int)^k * dot v w else dot v w) :: convert inv w vs (k+1)

def convertColumn (inv : Bool) (vs : PackedRows) (w : Nat × Nat) := convert inv w vs 0

theorem convert_eq (inv : Bool) (vs : PackedRows) (w : Nat × Nat) (i : Nat) :
    convert inv w vs i = vs.mapIdx fun k v => if inv then (-1:Int)^(i+k) * dot v w else dot v w := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    rw [convert, ih, List.mapIdx_cons]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

def rowVal (r : Row) (k : Nat) : Int :=
  ((Nat.land (Nat.shiftRight r.1 (144*(k+1))) (2^144-1) : Nat) : Int) - (offset : Int)

def decodeRow (r : Row) (n : Nat) : List Int :=
  (List.range n).map (rowVal r)

def closeFrom (r : Row) : Nat → List Int → Bool
  | _, [] => true
  | k, z :: zs =>
    decide ((rowVal r k - z).natAbs ≤ 1) && closeFrom r (k+1) zs

def closeRow (r : Row) (v : List Int) : Bool := closeFrom r 0 v

def rowLimb (r : Row) (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight r.1 (144*(k+1))) (2^144-1)

def limbParts (l : Nat) : Bool × Nat :=
  if offset ≤ l then (false, l - offset) else (true, offset - l)

def convN (inv : Bool) (w : Nat × Nat) : PackedRows → Nat → List (Bool × Nat)
  | [], _ => []
  | v :: vs, k =>
      let z := dotParts v w
      let z' := if inv && k % 2 = 1 then
          (if z.1 then (false, z.2) else (true, z.2)) else z
      z' :: convN inv w vs (k+1)

def closeN (r : Row) (rev : Bool) (n : Nat) : Nat → Nat → List (Bool × Nat) → Bool
  | _, sumL, [] =>
      decide (sumL == (r.2 >>> 61) + (n - n/2) * offset) &&
        decide (r.2 &&& (2^61 - 1) == 0)
  | p, sumL, z :: zs =>
      let idx := if rev then n - 1 - p else p
      let l := rowLimb r idx
      let a := limbParts l
      let ok := decide (z.2 ≤ 2^60) &&
        (if a.1 == z.1 then
          decide ((if a.2 ≤ z.2 then z.2 - a.2 else a.2 - z.2) ≤ 1)
        else decide (a.2 + z.2 ≤ 1))
      ok && closeN r rev n (p+1) (sumL + l) zs

def columnOK (rev inv : Bool) (vs : PackedRows) (ws : PackedRows) (rs : List Row) (p : Nat) :=
  let w := ws[p]?.getD (0,0)
  let r := rs[p]?.getD (0,0)
  let n := vs.length
  let v := convN inv w vs 0
  let index := if rev then 6667*(p+1) else 8737*(p+1)
  (r.1 &&& (2^144-1) == index+1) &&
    (r.1 >>> (144*(n+1)) == 0) &&
    closeN r rev n 0 0 v

def link (n : Nat) (rev inv : Bool) (f : Table) (vs ws : PackedRows) (rs : List Row) :=
  vs.length == n && rs.length == 61 && every (taylorOK f vs) n &&
    every (columnOK rev inv vs ws rs) 61

end Stage8Universal.D512.Basis.AxisCheck

namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
theorem linkFull {n : Nat} {rev inv : Bool} {f : Table} {vs ws : PackedRows} {rs : List Row}
    (ht : every (taylorOK f vs) n = true)
    (hc : every (columnOK rev inv vs ws rs) 61 = true)
    (hl : (vs.length == n && rs.length == 61) = true) :
    link n rev inv f vs ws rs = true := by
  unfold link
  rw [hl,ht,hc]
  rfl
end Stage8Universal.D512.Basis.AxisCheck


namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768

def radStepLoop (c : Int) (h : Nat) (x0 x1 x2 : Nat) : Nat → Nat → Int → Bool
  | 0, _, _ => true
  | n+1, k, prev =>
      let a := readNat x0 k
      let b := readNat x1 k
      let z := readNat x2 k
      (z == radialCoeff c h a b prev) && radStepLoop c h x0 x1 x2 n (k+1) b

def radBlock (c : Int) (h : Nat) : List Nat → Nat → Bool
  | _, 0 => true
  | x0 :: x1 :: x2 :: rest, n+1 =>
      radStepLoop c h x0 x1 x2 61 0 0 && radBlock c h (x1 :: x2 :: rest) n
  | _, _ => false

end Stage8Universal.D512.Basis.AxisCheck

namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768

theorem get?_of_drop_cons {l : List Nat} {s : Nat} {a : Nat} {rest : List Nat}
    (h : l.drop s = a :: rest) : l[s]? = some a := by
  have h0 := congrArg (fun x => x[0]?) h
  simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at h0
  exact h0

theorem drop_succ_of_cons {l : List Nat} {s : Nat} {a : Nat} {rest : List Nat}
    (h : l.drop s = a :: rest) : l.drop (s+1) = rest := by
  have hd : l.drop (s+1) = (l.drop s).drop 1 := by
    have := List.drop_drop (i := 1) (j := s) (l := l)
    exact this.symm
  rw [hd, h]
  rfl

theorem radStepLoop_sound (c : Int) (h : Nat) (x0 x1 x2 : Nat) :
    ∀ n k prev, radStepLoop c h x0 x1 x2 n k prev = true →
      ∀ j < n,
        (readNat x2 (k+j) == radialCoeff c h (readNat x0 (k+j)) (readNat x1 (k+j))
          (if j = 0 then prev else readNat x1 (k+j-1))) = true
  | 0, _, _, _, j, hj => by omega
  | n+1, k, prev, hh, j, hj => by
    simp only [radStepLoop, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have hj' : j < n := by omega
      have hrec := radStepLoop_sound c h x0 x1 x2 n (k+1) (readNat x1 k) hh.2 j hj'
      have e1 : k + (j + 1) = k + 1 + j := by omega
      rw [← e1] at hrec
      by_cases hzero : j = 0
      · subst j
        simpa using hrec
      · have hsucc : j + 1 ≠ 0 := by omega
        simp only [hsucc, ite_false] at ⊢
        simpa [hzero] using hrec

theorem radBlock_to_block (i : Nat) (ds : Data) :
    ∀ s n, radBlock (grid (xcell i)).1 (grid (xcell i)).2.toNat (ds.drop s) n = true →
      block (radChecks i ds) s n = true := by
  intro s n
  induction n generalizing s with
  | zero => intro _; simp [block, every]
  | succ n ih =>
    intro hb
    rw [block_succ]
    cases hd : ds.drop s with
    | nil => simp [radBlock, hd] at hb
    | cons x0 r0 =>
      cases r0 with
      | nil => simp [radBlock, hd] at hb
      | cons x1 r1 =>
        cases r1 with
        | nil => simp [radBlock, hd] at hb
        | cons x2 rest =>
          rw [hd] at hb
          simp only [radBlock, Bool.and_eq_true] at hb
          have h0 : ds[s]? = some x0 := get?_of_drop_cons hd
          have h1 : ds[s+1]? = some x1 := by
            have := congrArg (fun x => x[1]?) hd
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_drop] at this
            simpa [Nat.add_comm] using this
          have h2 : ds[s+2]? = some x2 := by
            have := congrArg (fun x => x[2]?) hd
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_drop] at this
            simpa [Nat.add_assoc, Nat.add_comm] using this
          have htail : ds.drop (s+1) = x1 :: x2 :: rest := by
            have hd1 : ds.drop (s+1) = (ds.drop s).drop 1 := by
              have := List.drop_drop (i := 1) (j := s) (l := ds)
              exact this.symm
            rw [hd1, hd]
            rfl
          rw [Bool.and_eq_true]
          constructor
          · unfold radChecks radStep
            apply every_of_forall
            intro k hk
            have hs := radStepLoop_sound (grid (xcell i)).1 (grid (xcell i)).2.toNat
              x0 x1 x2 61 0 0 hb.1 k hk
            have hr0 : read ds s = fun j => readNat x0 j := by
              funext j; simp [read, h0]
            have hr1 : read ds (s+1) = fun j => readNat x1 j := by
              funext j; simp [read, h1]
            have hr2 : read ds (s+2) = fun j => readNat x2 j := by
              funext j; simp [read, h2]
            have hold : old (read ds (s+1)) k = if k = 0 then 0 else readNat x1 (k-1) := by
              rw [hr1]
              cases k with
              | zero => rfl
              | succ k => rfl
            rw [hold, hr0, hr1, hr2]
            simpa using hs
          · exact ih (s+1) (by simpa [htail] using hb.2)

end Stage8Universal.D512.Basis.AxisCheck

namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem old_read (x : Nat) : ∀ i, old (fun j => readNat x j) i =
    if i = 0 then 0 else readNat x (i-1)
  | 0 => rfl
  | i+1 => by
    rw [show old (fun j => readNat x j) (i + 1) = readNat x i from rfl]
    simp

def angInner (c h : Int) (k : Nat) (xa xb : Nat) : Nat → Nat → Int → Int → Bool
  | 0, _, _, _ => true
  | n+1, i, pa, pb =>
      let ai := readNat xa i
      let bi := readNat xb i
      (readNat xa (i+1) == angleCoeff c h (k+1) i ai pa (-bi)) &&
      (readNat xb (i+1) == angleCoeff c h (k+1) i bi pb ai) &&
      angInner c h k xa xb n (i+1) ai bi

def angStepRow (c h : Int) (k : Nat) (x y : Int) (xa xb : Nat) : Bool :=
  let u := 4*(gridScale:Int)^2 - c^2
  let v := 4*(gridScale:Int)*c
  let d := 4*(gridScale:Int)^2 + c^2
  let a0 := readNat xa 0
  let b0 := readNat xb 0
  (a0 == (x*u-y*v).tdiv d) && (b0 == (y*u+x*v).tdiv d) &&
    readNat xa 59 == 0 && readNat xb 59 == 0 &&
    readNat xa 60 == 0 && readNat xb 60 == 0 &&
    angInner c h k xa xb 60 0 0 0

def angBlockAux (c h : Int) : List Nat → List Nat → Nat → Nat → Int → Int → Bool
  | _, _, 0, _, _, _ => true
  | xa :: as, xb :: bs, n+1, k, x, y =>
      angStepRow c h k x y xa xb &&
      angBlockAux c h as bs n (k+1) (readNat xa 0) (readNat xb 0)
  | _, _, _, _, _, _ => false

def angBlock (c h : Int) (as bs : Data) (s n : Nat) : Bool :=
  let x := if s = 0 then (2:Int)^79 else readNat (as[s-1]?.getD 0) 0
  let y := if s = 0 then (0:Int) else readNat (bs[s-1]?.getD 0) 0
  angBlockAux c h (as.drop s) (bs.drop s) n s x y

theorem angInner_sound (c h : Int) (k : Nat) (xa xb : Nat) :
    ∀ n i pa pb, angInner c h k xa xb n i pa pb = true →
      ∀ j < n,
        ((readNat xa (i+j+1) == angleCoeff c h (k+1) ((i+j : Nat) : Int) (readNat xa (i+j))
            (if j = 0 then pa else readNat xa (i+j-1)) (-(readNat xb (i+j)))) &&
         (readNat xb (i+j+1) == angleCoeff c h (k+1) ((i+j : Nat) : Int) (readNat xb (i+j))
            (if j = 0 then pb else readNat xb (i+j-1)) (readNat xa (i+j)))) = true
  | 0, _, _, _, _, j, hj => by omega
  | n+1, i, pa, pb, hh, j, hj => by
    simp only [angInner, Bool.and_eq_true] at hh
    cases j with
    | zero =>
      simpa [Bool.and_eq_true, Nat.add_zero, ite_true] using hh.1
    | succ j =>
      have hj' : j < n := by omega
      have hrec := angInner_sound c h k xa xb n (i+1) (readNat xa i) (readNat xb i)
        hh.2 j hj'
      have e1 : i + (j + 1) = i + 1 + j := by omega
      have e1' : i + (j + 1) + 1 = i + 1 + j + 1 := by omega
      rw [← e1] at hrec
      by_cases hzero : j = 0
      · subst j
        simpa using hrec
      · have hsucc : j + 1 ≠ 0 := by omega
        simp only [hsucc, ite_false] at ⊢
        simpa [hzero] using hrec

theorem angInner_to_every (c h : Int) (k : Nat) (xa xb : Nat)
    (hin : angInner c h k xa xb 60 0 0 0 = true) :
    every (fun i =>
      (readNat xa (i+1) == angleCoeff c h (k+1) i (readNat xa i)
          (if i = 0 then 0 else readNat xa (i-1)) (-(readNat xb i))) &&
      (readNat xb (i+1) == angleCoeff c h (k+1) i (readNat xb i)
          (if i = 0 then 0 else readNat xb (i-1)) (readNat xa i))) 60 = true := by
  apply every_of_forall
  intro i hi
  have := angInner_sound c h k xa xb 60 0 0 0 hin i hi
  simpa using this

theorem angBlock_to_block (j : Nat) (as bs : Data) :
    ∀ s n, angBlock (grid (ycell j)).1 (grid (ycell j)).2 as bs s n = true →
      block (angChecks j as bs) s n = true := by
  intro s n
  induction n generalizing s with
  | zero => intro _; simp [block, every]
  | succ n ih =>
    intro hb
    rw [block_succ]
    unfold angBlock at hb
    cases ha : as.drop s with
    | nil => simp [angBlockAux, ha] at hb
    | cons xa ra =>
      cases hb' : bs.drop s with
      | nil => simp [angBlockAux, ha, hb'] at hb
      | cons xb rb =>
        rw [ha, hb'] at hb
        simp only [angBlockAux, Bool.and_eq_true] at hb
        have hxa : as[s]? = some xa := get?_of_drop_cons ha
        have hxb : bs[s]? = some xb := get?_of_drop_cons hb'
        have hra : ra = as.drop (s+1) := (drop_succ_of_cons ha).symm
        have hrb : rb = bs.drop (s+1) := (drop_succ_of_cons hb').symm
        have hx : (if s = 0 then (2:Int)^79 else readNat (as[s-1]?.getD 0) 0) =
            initX (read as) s := by
          unfold initX
          by_cases hs : s = 0
          · simp [hs]
          · have hsp : s = (s-1)+1 := by omega
            rw [hsp, Nat.add_sub_cancel]
            simp [read]
        have hy : (if s = 0 then (0:Int) else readNat (bs[s-1]?.getD 0) 0) =
            initY (read bs) s := by
          unfold initY
          by_cases hs : s = 0
          · simp [hs]
          · have hsp : s = (s-1)+1 := by omega
            rw [hsp, Nat.add_sub_cancel]
            simp [read]
        rw [hx, hy] at hb
        rw [Bool.and_eq_true]
        constructor
        · unfold angChecks angStep
          simp only [Bool.and_eq_true]
          have hra0 : read as s = fun i => readNat xa i := by
            funext i; simp [read, hxa]
          have hrb0 : read bs s = fun i => readNat xb i := by
            funext i; simp [read, hxb]
          rw [hra0, hrb0]
          simp only [old_read]
          -- hb.1 : angStepRow ...
          unfold angStepRow at hb
          simp only [Bool.and_eq_true] at hb
          obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := hb.1
          refine ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,?_⟩
          apply angInner_to_every
          exact h7
        · have htail : angBlock (grid (ycell j)).1 (grid (ycell j)).2 as bs (s+1) n = true := by
            unfold angBlock
            rw [← hra, ← hrb]
            -- need the initial x,y for s+1 equal readNat xa 0, readNat xb 0
            have hxs : (if s + 1 = 0 then (2:Int)^79 else readNat (as[s + 1 - 1]?.getD 0) 0) =
                readNat xa 0 := by
              have hne : ¬ (s + 1 = 0) := by omega
              simp only [hne, ite_false, show s + 1 - 1 = s by omega, hxa, Option.getD_some]
            have hys : (if s + 1 = 0 then (0:Int) else readNat (bs[s + 1 - 1]?.getD 0) 0) =
                readNat xb 0 := by
              have hne : ¬ (s + 1 = 0) := by omega
              simp only [hne, ite_false, show s + 1 - 1 = s by omega, hxb, Option.getD_some]
            rw [hxs, hys]
            exact hb.2
          exact ih (s+1) htail

def tCheck (row : Nat) (w : Nat × Nat) : Bool :=
  every (fun j => decide ((readNat row j).natAbs ≤ 2^97)) 61 &&
    (w == taylor (fun j => readNat row j))

def taylorBlockAux (stride : Nat) : Data → PackedRows → Nat → Bool
  | _, _, 0 => true
  | ds, vs, n+1 =>
      match vs, ds with
      | w :: ws, row :: rest =>
          tCheck row w && taylorBlockAux stride (rest.drop (stride-1)) ws n
      | _, _ => false

def taylorBlock (stride : Nat) (ds : Data) (vs : PackedRows) (s n : Nat) : Bool :=
  taylorBlockAux stride (ds.drop (stride*s)) (vs.drop s) n

theorem taylorBlockAux_sound (stride : Nat) (hs : 1 ≤ stride) :
    ∀ (n : Nat) (xs : Data) (ws : PackedRows) (ds : Data) (vs : PackedRows) (s : Nat),
      xs = ds.drop (stride * s) →
      ws = vs.drop s →
      taylorBlockAux stride xs ws n = true →
      ∀ j < n, taylorOK (fun i => read ds (stride * i)) vs (s + j) = true
  | 0, _, _, _, _, _, _, _, _, j, hj => by omega
  | n+1, xs, ws, ds, vs, s, hxs, hws, hblk, j, hj => by
    unfold taylorBlockAux at hblk
    cases ws with
    | nil => simp at hblk
    | cons w wt =>
      cases xs with
      | nil => simp at hblk
      | cons row rest =>
        rw [Bool.and_eq_true] at hblk
        cases j with
        | zero =>
          unfold tCheck at hblk
          rw [Bool.and_eq_true] at hblk
          have hrow : ds[stride * s]? = some row := by
            have h0 : (ds.drop (stride * s))[0]? = some row := by
              rw [← hxs]; rfl
            simpa [List.getElem?_drop] using h0
          have hread : read ds (stride * s) = fun i => readNat row i := by
            funext i; simp [read, hrow]
          have hvsw : vs[s]? = some w := by
            have h0 : (vs.drop s)[0]? = some w := by
              rw [← hws]; rfl
            simpa [List.getElem?_drop] using h0
          unfold taylorOK
          rw [Bool.and_eq_true]
          constructor
          · change every (fun i => decide ((read ds (stride * s) i).natAbs ≤ 2^97)) 61 = true
            simpa [hread] using hblk.1.1
          · have hvsw' : vs[s + 0]? = some w := by simpa using hvsw
            rw [hvsw']
            simp only [beq_iff_eq, Option.some.injEq]
            have hw : w = taylor (fun i => readNat row i) := by
              simpa [beq_iff_eq] using hblk.1.2
            have hread' : read ds (stride * (s + 0)) = fun i => readNat row i := by
              simpa only [Nat.add_zero] using hread
            rw [hw, hread']
        | succ j =>
          have hrest : rest = ds.drop (stride * s + 1) := by
            have h1 : List.drop 1 (row :: rest) = List.drop 1 (ds.drop (stride * s)) := by
              rw [hxs]
            simpa [List.drop_drop] using h1
          have hwt : wt = vs.drop (s + 1) := by
            have h1 : List.drop 1 (w :: wt) = List.drop 1 (vs.drop s) := by
              rw [hws]
            simpa [List.drop_drop] using h1
          have hxs2 : rest.drop (stride - 1) = ds.drop (stride * (s + 1)) := by
            rw [hrest]
            rw [List.drop_drop]
            congr 1
            have h2 : 1 + (stride - 1) = stride := by omega
            rw [show stride * s + 1 + (stride - 1) = stride * s + (1 + (stride - 1)) by omega]
            rw [h2]
            ring
          have hr := taylorBlockAux_sound stride hs n (rest.drop (stride-1)) wt ds vs (s+1)
            hxs2 hwt hblk.2 j (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem taylorBlock_sound (stride : Nat) (hs : 1 ≤ stride)
    (ds : Data) (vs : PackedRows) (s n : Nat)
    (h : taylorBlock stride ds vs s n = true) :
    block (fun k => taylorOK (fun i => read ds (stride * i)) vs k) s n = true := by
  unfold taylorBlock at h
  have hh := taylorBlockAux_sound stride hs n (ds.drop (stride * s)) (vs.drop s) ds vs s rfl rfl h
  unfold block
  apply every_of_forall
  intro j hj
  simpa using hh j hj

end Stage8Universal.D512.Basis.AxisCheck
