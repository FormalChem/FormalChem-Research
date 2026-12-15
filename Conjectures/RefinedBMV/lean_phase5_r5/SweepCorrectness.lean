import AffinePoly

/-! # Coefficient form of the affine Newton recurrence

This exact list implementation supplies the semantics for `PackedSweep`
and checks the two binary certificates directly. The mixed certificates
use `DirectReplay.direct_sound` to transfer the packed integer result to
these lists. The rate labels are the slope and offset in `a*(M+1)+b`. -/

namespace RefinedBMV.Phase5R5

/-! ## Pointwise coefficient arithmetic -/

/-- Pointwise sum of coefficient vectors; the result has the longer length, so
no coefficient is ever dropped. -/
def zipAdd : List ℤ → List ℤ → List ℤ
  | [], d => d
  | c, [] => c
  | c :: cs, d :: ds => (c + d) :: zipAdd cs ds

/-- Pointwise sum of a whole column. -/
def sumCells : List (List ℤ) → List ℤ
  | [] => []
  | c :: cs => cs.foldl zipAdd c

/-! ## Cells and the annihilation step -/

/-- One term of a log-gap column: its two rate indices and its `M`-polynomial
coefficient vector. -/
structure Cell where
  a : ℤ
  b : ℤ
  c : List ℤ

/-- Advance `y` relative to the current head `x`: multiply its polynomial by
the affine factor of the two rate differences. -/
def step (x y : Cell) : Cell :=
  ⟨y.a, y.b, adv (y.a - x.a) (y.b - x.b) y.c 0⟩

/-- The achieved pivot of the current column: the pointwise sum of the
surviving terms. -/
def zsum : List Cell → List ℤ
  | [] => []
  | x :: xs => xs.foldl (fun z y => zipAdd z y.c) x.c

/-- The trace of achieved pivots, one per annihilation step. -/
def trace : Nat → List Cell → List (List ℤ)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => zsum (x :: xs) :: trace k (xs.map (step x))

/-- A sweep succeeds when every coefficient of every achieved pivot is
nonnegative. -/
def sweep (n : Nat) (cells : List Cell) : Bool :=
  (trace n cells).all fun z => z.all fun v => decide (0 ≤ v)

/-! ## Source decoding -/

/-- Read `k` little-endian signed digits of width `width` out of a packed
source word.  The bias `2^(width-1)` makes every digit nonnegative for
transport; subtracting it recovers the exact integer coefficient. -/
def unpack (width : Nat) : Nat → Nat → List ℤ
  | 0, _ => []
  | j + 1, v =>
      ((((v % (2 ^ width) : Nat)) : ℤ) - (((2 ^ (width - 1) : Nat)) : ℤ)) ::
        unpack width j (v / (2 ^ width))

/-- Decode one packed block into its list of cells: rate indices in the low
and middle lanes, coefficient vector in the high field. -/
def decode (width k stride : Nat) (block size : Nat) : List Cell :=
  (List.range size).map fun i =>
    let v := block / (2 ^ (stride * i))
    ⟨((v % 1024 : Nat) : ℤ), (((v / 1024) % 1024 : Nat) : ℤ) - 512,
      unpack width k ((v / 1048576) % (2 ^ (width * k)))⟩

/-! ## Soundness -/

theorem all_coeff_nonneg {z : List ℤ} (h : (z.all fun v => decide (0 ≤ v)) = true) :
    ∀ v ∈ z, (0 : ℤ) ≤ v := by
  intro v hv
  have := List.all_eq_true.mp h v hv
  simpa using this

/-- A successful sweep certifies nonnegativity of every coefficient of every
achieved pivot. -/
theorem sweep_sound {n : Nat} {cells : List Cell} (h : sweep n cells = true) :
    ∀ z ∈ trace n cells, ∀ v ∈ z, (0 : ℤ) ≤ v := by
  intro z hz v hv
  exact all_coeff_nonneg (List.all_eq_true.mp h z hz) v hv

/-- Hence every achieved pivot polynomial is nonnegative on `M ≥ 0`. -/
theorem row_sign {n : Nat} {cells : List Cell} (h : sweep n cells = true) :
    ∀ z ∈ trace n cells, ∀ M : ℝ, 0 ≤ M → 0 ≤ polyVal M z := by
  intro z hz M hM
  exact polyVal_nonneg hM (sweep_sound h z hz)

end RefinedBMV.Phase5R5
