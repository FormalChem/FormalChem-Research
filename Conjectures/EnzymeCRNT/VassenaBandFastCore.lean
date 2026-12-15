/-
  VassenaBandFastCore.lean

  100% Mathlib-free kernel checker for the Vassena band positivity certificate.
  Imports nothing (pure `Init`/prelude). Designed so that every check used by
  the shards reduces quickly under `decide +kernel`, and so that Phase 2 can
  prove semantic soundness against `VassenaPolyEngine`.

  Representation.  A 16-variable monomial is stored as two base-16 packed keys,
  each a `Nat < 2^32` holding eight 4-bit nibbles.

    Outer (grading) key, nibbles 0..7, in `VassenaPolyEngine` grading-axis order
      [2, 3, 5, 7, 13, 19, 11, 17]:
        (a, b4, b10, c, e4, f10, e1, f7)

    Inner (rate-sum) key, nibbles 0..7:
        (U, u3, V, v6, X, x9, Y, y12),   U = u2+u3, V = v5+v6, X = x8+x9, Y = y11+y12

  Because every variable and every rate-sum pair has total degree ≤ 4 < 16 in
  the target, nibble addition never carries, so packed key addition is ordinary
  `Nat` addition and packed key subtraction (after `fits8`) is ordinary `Nat`
  subtraction — both accelerated by the Lean kernel's GMP `Nat` support.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaBandFastCore

/-! ## Packed base-16 keys -/

/-- `16 ^ i` for the eight nibble positions (and a fallback). -/
def pw16 : Nat → Nat
  | 0 => 1
  | 1 => 16
  | 2 => 256
  | 3 => 4096
  | 4 => 65536
  | 5 => 1048576
  | 6 => 16777216
  | 7 => 268435456
  | _ => 4294967296

/-- The `i`-th base-16 nibble of a key. -/
def nib (i k : Nat) : Nat := (k / pw16 i) % 16

/-- `all i < count, b[i] ≤ k[i]` on the low `count` nibbles. -/
def nibLe : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, b, k => Nat.ble (b % 16) (k % 16) && nibLe n (b / 16) (k / 16)

/-- `all i < count, k[i] ≤ m` on the low `count` nibbles. -/
def nibMax : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, m, k => Nat.ble (k % 16) m && nibMax n m (k / 16)

/-- A key is in range and every one of its eight nibbles is `≤ m`. -/
def maxNib8 (m k : Nat) : Bool := Nat.blt k 4294967296 && nibMax 8 m k

/-- `b` fits under `k` nibble-by-nibble (so `k - b` is the packed difference).
The `Nat.ble b k` prefix is a cheap early reject. -/
def fits8 (b k : Nat) : Bool := Nat.ble b k && nibLe 8 b k

/-! ## Sparse inner polynomials `Poly8` -/

/-- An inner polynomial: a list of `(inner key, coefficient)`, kept in strictly
increasing key order by the merge operations. -/
abbrev Poly8 := List (Nat × Int)

/-- Fueled ordered merge of two inner polynomials. -/
def addFuel : Nat → Poly8 → Poly8 → Poly8
  | 0, p, q => p ++ q
  | n + 1, p, q =>
    match p, q with
    | [], q => q
    | p, [] => p
    | (a, c) :: as, (b, d) :: bs =>
      if a == b then
        let e := c + d
        if e == 0 then addFuel n as bs else (a, e) :: addFuel n as bs
      else if Nat.blt a b then
        (a, c) :: addFuel n as ((b, d) :: bs)
      else
        (b, d) :: addFuel n ((a, c) :: as) bs

def add8 (p q : Poly8) : Poly8 := addFuel (p.length + q.length) p q

def neg8 (p : Poly8) : Poly8 := p.map fun (k, c) => (k, -c)

def sub8 (p q : Poly8) : Poly8 := add8 p (neg8 q)

def scale8 (c : Int) (p : Poly8) : Poly8 :=
  if c == 0 then [] else p.map fun (k, d) => (k, c * d)

/-- Pair up and merge adjacent polynomials once (one layer of the merge tree). -/
def mergePairs8 : List Poly8 → List Poly8
  | p :: q :: rest => add8 p q :: mergePairs8 rest
  | rest => rest

/-- Balanced tree merge of a list of inner polynomials. -/
def mergeRows8 : Nat → List Poly8 → Poly8
  | 0, rows => rows.flatten
  | n + 1, rows =>
    match rows with
    | [] => []
    | [p] => p
    | p :: q :: rest => mergeRows8 n (add8 p q :: mergePairs8 rest)

/-- Translate every key of `q` by `key` (packed addition = `Nat` add, no carry)
and scale by `c`. -/
def rowMul8 (key : Nat) (c : Int) (q : Poly8) : Poly8 :=
  q.map fun (k, d) => (key + k, c * d)

/-- Product of two inner polynomials, keys added (no carry), rows merged. -/
def mul8 (p q : Poly8) : Poly8 :=
  mergeRows8 32 (p.map fun (k, c) => rowMul8 k c q)

/-- A coefficient is nonnegative iff it is `Int.ofNat _`. -/
def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- Every coefficient is nonnegative. Uses only the integer sign. -/
def allNonneg8 : Poly8 → Bool
  | [] => true
  | (_, c) :: rest => intNonneg c && allNonneg8 rest

/-- Every inner key has all nibbles `≤ m`. -/
def polyBounded8 (m : Nat) (p : Poly8) : Bool :=
  p.all fun (k, _) => maxNib8 m k

/-! ## Outer-graded blocks and the block map -/

/-- Outer-graded blocks: `(outer key, inner polynomial)` pairs. -/
abbrev Blocks8 := List (Nat × Poly8)

/-- A balanced binary search tree on outer keys with inner-polynomial values. -/
inductive BlockMap where
  | empty : BlockMap
  | node : Nat → Poly8 → BlockMap → BlockMap → BlockMap

instance : Inhabited BlockMap := ⟨.empty⟩

def BlockMap.lookup (k : Nat) : BlockMap → Option Poly8
  | .empty => none
  | .node key val l r =>
    if k == key then some val
    else if Nat.blt k key then l.lookup k else r.lookup k

def BlockMap.toList : BlockMap → Blocks8
  | .empty => []
  | .node key val l r => l.toList ++ (key, val) :: r.toList

/-- Strict BST ordering with optional lower/upper key bounds. -/
def BlockMap.bstAux (lo hi : Option Nat) : BlockMap → Bool
  | .empty => true
  | .node key _ l r =>
    (match lo with | none => true | some b => Nat.blt b key)
      && (match hi with | none => true | some b => Nat.blt key b)
      && l.bstAux lo (some key)
      && r.bstAux (some key) hi

/-- The tree is a strictly ordered binary search tree. -/
def BlockMap.bstOrdered (t : BlockMap) : Bool := t.bstAux none none

/-- Every outer key `≤ mOuter` on nibbles and every inner key `≤ mInner`. -/
def blocksBounded8 (mOuter mInner : Nat) : Blocks8 → Bool
  | [] => true
  | (k, p) :: rest => maxNib8 mOuter k && polyBounded8 mInner p && blocksBounded8 mOuter mInner rest

/-! ## Cauchy convolution at one outer grade -/

/-- The inner polynomial of `small * large` at outer grade `k`.  Iterates over
`small` only, skips a block unless it fits under `k`, looks up the complementary
outer grade `k - b` in `large`, forms `v * u`, and merges. -/
def cauchyMapAt8 (k : Nat) (small : Blocks8) (large : BlockMap) : Poly8 :=
  mergeRows8 32 <| small.filterMap fun (b, u) =>
    if fits8 b k then
      match large.lookup (k - b) with
      | some v => some (mul8 v u)
      | none => none
    else none

/-- The inner polynomial of the signed sum of products at outer grade `k`. -/
def cauchySumMapAt8 (k : Nat) (pairs : List (Blocks8 × BlockMap)) : Poly8 :=
  mergeRows8 32 <| pairs.map fun (s, l) => cauchyMapAt8 k s l

/-! ## Rate-sum re-expansion -/

/-- Binomial coefficients (Pascal), used only for small `n ≤ 4`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => choose n r + choose n (r + 1)

/-- Expand one monomial under the substitution at nibble `pos`:
the paired-sum variable at nibble `pos` becomes `(v_pos) + (v_{pos+1})`, i.e.
`U^e · (var_{pos+1})^d  ↦  Σ_{i=0}^e C(e,i) · var_pos^i · var_{pos+1}^{d+e-i}`.
Here nibble `pos` becomes the first component (e.g. `u2`) and nibble `pos+1`
accumulates the second (e.g. `u3`). -/
def expandTerm8 (pos key : Nat) (c : Int) : Poly8 :=
  let sh := pw16 pos
  let sh2 := sh * 16
  let e := (key / sh) % 16
  let d := (key / sh2) % 16
  let base := key - e * sh - d * sh2
  (List.range (e + 1)).map fun i =>
    (base + i * sh + (d + e - i) * sh2, c * (Int.ofNat (choose e i)))

/-- Expand the paired-sum variable at nibble `pos` across a whole polynomial. -/
def expandPair8 (pos : Nat) (p : Poly8) : Poly8 :=
  mergeRows8 32 <| p.map fun (k, c) => expandTerm8 pos k c

/-- Staged nonnegativity check.  Most coefficients are already nonnegative in
the `(U, u3, …)` basis.  Otherwise re-expand the paired sums (U,X then V,Y) back
to the original `(u2, u3, …)` basis, in which the target is manifestly
nonnegative. -/
def coefficientCheck8 (p : Poly8) : Bool :=
  allNonneg8 p ||
    (let p1 := expandPair8 4 (expandPair8 0 p)
     allNonneg8 p1 || allNonneg8 (expandPair8 6 (expandPair8 2 p1)))

/-! ## Outer-key coverage structures -/

/-- Strictly increasing list of outer keys. -/
def increasing : List Nat → Bool
  | x :: y :: t => Nat.blt x y && increasing (y :: t)
  | _ => true

/-- Balanced BST of outer keys for `O(log N)` membership. -/
inductive KeyTree where
  | leaf : KeyTree
  | node : Nat → KeyTree → KeyTree → KeyTree

def KeyTree.mem (k : Nat) : KeyTree → Bool
  | .leaf => false
  | .node key l r =>
    if k == key then true else if Nat.blt k key then l.mem k else r.mem k

/-- Every outer grade `a.1 + b.1` produced by `small * large` is in the tree. -/
def coversMap (t : KeyTree) (small large : Blocks8) : Bool :=
  small.all fun a => large.all fun b => t.mem (a.1 + b.1)

/-! ## Symbolic multigraded polynomials `Graded8`

These mirror `VassenaPolyEngine.Graded` in the packed representation, so Phase 2
can prove the literal factor data equals these exact symbolic formulas.  The
operations use the same balanced-merge convolution as the kernel checker. -/

/-- A constant inner polynomial. -/
def constPoly (c : Int) : Poly8 := if c == 0 then [] else [(0, c)]

/-- Fueled ordered merge of two block lists (values combined with `add8`). -/
def blockAddFuel : Nat → Blocks8 → Blocks8 → Blocks8
  | 0, p, q => p ++ q
  | n + 1, p, q =>
    match p, q with
    | [], q => q
    | p, [] => p
    | (a, u) :: as, (b, v) :: bs =>
      if a == b then
        let w := add8 u v
        if w.isEmpty then blockAddFuel n as bs else (a, w) :: blockAddFuel n as bs
      else if Nat.blt a b then
        (a, u) :: blockAddFuel n as ((b, v) :: bs)
      else
        (b, v) :: blockAddFuel n ((a, u) :: as) bs

def blockAdd (p q : Blocks8) : Blocks8 := blockAddFuel (p.length + q.length) p q

def blockPairs : List Blocks8 → List Blocks8
  | p :: q :: rest => blockAdd p q :: blockPairs rest
  | rest => rest

def blockRows : Nat → List Blocks8 → Blocks8
  | 0, rows => rows.flatten
  | n + 1, rows =>
    match rows with
    | [] => []
    | [p] => p
    | p :: q :: rest => blockRows n (blockAdd p q :: blockPairs rest)

/-- Multigraded sparse integer polynomial. -/
structure Graded8 where
  blocks : Blocks8

namespace Graded8

protected def add (p q : Graded8) : Graded8 := ⟨blockAdd p.blocks q.blocks⟩
protected def neg (p : Graded8) : Graded8 := ⟨p.blocks.map fun (k, u) => (k, neg8 u)⟩
protected def sub (p q : Graded8) : Graded8 := p.add q.neg

protected def mul (p q : Graded8) : Graded8 :=
  ⟨blockRows 32 <| p.blocks.map fun (a, u) => q.blocks.map fun (b, v) => (a + b, mul8 u v)⟩

protected def ofNat (n : Nat) : Graded8 := ⟨if n == 0 then [] else [(0, constPoly (Int.ofNat n))]⟩

protected def pow (p : Graded8) (n : Nat) : Graded8 :=
  n.rec (Graded8.ofNat 1) fun _ acc => p.mul acc

instance : Add Graded8 := ⟨Graded8.add⟩
instance : Sub Graded8 := ⟨Graded8.sub⟩
instance : Neg Graded8 := ⟨Graded8.neg⟩
instance : Mul Graded8 := ⟨Graded8.mul⟩
instance : HPow Graded8 Nat Graded8 := ⟨Graded8.pow⟩
instance (n : Nat) : OfNat Graded8 n := ⟨Graded8.ofNat n⟩

/-- Outer (grading) variable at nibble position `pos`. -/
def gradeVar (pos : Nat) : Graded8 := ⟨[(pw16 pos, constPoly 1)]⟩

/-- Inner (coefficient) variable at nibble position `pos`. -/
def innerVar (pos : Nat) : Graded8 := ⟨[(0, [(pw16 pos, 1)])]⟩

end Graded8

/-- The band basis assignment of the sixteen model primes.  Outer primes map to
grading variables in grading-axis order; the four paired rates become
`u2 = U - u3`, `v5 = V - v6`, `x8 = X - x9`, `y11 = Y - y12`, and the singletons
`u3, v6, x9, y12` map to their inner variables. -/
def r8 : Nat → Graded8
  | 2 => Graded8.gradeVar 0
  | 3 => Graded8.gradeVar 1
  | 5 => Graded8.gradeVar 2
  | 7 => Graded8.gradeVar 3
  | 13 => Graded8.gradeVar 4
  | 19 => Graded8.gradeVar 5
  | 11 => Graded8.gradeVar 6
  | 17 => Graded8.gradeVar 7
  | 23 => Graded8.innerVar 0 - Graded8.innerVar 1
  | 29 => Graded8.innerVar 1
  | 31 => Graded8.innerVar 2 - Graded8.innerVar 3
  | 37 => Graded8.innerVar 3
  | 41 => Graded8.innerVar 4 - Graded8.innerVar 5
  | 43 => Graded8.innerVar 5
  | 47 => Graded8.innerVar 6 - Graded8.innerVar 7
  | 53 => Graded8.innerVar 7
  | _ => 0

/-- The seven coefficient polynomials in the band basis. -/
structure Coefficients8 where
  c1 : Graded8
  c2 : Graded8
  c3 : Graded8
  c4 : Graded8
  P5 : Graded8
  P6 : Graded8
  N6 : Graded8

/-- The seven coefficients, transcribed from `VassenaPolyEngine.coefficients`. -/
def coefficients8 : Coefficients8 :=
  let a := r8 2
  let b := r8 3
  let g := r8 5
  let c := r8 7
  let e := r8 11
  let E := r8 13
  let f := r8 17
  let F := r8 19
  let u := r8 29
  let v := r8 37
  let x := r8 43
  let y := r8 53
  let U := r8 23 + u
  let V := r8 31 + v
  let X := r8 41 + x
  let Y := r8 47 + y
  let l := a + e + U
  let m := c + f + X
  let h₂ := l + V + E
  let j₂ := m + Y + F
  let h₁ := a * u + V * l + E * (a + U)
  let j₁ := c * x + Y * m + F * (c + X)
  let h₀ := (V + E) * (a * u)
  let j₀ := (Y + F) * (c * x)
  let k := a * u + e * u
  let k' := c * x + f * x
  let t := V * l + E * U
  let t' := Y * m + F * X
  { c1 := h₂ + j₂ + b + g
    c2 := h₁ + h₂ * j₂ + j₁ + b * (l + j₂) + g * (m + h₂) + b * v + g * y
    c3 := h₀ + h₁ * j₂ + h₂ * j₁ + j₀ + b * (k + l * j₂ + j₁) +
      g * (k' + m * h₂ + h₁) + b * v * (l + j₂) + g * y * (m + h₂)
    c4 := h₀ * j₂ + h₁ * j₁ + h₂ * j₀ + b * (k * j₂ + l * j₁ + j₀) +
      g * (k' * h₂ + m * h₁ + h₀) + b * v * (a * u + l * j₂ + t') +
      g * y * (c * x + m * h₂ + t)
    P5 := h₀ * j₁ + h₁ * j₀ + b * (k * j₁ + l * j₀) + g * (k' * h₁ + m * h₀) +
      b * v * (a * u * j₂ + l * t') + g * y * (c * x * h₂ + m * t)
    P6 := h₀ * j₀ + b * k * j₀ + g * h₀ * k' + b * v * (a * u * t') +
      g * y * (c * x * t)
    N6 := v * y * (l * b * c * F + m * a * g * E + a * c * E * F) }

/-- The compact band multiplier `W0`, transcribed from
`VassenaPolyEngine.W0Formula` in the band basis. -/
def W0_8 : Graded8 :=
  let u := r8 23 + r8 29
  let l := r8 11 + u
  let m := r8 17 + r8 41 + r8 43
  l ^ 3 * (r8 7 + r8 19 + r8 47 + r8 53 + m) +
    m ^ 3 * (r8 2 + r8 13 + r8 31 + r8 37 + l) +
    2 * r8 11 ^ 2 * m ^ 2 + 2 * r8 17 ^ 2 * u * (l + r8 11) +
    r8 5 * r8 11 ^ 3 + r8 3 * r8 17 ^ 3

/-- `d2 = c1 * c2 - c3`. -/
def deltaTwo8 : Graded8 := coefficients8.c1 * coefficients8.c2 - coefficients8.c3

/-- `l5 = c1 * c4 - P5`, whose square supplies the `-l5^2` band term. -/
def l5_8 : Graded8 := coefficients8.c1 * coefficients8.c4 - coefficients8.P5

/-- `P6 - 6 * N6`, the band remainder factor. -/
def P6m6N6_8 : Graded8 := coefficients8.P6 - 6 * coefficients8.N6

end Conjectures.EnzymeCRNT.VassenaBandFastCore
