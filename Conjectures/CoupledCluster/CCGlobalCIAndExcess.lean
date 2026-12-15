import Conjectures.CoupledCluster.CCResolventDegree

/-! # Global CCD certificates and excess intersection computations -/

set_option autoImplicit false
set_option maxRecDepth 8192

open scoped BigOperators Matrix
open W4_CoupledCluster.CCResolventDegree

namespace W4_CoupledCluster.CCGlobalCIAndExcess

private def firstPair : Fin 3 → Pair 4 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩]

private def secondPair : Fin 3 → Pair 4 :=
  ![⟨(2, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 2), by decide⟩]

private def embedPair {n : ℕ} (f : Fin 4 ↪o Fin n) (p : Pair 4) : Pair n :=
  ⟨(f p.val.1, f p.val.2), f.strictMono p.property⟩

private def quadOrder {n : ℕ} (q : Quad4 n) := q.val.orderEmbOfFin q.property

def quadFactors {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) (a b : Fin 3)
    (cross : Bool) :
    DoubleExc d v × DoubleExc d v :=
  let h := embedPair H (firstPair a)
  let h' := embedPair H (secondPair a)
  let p := embedPair V (firstPair b)
  let p' := embedPair V (secondPair b)
  if cross then ((h, p'), (h', p)) else ((h, p), (h', p'))

private def signed {S : Type*} [Neg S] (a b : Fin 3) (x : S) : S :=
  if decide (a = 1) ^^ decide (b = 1) then -x else x

private def threeSum {S : Type*} [AddCommGroup S] (f : Fin 3 → S) : S :=
  f 0 + f 1 + f 2

private def quadSumBy {S : Type*} [AddCommGroup S] (f : Fin 3 → Fin 3 → Bool → S) : S :=
  threeSum fun a => threeSum fun b => signed a b (f a b false + f a b true)

/-- Index the eighteen terms by a hole bisection, a particle bisection and
the two assignments of particle pairs to hole pairs. -/
def quadSumOn {S : Type*} [AddCommGroup S] {d v : ℕ} (H : Fin 4 ↪o Fin d)
    (V : Fin 4 ↪o Fin v) (f : DoubleExc d v → DoubleExc d v → S) : S :=
  quadSumBy fun a b c =>
    let e := quadFactors H V a b c
    f e.1 e.2

def quadSum {S : Type*} [AddCommGroup S] {d v : ℕ} (q : QuadExc d v)
    (f : DoubleExc d v → DoubleExc d v → S) : S :=
  quadSumOn (quadOrder q.1) (quadOrder q.2) f

private theorem threeSum_eq {S : Type*} [AddCommGroup S] (f : Fin 3 → S) :
    threeSum f = ∑ i, f i := (Fin.sum_univ_three f).symm

theorem ccdQuad_eq_quadSum (R : Type*) [CommRing R] {d v : ℕ} (q : QuadExc d v) :
    ccdQuad R d v q = quadSum q (fun u w => MvPolynomial.X u * MvPolynomial.X w) := by
  simp only [quadSum, quadSumOn, quadSumBy, threeSum_eq]
  rfl

private theorem map_quadSum {S T : Type*} [AddCommGroup S] [AddCommGroup T] {d v : ℕ}
    (g : S →+ T) (q : QuadExc d v) (f : DoubleExc d v → DoubleExc d v → S) :
    g (quadSum q f) = quadSum q (fun u w => g (f u w)) := by
  simp [quadSum, quadSumOn, quadSumBy, threeSum, signed]

private theorem eval_ccdQuad {R : Type*} [CommRing R] {d v : ℕ}
    (t : DoubleExc d v → R) (q : QuadExc d v) :
    MvPolynomial.eval t (ccdQuad R d v q) = quadSum q (fun u w => t u * t w) := by
  rw [ccdQuad_eq_quadSum]
  exact (map_quadSum (MvPolynomial.eval t).toAddMonoidHom q
    (fun u w => MvPolynomial.X u * MvPolynomial.X w)).trans
      (congrArg (quadSum q) (funext fun _ => funext fun _ => by simp))

private def quadOf {n : ℕ} (f : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.univ.map f.toEmbedding, by simp⟩

private theorem quadOrder_quadOf {n : ℕ} (f : Fin 4 ↪o Fin n) :
    quadOrder (quadOf f) = f :=
  (Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm

private def pairIndex {n : ℕ} (p : Pair n) : ℕ :=
  p.val.1.val * (2*n - 1 - p.val.1.val) / 2 + (p.val.2.val - p.val.1.val - 1)

/-- Lexicographic, hole-major coordinate numbering. -/
def excIndex {d v : ℕ} (p : DoubleExc d v) : ℕ :=
  pairIndex p.1 * v.choose 2 + pairIndex p.2

private def quad8 : (Fin 4 ↪o Fin 4) × (Fin 4 ↪o Fin 4) :=
  (RelEmbedding.refl _, RelEmbedding.refl _)

private def quad9 (i : Fin 5) : (Fin 4 ↪o Fin 4) × (Fin 4 ↪o Fin 5) :=
  (RelEmbedding.refl _, Fin.succAboveOrderEmb (Fin.rev i))

def z48Weight (i : ℕ) : ℤ := if i = 0 ∨ i = 35 then 1 else 0

def z49Weight (i : ℕ) : ℤ :=
  match i with
  | 0 | 17 | 43 | 55 => 5
  | 5 | 50 => 3
  | 9 | 51 => 4
  | 8 | 58 => 2
  | _ => 0

def z49Leading : Fin 5 → ℕ × ℕ :=
  ![(5, 51), (0, 58), (9, 50), (17, 43), (8, 55)]

private def numberedFactors {d v : ℕ} (q : (Fin 4 ↪o Fin d) × (Fin 4 ↪o Fin v))
    (a b : Fin 3) (c : Bool) :=
  let p := quadFactors q.1 q.2 a b c
  (excIndex p.1, excIndex p.2)

def WeightCertificate {d v r : ℕ} (q : Fin r → (Fin 4 ↪o Fin d) × (Fin 4 ↪o Fin v)) (w : ℕ → ℤ)
    (leading : Fin r → ℕ × ℕ) (gap : ℤ) : Prop :=
  (∀ i, ∃ a b c, numberedFactors (q i) a b c = leading i) ∧
  (∀ (i : Fin r) (a b : Fin 3) (c : Bool),
    let p := numberedFactors (q i) a b c
    p = leading i ∨ gap ≤ w (leading i).1 + w (leading i).2 - (w p.1 + w p.2)) ∧
  (∀ (i j : Fin r), i = j ∨
    (leading i).1 ≠ (leading j).1 ∧ (leading i).1 ≠ (leading j).2 ∧
    (leading i).2 ≠ (leading j).1 ∧ (leading i).2 ≠ (leading j).2) ∧
  (∀ i, (leading i).1 ≠ (leading i).2)

private instance {d v r : ℕ} (q : Fin r → (Fin 4 ↪o Fin d) × (Fin 4 ↪o Fin v)) (w : ℕ → ℤ)
    (leading : Fin r → ℕ × ℕ) (gap : ℤ) : Decidable (WeightCertificate q w leading gap) := by
  unfold WeightCertificate
  infer_instance

theorem z48_weight_certificate :
    WeightCertificate (fun _ : Fin 1 => quad8) z48Weight (fun _ => (0, 35)) 1 := by
  decide +kernel

theorem z49_weight_certificate : WeightCertificate quad9 z49Weight z49Leading 2 := by
  decide +kernel

theorem z49_weight_min_gap :
    ∃ (i : Fin 5) (a b : Fin 3) (c : Bool),
      let p := numberedFactors (quad9 i) a b c
      z49Weight (z49Leading i).1 + z49Weight (z49Leading i).2 -
        (z49Weight p.1 + z49Weight p.2) = 2 := by decide +kernel

section Monomial
open MvPolynomial

private noncomputable def exponent {σ : Type*} (u w : σ) : σ →₀ ℕ :=
  Finsupp.single u 1 + Finsupp.single w 1

private theorem X_mul_X_eq {R σ : Type*} [CommRing R] (u w : σ) :
    (X u * X w : MvPolynomial σ R) = monomial (exponent u w) 1 := by
  simp [X, exponent]

/-- Disjoint supports give injective multiplication modulo every preceding
monomial ideal. This holds with arbitrary coefficients, including zero divisors. -/
theorem disjoint_quadratic_monomials_regular {R σ : Type*} [CommRing R] {r : ℕ}
    (u w : Fin r → σ)
    (h : ∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ w j ∧ w i ≠ u j ∧ w i ≠ w j) :
    IsRegularSeq (fun i => (X (u i) * X (w i) : MvPolynomial σ R)) := by
  classical
  intro i p hp
  simp only [X_mul_X_eq] at hp ⊢
  let s := Set.range (fun j : {j : Fin r // j < i} => exponent (u j) (w j))
  have hs : (fun t => monomial t (1 : R)) '' s =
      Set.range (fun j : {j : Fin r // j < i} => (monomial (exponent (u j) (w j))) 1) := by
    exact (Set.range_comp _ _).symm
  rw [← hs, mem_ideal_span_monomial_image] at hp ⊢
  intro m hm
  have hm' : m + exponent (u i) (w i) ∈ (p * monomial (exponent (u i) (w i)) 1).support := by
    simpa [mem_support_iff] using hm
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hp _ hm'
  refine ⟨_, ⟨j, rfl⟩, fun x => ?_⟩
  have hd := h i j (ne_of_gt j.property)
  have hx := hj x
  by_cases hu : x = u i
  · subst x
    simp [exponent, hd.1, hd.2.1]
  by_cases hw : x = w i
  · subst x
    simp [exponent, hd.2.2.1, hd.2.2.2]
  simpa [exponent, Finsupp.single_apply, hu, hw] using hx

theorem z49_initial_monomials_regular (R : Type*) [CommRing R] :
    IsRegularSeq (fun i : Fin 5 => (X (z49Leading i).1 * X (z49Leading i).2 : MvPolynomial ℕ R)) := by
  apply disjoint_quadratic_monomials_regular
  intro i j h
  exact (z49_weight_certificate.2.2.1 i j).resolve_left h

theorem z48_initial_monomials_regular (R : Type*) [CommRing R] :
    IsRegularSeq (fun _ : Fin 1 => (X 0 * X 35 : MvPolynomial ℕ R)) := by
  apply disjoint_quadratic_monomials_regular
  intro i j h
  exact (h (Subsingleton.elim i j)).elim

end Monomial

theorem dual_cokernel_ci_margin {B F I₁ c dim : ℕ} (hB : I₁ + 1 < B)
    (hc : 1 ≤ c) (hd : dim + (c - 1) ≤ I₁) : dim + (F + c) < B + F := by
  omega

theorem matrix_det_ne_zero_of_zmod_right_inv {p k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin k) (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) (ZMod p))
    (h : M.map (Int.cast : ℤ → ZMod p) * B = 1) :
    (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  intro hq
  rw [← Int.cast_det] at hq
  have hz : M.det = 0 := by exact_mod_cast hq
  have hm := congrArg Matrix.det h
  rw [Matrix.det_mul, ← Int.cast_det, hz, Int.cast_zero, zero_mul,
    Matrix.det_one] at hm
  exact zero_ne_one hm

theorem matrix_rank_ge_of_zmod_inv {p k : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ)
    (rows : Fin k → ι) (cols : Fin k → κ) (B : Matrix (Fin k) (Fin k) (ZMod p))
    (h : (M.submatrix rows cols).map (Int.cast : ℤ → ZMod p) * B = 1) :
    k ≤ (M.map (Int.cast : ℤ → ℚ)).rank := by
  classical
  have hm := matrix_det_ne_zero_of_zmod_right_inv _ _ h
  have hr := Matrix.rank_of_det_ne_zero hm
  have hb := Matrix.rank_submatrix_le (M.map (Int.cast : ℤ → ℚ)) rows cols
  rw [Fintype.card_fin] at hr
  exact hr ▸ hb

section Certificates

private instance : Fact (Nat.Prime 10007) := ⟨by norm_num⟩

private def packBase : ℕ := 1099511627776

private def packedDigit (z j : ℕ) : ℕ := z / packBase^j % packBase

/-- An inverse over the certificate field, with rows encoded in the given radix.
A sparse copy of the pivot rows is checked entry by entry against the source. -/
structure MinorCertificate (m n k : ℕ) where
  rows : Vector (Fin m) k
  cols : Vector (Fin n) k
  sparse : Fin k → List (ℕ × ℤ)
  inverseRows : Vector ℕ k
  radix : ℕ := 16384

private def MinorCertificate.inverseEntry {m n k : ℕ} (C : MinorCertificate m n k)
    (i j : Fin k) : ℕ :=
  C.inverseRows[i.val] / C.radix^j.val % C.radix

def MinorCertificate.inverse {m n k : ℕ} (C : MinorCertificate m n k) :
    Matrix (Fin k) (Fin k) (ZMod 10007) :=
  Matrix.of fun i j => C.inverseEntry i j

def MinorCertificate.minor {m n k : ℕ} (C : MinorCertificate m n k)
    (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  M.submatrix (fun i => C.rows[i.val]) (fun j => C.cols[j.val])

private def rowAction {k : ℕ} (r : List (ℕ × ℤ)) (v : Fin k → ℤ) : ℤ :=
  (r.map fun p => if h : p.1 < k then p.2 * v ⟨p.1, h⟩ else 0).sum

private def rowEntry {k : ℕ} (r : List (ℕ × ℤ)) (j : Fin k) : ℤ :=
  (r.map fun p => if p.1 = j.val then p.2 else 0).sum

private theorem rowAction_eq_sum {k : ℕ} (r : List (ℕ × ℤ)) (v : Fin k → ℤ) :
    (∑ j, rowEntry r j * v j) = rowAction r v := by
  induction r with
  | nil => simp [rowEntry, rowAction]
  | cons p r ih =>
    have hp (j : Fin k) :
        (if p.1 = j.val then p.2 else 0) * v j =
          if h : p.1 < k then if (⟨p.1,h⟩ : Fin k) = j then p.2 * v j else 0 else 0 := by
      by_cases h : p.1 < k
      · simp [h, Fin.ext_iff]
      · have hj : p.1 ≠ j.val := fun hh => h (hh ▸ j.isLt)
        simp [h, hj]
    simp only [rowEntry, rowAction, List.map_cons, List.sum_cons, add_mul,
      Finset.sum_add_distrib, hp]
    rw [show (∑ j, (List.map (fun p => if p.1 = j.val then p.2 else 0) r).sum * v j) =
      (List.map (fun p => if h : p.1 < k then p.2 * v ⟨p.1,h⟩ else 0) r).sum from ih]
    split <;> simp_all


private def matchesMinor {m n k : ℕ} (C : MinorCertificate m n k)
    (M : Matrix (Fin m) (Fin n) ℤ) (i j : Fin k) : Prop :=
  C.minor M i j = rowEntry (C.sparse i) j

private instance {m n k : ℕ} (C : MinorCertificate m n k)
    (M : Matrix (Fin m) (Fin n) ℤ) (i j : Fin k) : Decidable (matchesMinor C M i j) :=
  Int.decEq _ _

private def checksInverse {m n k : ℕ} (C : MinorCertificate m n k) (i j : Fin k) : Prop :=
  rowAction (C.sparse i) (fun l => C.inverseEntry l j) % 10007 =
    if i = j then 1 else 0

private instance {m n k : ℕ} (C : MinorCertificate m n k)
    (i j : Fin k) : Decidable (checksInverse C i j) :=
  Int.decEq _ _

private def allEntries {m n : ℕ} (check : Fin m → Fin n → Bool) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all (check i)

private theorem allEntries_sound {m n : ℕ} (P : Fin m → Fin n → Prop)
    [∀ i j, Decidable (P i j)] (h : allEntries (fun i j => decide (P i j)) = true) :
    ∀ i j, P i j := by
  simpa [allEntries, List.all_eq_true] using h

private theorem inverse_sound {m n k : ℕ} (C : MinorCertificate m n k)
    (M : Matrix (Fin m) (Fin n) ℤ)
    (hM : ∀ i j, matchesMinor C M i j) (hB : ∀ i j, checksInverse C i j) :
    (C.minor M).map (Int.cast : ℤ → ZMod 10007) * C.inverse = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have he : ((rowAction (C.sparse i) (fun l => C.inverseEntry l j) : ℤ) :
      ZMod 10007) = if i = j then 1 else 0 := by
    let a := rowAction (C.sparse i) (fun l => C.inverseEntry l j)
    have hm : a % ((10007 : ℕ) : ℤ) = if i = j then 1 else 0 := hB i j
    have hcast := congrArg (Int.castRingHom (ZMod 10007)) hm
    change ((a % ((10007 : ℕ) : ℤ) : ℤ) : ZMod 10007) =
      ((if i = j then 1 else 0 : ℤ) : ZMod 10007) at hcast
    simpa only [ZMod.intCast_mod, apply_ite (fun z : ℤ => (z : ZMod 10007)),
      Int.cast_zero, Int.cast_one] using hcast
  have hs := congrArg (Int.castRingHom (ZMod 10007))
    (rowAction_eq_sum (C.sparse i) (fun l => C.inverseEntry l j))
  simp only [map_sum, map_mul, Int.coe_castRingHom, Int.cast_natCast] at hs
  change (∑ l, ((C.minor M i l : ℤ) : ZMod 10007) * (C.inverseEntry l j : ZMod 10007)) = _
  have hentry (l : Fin k) : C.minor M i l = rowEntry (C.sparse i) l := hM i l
  simp_rw [hentry]
  exact hs.trans he

private def pack {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  Nat.ofDigits packBase (List.ofFn v)

private theorem pack_succ {n : ℕ} (v : Fin (n+1) → ℕ) :
    pack v = v 0 + packBase * pack (v ∘ Fin.succ) := by
  rw [pack, List.ofFn_succ, Nat.ofDigits_cons]
  rfl

private theorem pack_add {n : ℕ} (v w : Fin n → ℕ) :
    pack (fun i => v i + w i) = pack v + pack w := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack_succ, Function.comp_def]
    rw [ih]
    ring

private theorem pack_mul {n : ℕ} (a : ℕ) (v : Fin n → ℕ) :
    pack (fun i => a * v i) = a * pack v := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack_succ, Function.comp_def]
    rw [ih]
    ring

private theorem packedDigit_pack {n : ℕ} (v : Fin n → ℕ) (hv : ∀ j, v j < packBase)
    (j : Fin n) : packedDigit (pack v) j.val = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [packedDigit, pack_succ, Nat.mod_eq_of_lt (hv 0)]
    · rw [packedDigit, Fin.val_succ, pack_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (show 0 < packBase by decide), Nat.div_eq_of_lt (hv 0), zero_add]
      exact ih (v ∘ Fin.succ) (fun j => hv j.succ) j

private def residue (x : ℤ) : ℕ := (x % 10007).toNat

private def natRowAction {k : ℕ} (r : List (ℕ × ℤ)) (v : Fin k → ℕ) : ℕ :=
  (r.map fun p => if h : p.1 < k then residue p.2 * v ⟨p.1,h⟩ else 0).sum

private theorem pack_natRowAction {k n : ℕ} (r : List (ℕ × ℤ)) (v : Fin k → Fin n → ℕ) :
    pack (fun j => natRowAction r (fun i => v i j)) =
      natRowAction r (fun i => pack (v i)) := by
  induction r with
  | nil =>
    simp only [natRowAction, List.map_nil, List.sum_nil]
    simp [pack]
  | cons x xs ih =>
    simp only [natRowAction, List.map_cons, List.sum_cons]
    rw [pack_add]
    have h : pack (fun j => if h : x.1 < k then residue x.2 * v ⟨x.1,h⟩ j else 0) =
        if h : x.1 < k then residue x.2 * pack (v ⟨x.1,h⟩) else 0 := by
      by_cases hx : x.1 < k
      · simp only [dite_eq_left hx, pack_mul]
      · simp [hx, pack]
    rw [h]
    exact congrArg (_ + ·) ih

private theorem natRowAction_bound {k : ℕ} (r : List (ℕ × ℤ)) (v : Fin k → ℕ)
    (hr : r.length ≤ 100) (hv : ∀ j, v j < 10007) : natRowAction r v < packBase := by
  have h : ∀ r, natRowAction r v ≤ r.length * 10007^2 := by
    intro r
    induction r with
    | nil => simp [natRowAction]
    | cons x xs ih =>
      have hx : residue x.2 ≤ 10007 := by
        have hmod := Int.emod_lt_of_pos x.2 (by decide : (0 : ℤ) < 10007)
        unfold residue
        omega
      have hh : (if hl : x.1 < k then residue x.2 * v ⟨x.1,hl⟩ else 0) ≤ 10007^2 := by
        split
        · rename_i hl
          simpa [pow_two] using Nat.mul_le_mul hx (le_of_lt (hv ⟨x.1, hl⟩))
        · exact Nat.zero_le _
      simp only [natRowAction, List.map_cons, List.sum_cons, List.length_cons]
      simpa [natRowAction, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hh ih
  exact ((h r).trans (Nat.mul_le_mul_right _ hr)).trans_lt (by decide)

private theorem natRowAction_cast {k : ℕ} (r : List (ℕ × ℤ)) (v : Fin k → ℕ) :
    ((natRowAction r v : ℕ) : ZMod 10007) = (rowAction r (fun j => v j) : ZMod 10007) := by
  induction r with
  | nil => simp [natRowAction, rowAction]
  | cons x xs ih =>
    simp only [natRowAction, rowAction, List.map_cons, List.sum_cons, Nat.cast_add, Int.cast_add]
    refine congrArg₂ (· + ·) ?_ ih
    by_cases h : x.1 < k
    · simp only [dite_eq_left h, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      have hr : ((residue x.2 : ℕ) : ℤ) = x.2 % 10007 := by
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      have hcast : (residue x.2 : ZMod 10007) = (x.2 : ZMod 10007) := by
        rw [← Int.cast_natCast (R := ZMod 10007) (residue x.2), hr]
        exact ZMod.intCast_mod x.2 10007
      rw [hcast]
    · simp [h]

private theorem pack_digits {n : ℕ} (z : ℕ) (hz : z < packBase^n) :
    pack (fun j : Fin n => packedDigit z j.val) = z := by
  induction n generalizing z with
  | zero =>
    have h : z = 0 := by simpa using hz
    simp [pack, h]
  | succ n ih =>
    rw [pack_succ, show packedDigit z (0 : Fin (n+1)).val = z % packBase by simp [packedDigit]]
    change z % packBase + packBase * pack (fun j : Fin n => packedDigit z (j.val+1)) = z
    have hd (j : Fin n) : packedDigit z (j.val+1) = packedDigit (z / packBase) j.val := by
      simp [packedDigit, pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hd]
    rw [ih (z / packBase) (Nat.div_lt_of_lt_mul (by simpa [pow_succ', mul_comm] using hz))]
    exact Nat.mod_add_div z packBase

private theorem pack_diagonal {n : ℕ} (i : Fin n) :
    pack (fun j => if i = j then 1 else 0) = packBase^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [pack_succ]
      change 1 + packBase * pack (fun j : Fin n => if (0 : Fin (n+1)) = j.succ then 1 else 0) = 1
      have hz : (fun j : Fin n => if (0 : Fin (n+1)) = j.succ then 1 else 0) = fun _ => (0 : ℕ) := by
        funext j
        have h : (0 : Fin (n+1)) ≠ j.succ := fun he => Fin.succ_ne_zero j he.symm
        simp [h]
      rw [hz]
      simp [pack]
    · simp only [pack_succ, Function.comp_def, Fin.succ_ne_zero, ite_false, zero_add,
        Fin.succ_inj, Fin.val_succ]
      rw [ih, pow_succ']

private def radixDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, z => z % packBase :: radixDigits k (z / packBase)

private theorem radixDigits_length (k z : ℕ) : (radixDigits k z).length = k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [radixDigits, ih]

private theorem radixDigits_getD {k j : ℕ} (hj : j < k) (z : ℕ) :
    (radixDigits k z).getD j 0 = packedDigit z j := by
  induction k generalizing j z with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [radixDigits, packedDigit]
    | succ j =>
      rw [radixDigits, List.getD_cons_succ, ih (by omega : j < k)]
      simp [packedDigit, Nat.div_div_eq_div_mul, pow_succ']

private def ValidEncoding (k limit z : ℕ) : Prop :=
  z < packBase^k ∧ (radixDigits k z).all (fun d => decide (d < limit)) = true

private instance (k limit z : ℕ) : Decidable (ValidEncoding k limit z) := by
  unfold ValidEncoding
  infer_instance

private theorem packedDigit_bound {k limit z : ℕ} (j : Fin k)
    (h : (radixDigits k z).all (fun d => decide (d < limit)) = true) :
    packedDigit z j.val < limit := by
  have hj : j.val < (radixDigits k z).length := (radixDigits_length k z).symm ▸ j.isLt
  rw [← radixDigits_getD j.isLt z, List.getD_eq_getElem _ _ hj]
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hj))

private theorem packed_inverse_sound {m n k : ℕ} (C : MinorCertificate m n k)
    (quotient : Vector ℕ k) (hradix : C.radix = packBase)
    (ha : ∀ i : Fin k, ValidEncoding k 10007 C.inverseRows[i.val])
    (hlen : ∀ i : Fin k, (C.sparse i).length ≤ 100)
    (hq : ∀ i : Fin k, ValidEncoding k 1000000 quotient[i.val])
    (hmul : ∀ i : Fin k, natRowAction (C.sparse i) (fun j => C.inverseRows[j.val]) =
      packBase ^ i.val + 10007 * quotient[i.val]) :
    ∀ i j, checksInverse C i j := by
  intro i j
  have hentry (l j : Fin k) :
      C.inverseEntry l j = packedDigit C.inverseRows[l.val] j.val := by
    unfold MinorCertificate.inverseEntry packedDigit
    rw [hradix]
  let expect (j : Fin k) := (if i = j then 1 else 0) + 10007 * packedDigit quotient[i.val] j.val
  have he : pack expect = packBase ^ i.val + 10007 * quotient[i.val] := by
    unfold expect
    rw [pack_add, pack_diagonal, pack_mul, pack_digits _ (hq i).1]
  have hrows : (fun l => pack (C.inverseEntry l)) = (fun l => C.inverseRows[l.val]) := by
    funext l
    have hf : C.inverseEntry l = fun j => packedDigit C.inverseRows[l.val] j.val :=
      funext (hentry l)
    rw [hf, pack_digits _ (ha l).1]
  have hp : pack (fun j => natRowAction (C.sparse i) (fun l => C.inverseEntry l j)) =
      pack expect := by
    rw [pack_natRowAction, hrows, hmul i, he]
  have hv : ∀ j, natRowAction (C.sparse i) (fun l => C.inverseEntry l j) < packBase :=
    fun j => natRowAction_bound _ _ (hlen i) (fun l => by
      rw [hentry]
      exact packedDigit_bound j (ha l).2)
  have heBound (j : Fin k) : expect j < packBase := by
    have hj := packedDigit_bound j (hq i).2
    unfold expect packBase
    split <;> omega
  have hj := congrArg (fun x => packedDigit x j.val) hp
  change packedDigit _ j.val = packedDigit _ j.val at hj
  rw [packedDigit_pack _ hv j, packedDigit_pack _ heBound j] at hj
  have hmod : natRowAction (C.sparse i) (fun l => C.inverseEntry l j) % 10007 =
      if i = j then 1 else 0 := by
    rw [hj]
    dsimp only [expect]
    rw [Nat.add_mul_mod_self_left]
    split <;> decide
  have hz := natRowAction_cast (C.sparse i) (fun l => C.inverseEntry l j)
  have hf := (ZMod.intCast_eq_intCast_iff
    ((natRowAction (C.sparse i) (fun l => C.inverseEntry l j) : ℕ) : ℤ)
    (rowAction (C.sparse i) (fun l => C.inverseEntry l j)) 10007).mp (by simpa using hz)
  change ((natRowAction (C.sparse i) (fun l => C.inverseEntry l j) : ℕ) : ℤ) % 10007 =
    rowAction (C.sparse i) (fun l => C.inverseEntry l j) % 10007 at hf
  unfold checksInverse
  rw [← hf]
  exact_mod_cast hmod

private def lexSubsets : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    (lexSubsets n k).map (fun l => 0 :: l.map Nat.succ) ++
      (lexSubsets n (k + 1)).map (List.map Nat.succ)

/-- The small exterior bases reused by the orbit certificates. -/
private def exteriorBasis (n k : ℕ) : List (List ℕ) :=
  match n, k with
  | 4, 2 => [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
  | 4, 3 => [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
  | 5, 2 => [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]
  | 5, 3 => [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4], [0, 3, 4], [1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]
  | 6, 2 => [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5], [3, 4], [3, 5], [4, 5]]
  | 6, 4 => [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 4, 5], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 4, 5], [0, 3, 4, 5], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5]]
  | 7, 2 => [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [2, 3], [2, 4], [2, 5], [2, 6], [3, 4], [3, 5], [3, 6], [4, 5], [4, 6], [5, 6]]
  | 7, 5 => [[0, 1, 2, 3, 4], [0, 1, 2, 3, 5], [0, 1, 2, 3, 6], [0, 1, 2, 4, 5], [0, 1, 2, 4, 6], [0, 1, 2, 5, 6], [0, 1, 3, 4, 5], [0, 1, 3, 4, 6], [0, 1, 3, 5, 6], [0, 1, 4, 5, 6], [0, 2, 3, 4, 5], [0, 2, 3, 4, 6], [0, 2, 3, 5, 6], [0, 2, 4, 5, 6], [0, 3, 4, 5, 6], [1, 2, 3, 4, 5], [1, 2, 3, 4, 6], [1, 2, 3, 5, 6], [1, 2, 4, 5, 6], [1, 3, 4, 5, 6], [2, 3, 4, 5, 6]]
  | _, _ => lexSubsets n k

private theorem exteriorBasis_checked :
    ∀ (n : Fin 8) (k : Fin 6), exteriorBasis n k = lexSubsets n k := by decide +kernel

private def exteriorMask (a : List ℕ) : ℕ := (a.map (fun i => 1 <<< i)).foldl (· ||| ·) 0

private def exteriorMasks (n k : ℕ) : Array ℕ :=
  match n, k with
  | 4, 2 => #[3, 5, 9, 6, 10, 12]
  | 4, 3 => #[7, 11, 13, 14]
  | 5, 2 => #[3, 5, 9, 17, 6, 10, 18, 12, 20, 24]
  | 5, 3 => #[7, 11, 19, 13, 21, 25, 14, 22, 26, 28]
  | 6, 2 => #[3, 5, 9, 17, 33, 6, 10, 18, 34, 12, 20, 36, 24, 40, 48]
  | 6, 4 => #[15, 23, 39, 27, 43, 51, 29, 45, 53, 57, 30, 46, 54, 58, 60]
  | 7, 2 => #[3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]
  | 7, 5 => #[31, 47, 79, 55, 87, 103, 59, 91, 107, 115, 61, 93, 109, 117, 121, 62, 94, 110, 118, 122, 124]
  | _, _ => ((exteriorBasis n k).map exteriorMask).toArray

private theorem exteriorMasks_checked :
    ∀ (n : Fin 8) (k : Fin 6),
      (exteriorMasks n k).toList = (lexSubsets n k).map exteriorMask := by decide +kernel

/-- Moving a single exterior factor past an increasing pair is odd exactly
when one of the two indices precedes the single index. -/
private def onePreceding (pair lower : ℕ) : Bool :=
  let found := pair &&& lower
  found != 0 && found != pair

private def wedgePair (a : List ℕ) (source target : ℕ) : ℤ :=
  let m := exteriorMask a
  if (m &&& source) == 0 && (m ||| source) == target then
    if a.foldl (fun odd i => odd ^^ onePreceding source ((1 <<< i) - 1)) false then -1 else 1
  else 0

def wedgeMatrix (n p : ℕ) (α : List (List ℕ)) :
    Matrix (Fin (n.choose (p + 2))) (Fin (n.choose 2)) ℤ :=
  let targets := exteriorMasks n (p + 2)
  let sources := exteriorMasks n 2
  Matrix.of fun i j => (α.map (fun a => wedgePair a sources[j.val]! targets[i.val]!)).sum

/-- The two target triples must each add the same diagonal index to their
source pair. That index must occur among the first r diagonal entries. -/
def z510WedgeMatrix (r : ℕ) : Matrix (Fin 40) (Fin 60) ℤ :=
  let h2 := exteriorMasks 4 2
  let v2 := exteriorMasks 5 2
  let h3 := exteriorMasks 4 3
  let v3 := exteriorMasks 5 3
  Matrix.of fun i j =>
    let h := h2[j.val / 10]!
    let v := v2[j.val % 10]!
    let H := h3[i.val / 10]!
    let V := v3[i.val % 10]!
    let added := H ^^^ h
    if (h &&& H) == h && (v &&& V) == v && (V ^^^ v) == added && added < (1 <<< r) then
      if onePreceding h (added - 1) ^^ onePreceding v (added - 1) then -1 else 1
    else 0

private def z410Orbit1 : Matrix (Fin 15) (Fin 15) ℤ :=
  wedgeMatrix 6 2 [[0, 1]]

private def z410Orbit1Minor : MinorCertificate 15 15 6 where
  rows := #v[0, 1, 2, 3, 4, 5]
  cols := #v[9, 10, 11, 12, 13, 14]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 6 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424]


private theorem z410Orbit1Inv :
    (z410Orbit1Minor.minor z410Orbit1).map (Int.cast : ℤ → ZMod 10007) *
      z410Orbit1Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z410Orbit2 : Matrix (Fin 15) (Fin 15) ℤ :=
  wedgeMatrix 6 2 [[0, 1], [2, 3]]

private def z410Orbit2Minor : MinorCertificate 15 15 10 where
  rows := #v[0, 6, 7, 10, 11, 1, 2, 3, 4, 5]
  cols := #v[0, 3, 4, 7, 8, 10, 11, 12, 13, 14]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 10 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    85070591730234615865843651857942052864]


private theorem z410Orbit2Inv :
    (z410Orbit2Minor.minor z410Orbit2).map (Int.cast : ℤ → ZMod 10007) *
      z410Orbit2Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z410Orbit3 : Matrix (Fin 15) (Fin 15) ℤ :=
  wedgeMatrix 6 2 [[0, 1], [2, 3], [4, 5]]

private def z410Orbit3Minor : MinorCertificate 15 15 15 where
  rows := #v[0, 8, 9, 6, 7, 12, 13, 10, 11, 5, 1, 2, 3, 4, 14]
  cols := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 15 from #v[
    [(0, 1), (9, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(0, 1), (14, 1)],
    [(10, 1)],
    [(11, 1)],
    [(12, 1)],
    [(13, 1)],
    [(9, 1), (14, 1)]])[i.val]
  inverseRows := #v[
    502469439714233021783952964989945375293954030252354176720835468,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    502569873341999208676174252550124967721995802095813743330988940,
    1393796574908163946345982392040522594123776,
    22835963083295358096932575511191922182123945984,
    374144419156711147060143317175368453031918731001856,
    6129982163463555433433388108601236734474956488734408704,
    502569873341999208676174337620716697956611667939465601273041803]


private theorem z410Orbit3Inv :
    (z410Orbit3Minor.minor z410Orbit3).map (Int.cast : ℤ → ZMod 10007) *
      z410Orbit3Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


def z410OrbitMatrix : Fin 3 → Matrix (Fin 15) (Fin 15) ℤ :=
  ![z410Orbit1, z410Orbit2, z410Orbit3]

def z410OrbitRankLower : Fin 3 → ℕ := ![6, 10, 15]
def z410OrbitProjectiveDim : Fin 3 → ℕ := ![8, 13, 14]

theorem z410_all_orbits_rank_lower (i : Fin 3) :
    z410OrbitRankLower i ≤ (z410OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank := by
  fin_cases i
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z410Orbit1Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z410Orbit2Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z410Orbit3Inv

theorem z410_all_orbits_ci_margin (i : Fin 3) :
    z410OrbitProjectiveDim i +
      3 * (15 - (z410OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank) + 1 < 45 := by
  have hr := z410_all_orbits_rank_lower i
  have h : ∀ i, z410OrbitProjectiveDim i +
      3 * (15 - z410OrbitRankLower i) + 1 < 45 := by decide +kernel
  have hi := h i
  omega


private def z411Orbit1 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2]]

private def z411Orbit1Minor : MinorCertificate 21 21 6 where
  rows := #v[0, 1, 2, 3, 4, 5]
  cols := #v[15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 6 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424]


private theorem z411Orbit1Inv :
    (z411Orbit1Minor.minor z411Orbit1).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit1Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit2 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2], [0, 3, 4]]

private def z411Orbit2Minor : MinorCertificate 21 21 10 where
  rows := #v[0, 6, 7, 10, 11, 1, 2, 3, 4, 5]
  cols := #v[6, 9, 10, 13, 14, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 10 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    85070591730234615865843651857942052864]


private theorem z411Orbit2Inv :
    (z411Orbit2Minor.minor z411Orbit2).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit2Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit3 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2], [0, 3, 4], [0, 5, 6]]

private def z411Orbit3Minor : MinorCertificate 21 21 15 where
  rows := #v[0, 8, 9, 6, 7, 12, 13, 10, 11, 5, 1, 2, 3, 4, 14]
  cols := #v[6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 15 from #v[
    [(0, 1), (9, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(0, 1), (14, 1)],
    [(10, 1)],
    [(11, 1)],
    [(12, 1)],
    [(13, 1)],
    [(9, 1), (14, 1)]])[i.val]
  inverseRows := #v[
    502469439714233021783952964989945375293954030252354176720835468,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    502569873341999208676174252550124967721995802095813743330988940,
    1393796574908163946345982392040522594123776,
    22835963083295358096932575511191922182123945984,
    374144419156711147060143317175368453031918731001856,
    6129982163463555433433388108601236734474956488734408704,
    502569873341999208676174337620716697956611667939465601273041803]


private theorem z411Orbit3Inv :
    (z411Orbit3Minor.minor z411Orbit3).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit3Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit4 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 3], [0, 2, 4], [1, 2, 5]]

private def z411Orbit4Minor : MinorCertificate 21 21 12 where
  rows := #v[1, 3, 5, 0, 4, 2, 15, 10, 11, 6, 7, 8]
  cols := #v[2, 3, 5, 7, 10, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 12 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, -1)],
    [(3, -1)],
    [(4, 1)],
    [(5, -1)],
    [(6, 1)],
    [(7, -1)],
    [(8, -1)],
    [(9, 1)],
    [(10, 1)],
    [(11, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    2685965172736,
    44006853390106624,
    72057594037927936,
    11812999756898417502060544,
    19342813113834066795298816,
    3171027976470915847844003068248064,
    51954122366499485251076146270176280576,
    85070591730234615865843651857942052864,
    1393796574908163946345982392040522594123776,
    22835963083295358096932575511191922182123945984]


private theorem z411Orbit4Inv :
    (z411Orbit4Minor.minor z411Orbit4).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit4Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit5 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2], [3, 4, 5]]

private def z411Orbit5Minor : MinorCertificate 21 21 12 where
  rows := #v[6, 10, 14, 15, 19, 20, 0, 1, 2, 3, 4, 5]
  cols := #v[0, 1, 5, 6, 10, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 12 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, -1)],
    [(3, 1)],
    [(4, -1)],
    [(5, -1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, 1)],
    [(10, 1)],
    [(11, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    2685965172736,
    4398046511104,
    721008285943506927616,
    11812999756898417502060544,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    85070591730234615865843651857942052864,
    1393796574908163946345982392040522594123776,
    22835963083295358096932575511191922182123945984]


private theorem z411Orbit5Inv :
    (z411Orbit5Minor.minor z411Orbit5).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit5Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit6 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 3], [0, 2, 4], [1, 2, 5], [0, 5, 6]]

private def z411Orbit6Minor : MinorCertificate 21 21 15 where
  rows := #v[1, 3, 5, 0, 9, 4, 12, 8, 2, 14, 10, 11, 6, 7, 13]
  cols := #v[2, 3, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 15 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, -1)],
    [(3, -1), (7, -1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(3, 1), (14, 1)],
    [(8, -1)],
    [(9, 1)],
    [(10, -1)],
    [(11, -1)],
    [(12, 1)],
    [(13, 1)],
    [(7, 1), (14, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    2685965172736,
    502469439714233021783527271750513112177046863621732837093277696,
    72057594037927936,
    1180591620717411303424,
    19342813113834066795298816,
    502569873341999208675748644381284117927054444251493887469682688,
    51954122366499485251076146270176280576,
    85070591730234615865843651857942052864,
    13946328528531088447137899814757469076802502656,
    228496646611453353117907350564986373354332203515904,
    374144419156711147060143317175368453031918731001856,
    6129982163463555433433388108601236734474956488734408704,
    502569873341999208675748644381284434839704501308848659691995136]


private theorem z411Orbit6Inv :
    (z411Orbit6Minor.minor z411Orbit6).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit6Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit7 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2], [3, 4, 5], [0, 3, 6]]

private def z411Orbit7Minor : MinorCertificate 21 21 16 where
  rows := #v[6, 10, 14, 2, 7, 8, 19, 11, 12, 20, 0, 1, 15, 3, 4, 5]
  cols := #v[0, 1, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 16 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, -1), (13, 1)],
    [(3, 1), (12, 1)],
    [(4, -1)],
    [(5, -1)],
    [(6, -1)],
    [(7, -1)],
    [(8, -1)],
    [(9, -1)],
    [(10, 1)],
    [(11, 1)],
    [(3, 1)],
    [(13, 1)],
    [(14, 1)],
    [(15, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    6129982163463555433433388108601236734474959174699581440,
    374144419156711147060143317175368453031918731001856,
    721008285943506927616,
    11812999756898417502060544,
    193544188017023672353759952896,
    3171027976470915847844003068248064,
    51954122366499485251076146270176280576,
    851216340852727566353631580490568180957184,
    1393796574908163946345982392040522594123776,
    22835963083295358096932575511191922182123945984,
    3743689058082051737483794031656736741037383220451082240,
    6129982163463555433433388108601236734474956488734408704,
    100433627766186892221372630771322662657637687111424552206336,
    1645504557321206042154969182557350504982735865633579863348609024]


private theorem z411Orbit7Inv :
    (z411Orbit7Minor.minor z411Orbit7).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit7Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit8 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2], [3, 4, 5], [0, 3, 6], [1, 4, 6]]

private def z411Orbit8Minor : MinorCertificate 21 21 18 where
  rows := #v[6, 4, 7, 9, 14, 2, 8, 19, 16, 11, 12, 20, 0, 1, 15, 3, 10, 5]
  cols := #v[0, 1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 18 from #v[
    [(0, 1)],
    [(1, -1), (16, 1)],
    [(2, -1)],
    [(3, 1)],
    [(4, -1), (15, 1)],
    [(5, 1), (14, 1)],
    [(6, -1)],
    [(7, -1), (13, -1)],
    [(8, 1)],
    [(9, -1)],
    [(10, -1)],
    [(11, -1)],
    [(12, 1)],
    [(13, 1)],
    [(5, 1)],
    [(15, 1)],
    [(1, 1)],
    [(17, 1)]])[i.val]
  inverseRows := #v[
    1,
    26959946667150639794667015087019630673637144422540572481103610249216,
    2685965172736,
    4398046511104,
    1645504557321206042154969182557350504982736586641865806855536640,
    100433627766186892221372630771322662657637687111424552206336,
    193544188017023672353759952896,
    61336601527616335666934484585691951236072262470279561740288,
    5192296858534827628530496329220096,
    851216340852727566353631580490568180957184,
    13946328528531088447137899814757469076802502656,
    228496646611453353117907350564986373354332203515904,
    374144419156711147060143317175368453031918731001856,
    6129982163463555433433388108601236734474956488734408704,
    1004938879428466043567054543497854562552323877828534786787901440,
    1645504557321206042154969182557350504982735865633579863348609024,
    26959946667150639794667015087019630673637144422540572481103610265600,
    441711766194596082395824375185729628956870974218904739530401550323154944]


private theorem z411Orbit8Inv :
    (z411Orbit8Minor.minor z411Orbit8).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit8Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z411Orbit9 : Matrix (Fin 21) (Fin 21) ℤ :=
  wedgeMatrix 7 3 [[0, 1, 2], [3, 4, 5], [0, 3, 6], [1, 4, 6], [2, 5, 6]]

private def z411Orbit9Minor : MinorCertificate 21 21 21 where
  rows := #v[5, 4, 7, 13, 9, 14, 2, 17, 12, 8, 19, 16, 11, 18, 20, 0, 1, 15, 3, 10, 6]
  cols := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 21 from #v[
    [(0, 1), (20, 1)],
    [(1, -1), (19, 1)],
    [(2, -1), (8, -1)],
    [(3, -1)],
    [(4, 1)],
    [(5, -1), (18, 1)],
    [(6, 1), (17, 1)],
    [(7, -1)],
    [(2, -1), (13, -1)],
    [(9, -1)],
    [(10, -1), (16, -1)],
    [(11, 1)],
    [(12, -1)],
    [(8, -1), (13, -1)],
    [(14, -1), (15, 1)],
    [(15, 1)],
    [(16, 1)],
    [(6, 1)],
    [(18, 1)],
    [(1, 1)],
    [(0, 1)]])[i.val]
  inverseRows := #v[
    1942668892225729070919461906823518906642406839052139521251812409738904285205208498176,
    118571099379011784113736688648896417641748464297615937576404566024103044751294464,
    30674430745971631388926651156623838361938220344105051881472,
    44006853390106624,
    72057594037927936,
    7237005577332262213973186563042994240829374041602547065465855898912072663040,
    441711766194596082395824375185729628956870974218904739530401550323154944,
    3171027976470915847844003068248064,
    30668300763808167833493222960812095660031373918112646692864,
    851216340852727566353631580490568180957184,
    269761226351509301785438166907046953051501714229840783003391800956157952,
    22835963083295358096932575511191922182123945984,
    3743689058082051737483794031656736741037378822404571136,
    30668300763808167833493217768515237125203745387616585908224,
    2650443436749672085722023726055205067535058562870493932725207040,
    1645504557321206042154969182557350504982735865633579863348609024,
    26959946667150639794667015087019630673637144422540572481103610249216,
    4419767932543128400452618698108410667342450968034380166554311746600283668480,
    7237005577332262213973186563042994240829374041602535252466099000494570602496,
    118571099379011784113736688648896417641748464297615937576404566024103044751310848,
    19438344935610645083620135839676130179863922831555708049645634971847476277763316232749057]


private theorem z411Orbit9Inv :
    (z411Orbit9Minor.minor z411Orbit9).map (Int.cast : ℤ → ZMod 10007) *
      z411Orbit9Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


def z411OrbitMatrix : Fin 9 → Matrix (Fin 21) (Fin 21) ℤ :=
  ![z411Orbit1, z411Orbit2, z411Orbit3, z411Orbit4, z411Orbit5, z411Orbit6, z411Orbit7, z411Orbit8, z411Orbit9]

def z411OrbitRankLower : Fin 9 → ℕ := ![6, 10, 15, 12, 12, 15, 16, 18, 21]
def z411OrbitProjectiveDim : Fin 9 → ℕ := ![12, 19, 20, 24, 25, 27, 30, 33, 34]

theorem z411_all_orbits_rank_lower (i : Fin 9) :
    z411OrbitRankLower i ≤ (z411OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank := by
  fin_cases i
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit1Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit2Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit3Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit4Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit5Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit6Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit7Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit8Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z411Orbit9Inv

theorem z411_all_orbits_ci_margin (i : Fin 9) :
    z411OrbitProjectiveDim i +
      3 * (21 - (z411OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank) + 1 < 63 := by
  have hr := z411_all_orbits_rank_lower i
  have h : ∀ i, z411OrbitProjectiveDim i +
      3 * (21 - z411OrbitRankLower i) + 1 < 63 := by decide +kernel
  have hi := h i
  omega


private def z510Orbit1Minor : MinorCertificate 40 60 18 where
  rows := #v[0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25]
  cols := #v[34, 35, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 54, 55, 56, 57, 58, 59]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 18 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, 1)],
    [(10, 1)],
    [(11, 1)],
    [(12, 1)],
    [(13, 1)],
    [(14, 1)],
    [(15, 1)],
    [(16, 1)],
    [(17, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    268435456,
    4398046511104,
    72057594037927936,
    1180591620717411303424,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    85070591730234615865843651857942052864,
    1393796574908163946345982392040522594123776,
    22835963083295358096932575511191922182123945984,
    374144419156711147060143317175368453031918731001856,
    6129982163463555433433388108601236734474956488734408704,
    100433627766186892221372630771322662657637687111424552206336,
    1645504557321206042154969182557350504982735865633579863348609024,
    26959946667150639794667015087019630673637144422540572481103610249216,
    441711766194596082395824375185729628956870974218904739530401550323154944]


private theorem z510Orbit1Inv :
    (z510Orbit1Minor.minor (z510WedgeMatrix 1)).map (Int.cast : ℤ → ZMod 10007) *
      z510Orbit1Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z510Orbit2Minor : MinorCertificate 40 60 27 where
  rows := #v[0, 1, 2, 6, 7, 8, 10, 11, 12, 16, 17, 18, 3, 4, 5, 13, 14, 15, 30, 31, 32, 20, 21, 22, 23, 24, 25]
  cols := #v[11, 12, 13, 17, 18, 19, 21, 22, 23, 27, 28, 29, 37, 38, 39, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 27 from #v[
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, -1)],
    [(4, -1)],
    [(5, -1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, -1)],
    [(10, -1)],
    [(11, -1)],
    [(12, 1)],
    [(13, 1)],
    [(14, 1)],
    [(15, 1)],
    [(16, 1)],
    [(17, 1)],
    [(18, -1)],
    [(19, -1)],
    [(20, -1)],
    [(21, 1)],
    [(22, 1)],
    [(23, 1)],
    [(24, 1)],
    [(25, 1)],
    [(26, 1)]])[i.val]
  inverseRows := #v[
    1,
    16384,
    268435456,
    44006853390106624,
    721008285943506927616,
    11812999756898417502060544,
    19342813113834066795298816,
    316912650057057350374175801344,
    5192296858534827628530496329220096,
    851216340852727566353631580490568180957184,
    13946328528531088447137899814757469076802502656,
    228496646611453353117907350564986373354332203515904,
    374144419156711147060143317175368453031918731001856,
    6129982163463555433433388108601236734474956488734408704,
    100433627766186892221372630771322662657637687111424552206336,
    1645504557321206042154969182557350504982735865633579863348609024,
    26959946667150639794667015087019630673637144422540572481103610249216,
    441711766194596082395824375185729628956870974218904739530401550323154944,
    72413477806786615713015704749808200373738716660274967736175786598948673448574976,
    1186422420386391911842049306620857554923335133761945071389504087637175065781452406784,
    19438344935610645083620135839676130179863922831555708049645634971847476277763316232749056,
    31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584,
    521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256,
    8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304,
    139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736,
    2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
    37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959616]


private theorem z510Orbit2Inv :
    (z510Orbit2Minor.minor (z510WedgeMatrix 2)).map (Int.cast : ℤ → ZMod 10007) *
      z510Orbit2Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z510Orbit3Minor : MinorCertificate 40 60 34 where
  rows := #v[0, 3, 4, 6, 7, 9, 1, 2, 8, 20, 10, 11, 12, 26, 27, 16, 17, 18, 5, 30, 33, 34, 23, 24, 13, 14, 15, 31, 32, 21, 22, 36, 37, 25]
  cols := #v[0, 2, 3, 5, 6, 9, 12, 13, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 39, 40, 42, 43, 45, 46, 47, 48, 49, 52, 53, 55, 56, 57, 58, 59]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 34 from #v[
    [(0, 1)],
    [(1, -1)],
    [(2, -1)],
    [(3, -1)],
    [(4, -1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, -1)],
    [(9, -1)],
    [(10, 1)],
    [(11, 1), (22, 1)],
    [(12, 1), (23, 1)],
    [(13, 1)],
    [(14, 1)],
    [(15, -1)],
    [(16, -1)],
    [(17, -1)],
    [(18, 1)],
    [(19, -1)],
    [(20, 1)],
    [(21, 1)],
    [(11, 1), (31, 1)],
    [(12, 1), (32, 1)],
    [(24, 1)],
    [(25, 1)],
    [(26, 1)],
    [(27, -1)],
    [(28, -1)],
    [(29, 1)],
    [(30, 1)],
    [(22, 1), (31, 1)],
    [(23, 1), (32, 1)],
    [(33, 1)]])[i.val]
  inverseRows := #v[
    1,
    163938304,
    2685965172736,
    44006853390106624,
    721008285943506927616,
    1180591620717411303424,
    19342813113834066795298816,
    316912650057057350374175801344,
    51954122366499485251076146270176280576,
    851216340852727566353631580490568180957184,
    1393796574908163946345982392040522594123776,
    221946663674982987879532898612285564295289406984231273913422498838588141696607516120745654738627886102450769213044466137066952051392512,
    3636374137650921273418267010863686685414021644029645191797514220971428113557217544122296807237679285902553402786520533189704942410014916608,
    6129982163463555433433388108601236734474956488734408704,
    100433627766186892221372630771322662657637687111424552206336,
    16464918600555987657802621640668849152857255071529600112666181894144,
    269761226351509301785438152960718424520413267091940968245922724153655296,
    4419767932543128400452618698108410667342450968034360823741197912533488369664,
    7237005577332262213973186563042994240829374041602535252466099000494570602496,
    1186422420386391911842049306620857554923335133761945071389504087637175065781452406784,
    1942668892225729070919461906823518906642406839052139521251812409738904285205208498176,
    31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584,
    221991026390088920917286153239231853634543868496227345350187141789781742836723176954805515849445389483745292750807109180019432688189440,
    3637100976375216880308816334671574689948366741442188826217466131083784074636872531227533571677313261301682876429223676805438385163295784960,
    139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736,
    2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
    37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959616,
    6160257406267549359344751175656828120837935486566832177492040996920042063212517021528299189787163529717361244859531264,
    100929657344287528703504403261961471931808735011910978396029599693537969163673878880719653925472887270889246635778560229376,
    165263992197562149737978827008192759957101170741070304821162198818601447809077836456297302609928821211897803006255839576064,
    2707685248164858261307045101702230179137145581421695874189921465443966120903931272499975005961073806735733604454495675614232576,
    221991026390088920917286153239231853634544389977437286978625226511877975637532406130714271493162469040342230539844337402294033513971712,
    3637100976375216880308816334671574689948375285390332509857795711170608752845330942045622624143973892756967105164809623999185445092912529408,
    11908525658859223294760121268437066290850060053501019099651935423375594096449911575776314174894302258147533153997065059263030913083222523904]


private theorem z510Orbit3Inv :
    (z510Orbit3Minor.minor (z510WedgeMatrix 3)).map (Int.cast : ℤ → ZMod 10007) *
      z510Orbit3Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


private def z510Orbit4Minor : MinorCertificate 40 60 40 where
  rows := #v[0, 13, 3, 4, 16, 6, 7, 19, 9, 21, 11, 1, 2, 26, 28, 18, 8, 20, 10, 23, 12, 27, 17, 29, 31, 33, 35, 36, 25, 15, 5, 30, 34, 24, 14, 39, 32, 22, 37, 38]
  cols := #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 33, 34, 36, 38, 39, 40, 43, 46, 48, 49, 53, 56, 58, 59]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 40 from #v[
    [(0, 1), (10, 1), (27, 1)],
    [(1, 1)],
    [(2, -1)],
    [(3, -1), (29, 1)],
    [(4, 1)],
    [(5, -1)],
    [(6, -1), (15, -1)],
    [(7, -1)],
    [(8, 1)],
    [(9, 1)],
    [(0, 1), (19, 1)],
    [(11, 1)],
    [(12, 1), (28, 1)],
    [(13, 1)],
    [(14, -1)],
    [(6, -1), (23, -1)],
    [(16, -1)],
    [(17, -1)],
    [(18, 1)],
    [(10, 1), (19, 1)],
    [(20, 1), (33, 1)],
    [(21, 1)],
    [(22, -1)],
    [(15, -1), (23, -1)],
    [(24, 1)],
    [(25, 1)],
    [(26, -1)],
    [(27, 1)],
    [(12, -1), (39, 1)],
    [(3, -1), (35, 1)],
    [(30, 1)],
    [(31, -1)],
    [(32, 1)],
    [(20, 1), (38, 1)],
    [(34, 1)],
    [(29, -1), (35, -1)],
    [(36, -1)],
    [(37, 1)],
    [(33, 1), (38, 1)],
    [(28, -1), (39, 1)]])[i.val]
  inverseRows := #v[
    3080128703133774679672375587828414653630177936479372009770673808888798500248383452577137677160921473216988574151349132,
    16384,
    2685965172736,
    15992942589164450952808582910046689056727517323046990605762701028839029662313589315275457517496733328490132666529411827844120974783951256682058718642176,
    72057594037927936,
    11812999756898417502060544,
    42753916510992936209218754470689763358347033997484590744570805156594126556624931022571501642093428736,
    3171027976470915847844003068248064,
    5192296858534827628530496329220096,
    85070591730234615865843651857942052864,
    3080128703133774679672375587828414653748749035858383793884410497537694917888738120299845450790980056849051096308519820,
    22835963083295358096932575511191922182123945984,
    1152643308948180720618697456253985444955338976305583719272396225681653526619403151483420122681065625475938856771449951031372948786034421872858078009394118171691233312768,
    6129982163463555433433388108601236734474956488734408704,
    1004938879428466043567054543497854562552322697236914069376598016,
    42745372562849252568889174383865085151534127736716370175645986172720188182704544326004989657094291456,
    269761226351509301785438152960718424520413267091940968245922724153655296,
    4419767932543128400452618698108410667342450968034360823741197912533488369664,
    7237005577332262213973186563042994240829374041602535252466099000494570602496,
    3080744359480593343410067447829979397714453406784484816488597189622136257292811560790556962647558616047979222464992139,
    70337705356561285947563103243499954178132900530778786940354039106060917274895172572514520747935034964660224301925962937014296396678314074555228188263074104982110208,
    31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584,
    5217940986675934151475729294905404897147134143237467679709496662077424457070578453010194980929536,
    42745372562849252568889174383865085149888623179395164133491016990162837677741151273485243860540981248,
    139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736,
    2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
    375992273331759604452194285623585700734737273350026378020754455378420536084748353364764354845407930280600661917696,
    615656346818663737691860001564743965704370926101022604186692084441339402679643915803347910232576806887603562348544,
    1152412964561900108963897556682391922684164847813136748054367743983014143969538408069593888211190345418399775583937001666316143808728902616875251311820904372067368960000,
    15992942589164450952808582910046689056727517323046990605762701028839029662313589315275457517496733328490132666529411827844120974783951256686456765153280,
    2707685248164858261307045101702230179137145581421695874189921465443966120903931272499975005961073806735733604454495675614232576,
    443893327349965975759065797224571128585359830019366730418493098938078412894449439746207742519648329895079943310076866235531446770991104,
    726838724295606890549323807888004534353641360687318060281490199180639288113397923326191050713763565560762521606266177933534601628614656,
    70351764462169233436259374267810814012218573574152211992766188117165275766315671320173844374485013173677242028457517795509298274976583497176697076842101225396633600,
    195109284394749514461349826862072894109287383916560696928697309976585733676235351257519131441468248197489183195087913930965498479955517831643136,
    15992942589164450952808582910211953048925079472784969432770893788796130833054659620096619716315334776299210502985709130454049795995849059688314558218240,
    524056742761740728821631617703311313873275525003310500537117014866718636269202777538592008701007951943228354582085857128291645903970067886265683952948740096,
    858099707516326214372737599885174152158679412517913176174307932398192897924707006515319955082681819372162038923935107254640248499964580476571753536389382144,
    70351764462169233436259386176336472871441868334273480429832478967225329267334769029440375524350038704126910981252786047404717370370216242429346600968729103410659328,
    1152643308948180720618697456253985444955338976305593806185982502668331870053668788248554223094318864630285851534561437936146452071950943925019328547798164668456751857664]


private theorem z510Orbit4Inv :
    (z510Orbit4Minor.minor (z510WedgeMatrix 4)).map (Int.cast : ℤ → ZMod 10007) *
      z510Orbit4Minor.inverse = 1 := by
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel


def z510OrbitMatrix : Fin 4 → Matrix (Fin 40) (Fin 60) ℤ :=
  ![(z510WedgeMatrix 1), (z510WedgeMatrix 2), (z510WedgeMatrix 3), (z510WedgeMatrix 4)]

def z510OrbitRankLower : Fin 4 → ℕ := ![18, 27, 34, 40]
def z510OrbitProjectiveDim : Fin 4 → ℕ := ![7, 13, 17, 19]

theorem z510_all_orbits_rank_lower (i : Fin 4) :
    z510OrbitRankLower i ≤ (z510OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank := by
  fin_cases i
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z510Orbit1Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z510Orbit2Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z510Orbit3Inv
  · exact matrix_rank_ge_of_zmod_inv _ _ _ _ z510Orbit4Inv

theorem z510_all_orbits_ci_margin (i : Fin 4) :
    z510OrbitProjectiveDim i +
      1 * (60 - (z510OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank) + 1 < 55 := by
  have hr := z510_all_orbits_rank_lower i
  have h : ∀ i, z510OrbitProjectiveDim i +
      1 * (60 - z510OrbitRankLower i) + 1 < 55 := by decide +kernel
  have hi := h i
  omega


private def signedRowMatches {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (rows : Fin k → Fin m) (select : Fin m → Fin k × ℤ) (i : Fin m) (j : Fin n) : Prop :=
  if i = rows (select i).1 ∧ (select i).2 = 1 then True
  else if (select i).2 = 0 then M i j = 0
  else M i j = (select i).2 * M (rows (select i).1) j

private instance {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (rows : Fin k → Fin m) (select : Fin m → Fin k × ℤ) (i : Fin m) (j : Fin n) :
    Decidable (signedRowMatches M rows select i j) := by
  unfold signedRowMatches
  infer_instance

private theorem rank_le_signed_rows {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (rows : Fin k → Fin m) (select : Fin m → Fin k × ℤ)
    (hs : ∀ i j, signedRowMatches M rows select i j) :
    (M.map (Int.cast : ℤ → ℚ)).rank ≤ k := by
  let A : Matrix (Fin m) (Fin k) ℚ := Matrix.of fun i j =>
    if j = (select i).1 then ((select i).2 : ℚ) else 0
  let B : Matrix (Fin k) (Fin n) ℚ := (M.map (Int.cast : ℤ → ℚ)).submatrix rows id
  have he : M.map (Int.cast : ℤ → ℚ) = A * B := by
    ext i j
    have hi : M i j = (select i).2 * M (rows (select i).1) j := by
      have hh := hs i j
      unfold signedRowMatches at hh
      split at hh
      · rename_i hp
        rw [hp.2, one_mul, ← hp.1]
      · split at hh
        · rename_i hz
          simpa [hz] using hh
        · exact hh
    simp [A, B, Matrix.mul_apply, ite_mul, hi]
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

private theorem z410Orbit1_upper : (z410Orbit1.map (Int.cast : ℤ → ℚ)).rank ≤ 6 := by
  apply rank_le_signed_rows z410Orbit1 (fun i => z410Orbit1Minor.rows[i.val])
    (![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 15 → Fin 6 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z410Orbit2_upper : (z410Orbit2.map (Int.cast : ℤ → ℚ)).rank ≤ 10 := by
  apply rank_le_signed_rows z410Orbit2 (fun i => z410Orbit2Minor.rows[i.val])
    (![(0, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (1, 1), (2, 1), (0, 0), (0, 0), (3, 1), (4, 1), (0, 0), (0, 0), (9, 1)] : Fin 15 → Fin 10 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z410Orbit3_upper : (z410Orbit3.map (Int.cast : ℤ → ℚ)).rank ≤ 15 := by
  simpa using Matrix.rank_le_card_width (z410Orbit3.map (Int.cast : ℤ → ℚ))

theorem z410_all_orbits_rank (i : Fin 3) :
    (z410OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank = z410OrbitRankLower i := by
  apply le_antisymm _ (z410_all_orbits_rank_lower i)
  fin_cases i
  · exact z410Orbit1_upper
  · exact z410Orbit2_upper
  · exact z410Orbit3_upper

private theorem z411Orbit1_upper : (z411Orbit1.map (Int.cast : ℤ → ℚ)).rank ≤ 6 := by
  apply rank_le_signed_rows z411Orbit1 (fun i => z411Orbit1Minor.rows[i.val])
    (![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 21 → Fin 6 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit2_upper : (z411Orbit2.map (Int.cast : ℤ → ℚ)).rank ≤ 10 := by
  apply rank_le_signed_rows z411Orbit2 (fun i => z411Orbit2Minor.rows[i.val])
    (![(0, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (1, 1), (2, 1), (0, 0), (0, 0), (3, 1), (4, 1), (0, 0), (0, 0), (9, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 21 → Fin 10 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit3_upper : (z411Orbit3.map (Int.cast : ℤ → ℚ)).rank ≤ 15 := by
  apply rank_le_signed_rows z411Orbit3 (fun i => z411Orbit3Minor.rows[i.val])
    (![(0, 1), (10, 1), (11, 1), (12, 1), (13, 1), (9, 1), (3, 1), (4, 1), (1, 1), (2, 1), (7, 1), (8, 1), (5, 1), (6, 1), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 21 → Fin 15 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit4_upper : (z411Orbit4.map (Int.cast : ℤ → ℚ)).rank ≤ 12 := by
  apply rank_le_signed_rows z411Orbit4 (fun i => z411Orbit4Minor.rows[i.val])
    (![(3, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (9, 1), (10, 1), (11, 1), (0, 0), (7, 1), (8, 1), (0, 0), (11, 1), (0, 0), (6, 1), (0, 0), (8, 1), (10, -1), (0, 0), (0, 0)] : Fin 21 → Fin 12 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit5_upper : (z411Orbit5.map (Int.cast : ℤ → ℚ)).rank ≤ 12 := by
  apply rank_le_signed_rows z411Orbit5 (fun i => z411Orbit5Minor.rows[i.val])
    (![(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (0, 1), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (2, 1), (3, 1), (0, 0), (0, 0), (0, 0), (4, 1), (5, 1)] : Fin 21 → Fin 12 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit6_upper : (z411Orbit6.map (Int.cast : ℤ → ℚ)).rank ≤ 15 := by
  apply rank_le_signed_rows z411Orbit6 (fun i => z411Orbit6Minor.rows[i.val])
    (![(3, 1), (0, 1), (8, 1), (1, 1), (5, 1), (2, 1), (12, 1), (13, 1), (7, 1), (4, 1), (10, 1), (11, 1), (6, 1), (14, 1), (9, 1), (9, 1), (0, 0), (11, 1), (13, -1), (0, 0), (0, 0)] : Fin 21 → Fin 15 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit7_upper : (z411Orbit7.map (Int.cast : ℤ → ℚ)).rank ≤ 16 := by
  apply rank_le_signed_rows z411Orbit7 (fun i => z411Orbit7Minor.rows[i.val])
    (![(10, 1), (11, 1), (3, 1), (13, 1), (14, 1), (15, 1), (0, 1), (4, 1), (5, 1), (0, 0), (1, 1), (7, 1), (8, 1), (0, 0), (2, 1), (12, 1), (0, 0), (0, 0), (0, 0), (6, 1), (9, 1)] : Fin 21 → Fin 16 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit8_upper : (z411Orbit8.map (Int.cast : ℤ → ℚ)).rank ≤ 18 := by
  apply rank_le_signed_rows z411Orbit8 (fun i => z411Orbit8Minor.rows[i.val])
    (![(12, 1), (13, 1), (5, 1), (15, 1), (1, 1), (17, 1), (0, 1), (2, 1), (6, 1), (3, 1), (16, 1), (9, 1), (10, 1), (0, 0), (4, 1), (14, 1), (8, 1), (0, 0), (10, 1), (7, 1), (11, 1)] : Fin 21 → Fin 18 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z411Orbit9_upper : (z411Orbit9.map (Int.cast : ℤ → ℚ)).rank ≤ 21 := by
  simpa using Matrix.rank_le_card_width (z411Orbit9.map (Int.cast : ℤ → ℚ))

theorem z411_all_orbits_rank (i : Fin 9) :
    (z411OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank = z411OrbitRankLower i := by
  apply le_antisymm _ (z411_all_orbits_rank_lower i)
  fin_cases i
  · exact z411Orbit1_upper
  · exact z411Orbit2_upper
  · exact z411Orbit3_upper
  · exact z411Orbit4_upper
  · exact z411Orbit5_upper
  · exact z411Orbit6_upper
  · exact z411Orbit7_upper
  · exact z411Orbit8_upper
  · exact z411Orbit9_upper

private theorem z510Orbit1_upper : ((z510WedgeMatrix 1).map (Int.cast : ℤ → ℚ)).rank ≤ 18 := by
  apply rank_le_signed_rows (z510WedgeMatrix 1) (fun i => z510Orbit1Minor.rows[i.val])
    (![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 40 → Fin 18 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z510Orbit2_upper : ((z510WedgeMatrix 2).map (Int.cast : ℤ → ℚ)).rank ≤ 27 := by
  apply rank_le_signed_rows (z510WedgeMatrix 2) (fun i => z510Orbit2Minor.rows[i.val])
    (![(0, 1), (1, 1), (2, 1), (12, 1), (13, 1), (14, 1), (3, 1), (4, 1), (5, 1), (0, 0), (6, 1), (7, 1), (8, 1), (15, 1), (16, 1), (17, 1), (9, 1), (10, 1), (11, 1), (0, 0), (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (19, 1), (20, 1), (0, 0), (0, 0), (0, 0), (24, 1), (25, 1), (26, 1), (0, 0)] : Fin 40 → Fin 27 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z510Orbit3_upper : ((z510WedgeMatrix 3).map (Int.cast : ℤ → ℚ)).rank ≤ 34 := by
  apply rank_le_signed_rows (z510WedgeMatrix 3) (fun i => z510Orbit3Minor.rows[i.val])
    (![(0, 1), (6, 1), (7, 1), (1, 1), (2, 1), (18, 1), (3, 1), (4, 1), (8, 1), (5, 1), (10, 1), (11, 1), (12, 1), (24, 1), (25, 1), (26, 1), (15, 1), (16, 1), (17, 1), (0, 0), (9, 1), (29, 1), (30, 1), (22, 1), (23, 1), (33, 1), (13, 1), (14, 1), (0, 0), (17, 1), (19, 1), (27, 1), (28, 1), (20, 1), (21, 1), (0, 0), (31, 1), (32, 1), (33, 1), (26, -1)] : Fin 40 → Fin 34 × ℤ)
  apply allEntries_sound
  decide +kernel

private theorem z510Orbit4_upper : ((z510WedgeMatrix 4).map (Int.cast : ℤ → ℚ)).rank ≤ 40 := by
  simpa using Matrix.rank_le_card_height ((z510WedgeMatrix 4).map (Int.cast : ℤ → ℚ))

theorem z510_all_orbits_rank (i : Fin 4) :
    (z510OrbitMatrix i |>.map (Int.cast : ℤ → ℚ)).rank = z510OrbitRankLower i := by
  apply le_antisymm _ (z510_all_orbits_rank_lower i)
  fin_cases i
  · exact z510Orbit1_upper
  · exact z510Orbit2_upper
  · exact z510Orbit3_upper
  · exact z510Orbit4_upper

section Witnesses

private def ordered4 {n : ℕ} (f : Fin 4 → Fin n) (h : ∀ i j, i < j → f i < f j) :
    Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono f h

private def holeQuad5 (i : Fin 5) : Fin 4 ↪o Fin 5 :=
  Fin.succAboveOrderEmb (Fin.rev i)

private def particleQuad6 (i : Fin 15) : Fin 4 ↪o Fin 6 :=
  ![
    ordered4 ![0, 1, 2, 3] (by decide),
    ordered4 ![0, 1, 2, 4] (by decide),
    ordered4 ![0, 1, 2, 5] (by decide),
    ordered4 ![0, 1, 3, 4] (by decide),
    ordered4 ![0, 1, 3, 5] (by decide),
    ordered4 ![0, 1, 4, 5] (by decide),
    ordered4 ![0, 2, 3, 4] (by decide),
    ordered4 ![0, 2, 3, 5] (by decide),
    ordered4 ![0, 2, 4, 5] (by decide),
    ordered4 ![0, 3, 4, 5] (by decide),
    ordered4 ![1, 2, 3, 4] (by decide),
    ordered4 ![1, 2, 3, 5] (by decide),
    ordered4 ![1, 2, 4, 5] (by decide),
    ordered4 ![1, 3, 4, 5] (by decide),
    ordered4 ![2, 3, 4, 5] (by decide)] i

private def z511Row (i : Fin 75) : QuadExc 5 6 :=
  (quadOf (holeQuad5 (i.divNat (m := 5) (n := 15))),
    quadOf (particleQuad6 (i.modNat (m := 5) (n := 15))))

private def pair5 : Fin 10 → Pair 5 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩]

private def pair6 : Fin 15 → Pair 6 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(0, 5), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(1, 5), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(2, 5), by decide⟩, ⟨(3, 4), by decide⟩, ⟨(3, 5), by decide⟩, ⟨(4, 5), by decide⟩]

private def z511Col (j : Fin 150) : DoubleExc 5 6 :=
  (pair5 (j.divNat (m := 10) (n := 15)), pair6 (j.modNat (m := 10) (n := 15)))

private theorem z511Col_index : ∀ j : Fin 150, excIndex (z511Col j) = j.val := by
  decide +kernel

private theorem z511Row_surjective : Function.Surjective z511Row := by
  have hinj : ∀ i j : Fin 75, z511Row i = z511Row j → i = j := by decide +kernel
  refine ((Fintype.bijective_iff_injective_and_card z511Row).2 ⟨hinj, ?_⟩).2
  rw [Fintype.card_fin, card_quadExc]
  decide

def z511Point (t : Vector ℤ 150) (e : DoubleExc 5 6) : ℤ :=
  t.toArray[excIndex e]!

def z511PointQ (t : Vector ℤ 150) (e : DoubleExc 5 6) : ℚ :=
  z511Point t e

/-- Lexicographic factor indices, packed two at a time into sixteen-bit words. -/
private def z511PackedTerms : Vector ℕ 75 := #v[
    120713001093971099944294908805086740817660813292430884132271107753203581682929841566208,
    122655670101990692001342104293476509955863925711474146078559235783418071245197910110976,
    124598339110010284058389299781866279094067038130517408024847363813632560807465978655744,
    122663288295578106384015450897401010781677671111768108899799742232584085745050527233280,
    124605957303597698441062646385790779919880783530811370846087870262798575307318595778048,
    124613575497185112823735580006637906185193714646847596775960260367315888674968959874816,
    122686142874988732151942061466764145150379769494272940018034422567657697815719106606337,
    124628811883008324208989256955153914288582881913316201964322550597872187377987175151105,
    124636430076595738591662190576001040553895813029352427894194940702389500745637539247873,
    124651666462869489103648368388225016440392078214862578334218585789068599692873987684098,
    130456818908869256887478792202318732039952491738633430013293721715377538785535035471109,
    132399487916888848944525987690708501178155604157676691959581849745592028347803104015877,
    132407106110476263327198921311555627443468535273712917889454239850109341715453468112645,
    132422342496750013839185099123779603329964800459223068329477884936788440662689916548870,
    138250349522160407390837647175445543497144342142493435825922359297578321390051863197449,
    120826831086282792927164073888572087986949909137149463674582487682935616504479592579328,
    122769500094302384984211269376961857125153021556192725620870615713150106066747661124096,
    124712169102321977041258464865351626263356133975235987567158743743364595629015729668864,
    122777118287889799366884615980886357950966766956486688442111122162316120566600278246400,
    124719787295909391423931811469276127089169879375529950388399250192530610128868346791168,
    124727405489496805806604745090123253354482810491566176318271640297047923496518710887936,
    122799972867300425134811226550249492319668865338991519560345802497389732637268857619457,
    124742641875320017191858422038639261457871977758034781506633930527604222199536926164225,
    124750260068907431574531355659486387723184908874071007436506320632121535567187290260993,
    124765496455181182086517533471710363609681174059581157876529965718800634514423738697218,
    130570648901180949870347957285804079209241587583352009555605101645109573607084786484229,
    132513317909200541927395152774193848347444700002395271501893229675324063169352855028997,
    132520936102787956310068086395040974612757631118431497431765619779841376537003219125765,
    132536172489061706822054264207264950499253896303941647871789264866520475484239667561990,
    138364179514472100373706812258930890666433437987212015368233739227310356211601614210569,
    149967309118076196541670335166664437294158233927568985158185377664621097851002039144448,
    151909978126095788598717530655054206432361346346612247104473505694835587413270107689216,
    153852647134115380655764726143443975570564458765655509050761633725050076975538176233984,
    151917596319683202981390877258978707258175091746906209925714012144001601913122724811520,
    153860265327702795038438072747368476396378204165949471872002140174216091475390793356288,
    153867883521290209421111006368215602661691135281985697801874530278733404843041157453056,
    151940450899093828749317487828341841626877190129411041043948692479075213983791304184577,
    153883119907113420806364683316731610765080302548454302990236820509289703546059372729345,
    153890738100700835189037616937578737030393233664490528920109210613807016913709736826113,
    153905974486974585701023794749802712916889498850000679360132855700486115860946185262338,
    159711126932974353484854218563896428516449912373771531039207991626795054953607233049349,
    161653795940993945541901414052286197654653024792814792985496119657009544515875301594117,
    161661414134581359924574347673133323919965955908851018915368509761526857883525665690885,
    161676650520855110436560525485357299806462221094361169355392154848205956830762114127110,
    167504657546265503988213073537023239973641762777631536851836629208995837558124060775689,
    208248265181663003770682857723581871519709515504186524945202331333253021264576492638223,
    210190934189682595827730053211971640657912627923229786891490459363467510826844561182991,
    212133603197702187884777248700361409796115740342273048837778587393682000389112629727759,
    210198552383270010210403399815896141483726373323523749712730965812633525326697178305295,
    212141221391289602267450595304285910621929485742567011659019093842848014888965246850063,
    212148839584877016650123528925133036887242416858603237588891483947365328256615610946831,
    210221406962680635978330010385259275852428471706028580830965646147707137397365757678352,
    212164075970700228035377205873649044990631584125071842777253774177921626959633826223120,
    212171694164287642418050139494496171255944515241108068707126164282438940327284190319888,
    212186930550561392930036317306720147142440780426618219147149809369118039274520638756113,
    217992082996561160713866741120813862742001193950389070826224945295426978367181686543124,
    219934752004580752770913936609203631880204306369432332772513073325641467929449755087892,
    219942370198168167153586870230050758145517237485468558702385463430158781297100119184660,
    219957606584441917665573048042274734032013502670978709142409108516837880244336567620885,
    225785613609852311217225596093940674199193044354249076638853582877627760971698514269464,
    208589755158598082719290352972938809610874855044674518342391938092392293063852665704508,
    210532424166617674776337548461328578749077967463717780288680066122606782626120734249276,
    212475093174637266833384743949718347887281079882761042234968194152821272188388802794044,
    210540042360205089159010895065253079574891712864011743109920572571772797125973351371580,
    212482711368224681216058090553642848713094825283055005056208700601987286688241419916348,
    212490329561812095598731024174489974978407756399091230986081090706504600055891784013116,
    210562896939615714926937505634616213943593811246516574228155252906846409196641930744637,
    212505565947635306983984701123005983081796923665559836174443380937060898758909999289405,
    212513184141222721366657634743853109347109854781596062104315771041578212126560363386173,
    212528420527496471878643812556077085233606119967106212544339416128257311073796811822398,
    218333572973496239662474236370170800833166533490877064223414552054566250166457859609409,
    220276241981515831719521431858560569971369645909920326169702680084780739728725928154177,
    220283860175103246102194365479407696236682577025956552099575070189298053096376292250945,
    220299096561376996614180543291631672123178842211466702539598715275977152043612740687170,
    226127103586787390165833091343297612290358383894737070036043189636767032770974687335749]

private def z511Term (i : Fin 75) (a b : Fin 3) (c : Bool) : ℕ × ℕ :=
  let q := z511PackedTerms[i.val] / 65536 ^ (6*a.val + 2*b.val + c.toNat)
  (q % 256, (q / 256) % 256)

private theorem z511Term_eq : ∀ (i : Fin 75) (a b : Fin 3) (c : Bool),
    z511Term i a b c = numberedFactors
      (holeQuad5 (i.divNat (m := 5) (n := 15)), particleQuad6 (i.modNat (m := 5) (n := 15)))
        a b c := by
  decide +kernel

private def z511QuadZOn (value : ℕ → ℤ) (i : Fin 75) : ℤ :=
  quadSumBy fun a b c =>
    let e := z511Term i a b c
    value e.1 * value e.2

private def z511QuadZ (t : Vector ℤ 150) (i : Fin 75) : ℤ :=
  z511QuadZOn (fun j => t.toArray[j]!) i

private theorem z511_eval_at (t : Vector ℤ 150) (i : Fin 75) :
    MvPolynomial.eval (z511Point t) (ccdQuad ℤ 5 6 (z511Row i)) = z511QuadZ t i := by
  rw [eval_ccdQuad]
  simp only [quadSum, z511Row, quadOrder_quadOf, quadSumOn, z511QuadZ, z511QuadZOn]
  apply congrArg quadSumBy
  funext a b c
  rw [z511Term_eq]
  rfl

private theorem z511_eval_at_rat (t : Vector ℤ 150) (i : Fin 75) :
    MvPolynomial.eval (z511PointQ t) (ccdQuad ℚ 5 6 (z511Row i)) = (z511QuadZ t i : ℚ) := by
  rw [← z511_eval_at, eval_ccdQuad, eval_ccdQuad]
  change _ = (Int.castAddHom ℚ) (quadSum (z511Row i) _)
  rw [map_quadSum (Int.castAddHom ℚ)]
  simp [z511PointQ]

private def derivTerm (t : Vector ℤ 150) (j : Fin 150) (u v : ℕ) : ℤ :=
  (if u = j.val then t.toArray[v]! else 0) + (if v = j.val then t.toArray[u]! else 0)

private def z511DerivSparseOn (value : ℕ → ℤ) (i : Fin 75) : List (ℕ × ℤ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun a =>
    ([0, 1, 2] : List (Fin 3)).flatMap fun b =>
      [false, true].flatMap fun c =>
        let e := z511Term i a b c
        [(e.1, signed a b (value e.2)), (e.2, signed a b (value e.1))]

private def z511DerivSparse (t : Vector ℤ 150) (i : Fin 75) : List (ℕ × ℤ) :=
  z511DerivSparseOn (fun j => t.toArray[j]!) i

def z511JacobianZ (t : Vector ℤ 150) : Matrix (Fin 75) (Fin 150) ℤ :=
  Matrix.of fun i j => rowEntry (z511DerivSparse t i) j

private theorem z511_derivSparse_eq (t : Vector ℤ 150) (i : Fin 75) (j : Fin 150) :
    rowEntry (z511DerivSparse t i) j = quadSumBy (fun a b c =>
      let e := z511Term i a b c
      derivTerm t j e.1 e.2) := by
  have hneg (P : Prop) [Decidable P] (v : ℤ) :
      (if P then -v else 0) = -(if P then v else 0) := by
    by_cases h : P <;> simp [h]
  simp [rowEntry, z511DerivSparse, z511DerivSparseOn, quadSumBy, threeSum, derivTerm, signed]
  simp only [hneg]
  abel

private theorem z511JacobianZ_eq (t : Vector ℤ 150) (i : Fin 75) (j : Fin 150) :
    z511JacobianZ t i j = quadSum (z511Row i) (fun u v => derivTerm t j (excIndex u) (excIndex v)) := by
  simp only [quadSum, z511Row, quadOrder_quadOf, quadSumOn, z511JacobianZ, Matrix.of_apply,
    z511_derivSparse_eq]
  apply congrArg quadSumBy
  funext a b c
  rw [z511Term_eq]
  rfl

private theorem z511Col_inj_coord (j : Fin 150) (e : DoubleExc 5 6) :
    excIndex e = j.val ↔ e = z511Col j := by
  have he : ∀ a b c d : Fin 6,
      ∀ ha : a < b, ∀ hb : c < d, pairIndex (⟨(a, b), ha⟩ : Pair 6) =
        pairIndex (⟨(c, d), hb⟩ : Pair 6) → a = c ∧ b = d := by decide +kernel
  have hh : ∀ a b c d : Fin 5,
      ∀ ha : a < b, ∀ hb : c < d, pairIndex (⟨(a, b), ha⟩ : Pair 5) =
        pairIndex (⟨(c, d), hb⟩ : Pair 5) → a = c ∧ b = d := by decide +kernel
  have hv : ∀ a b : Fin 6, ∀ h : a < b, pairIndex (⟨(a, b), h⟩ : Pair 6) < 15 := by
    decide +kernel
  rw [← z511Col_index j]
  constructor
  · intro h
    rcases e with ⟨⟨⟨a,b⟩, hab⟩,⟨⟨c,d⟩, hcd⟩⟩
    generalize z511Col j = q at h ⊢
    rcases q with ⟨⟨⟨a',b'⟩, hab'⟩,⟨⟨c',d'⟩, hcd'⟩⟩
    change pairIndex (⟨(a,b), hab⟩ : Pair 5) * 15 + pairIndex (⟨(c,d), hcd⟩ : Pair 6) =
      pairIndex (⟨(a',b'), hab'⟩ : Pair 5) * 15 + pairIndex (⟨(c',d'), hcd'⟩ : Pair 6) at h
    obtain ⟨rfl, rfl⟩ := hh a b a' b' hab hab' (by have := hv c d hcd; have := hv c' d' hcd'; omega)
    obtain ⟨rfl, rfl⟩ := he c d c' d' hcd hcd' (by omega)
    rfl
  · rintro rfl
    rfl

private theorem z511_jac_at (t : Vector ℤ 150) (i : Fin 75) (j : Fin 150) :
    ccdJacobian ℚ 5 6 (z511PointQ t) (z511Row i) (z511Col j) = (z511JacobianZ t i j : ℚ) := by
  change MvPolynomial.eval (z511PointQ t)
    (MvPolynomial.pderiv (z511Col j) (ccdQuad ℚ 5 6 (z511Row i))) = _
  rw [ccdQuad_eq_quadSum, z511JacobianZ_eq]
  let deriv := (MvPolynomial.eval (z511PointQ t)).toAddMonoidHom.comp
    (MvPolynomial.pderiv (z511Col j)).toLinearMap.toAddMonoidHom
  change deriv (quadSum (z511Row i) _) = (Int.castAddHom ℚ) (quadSum (z511Row i) _)
  rw [map_quadSum deriv, map_quadSum (Int.castAddHom ℚ)]
  apply congrArg (quadSum (z511Row i))
  funext u v
  change MvPolynomial.eval (z511PointQ t) (MvPolynomial.pderiv (z511Col j)
    (MvPolynomial.X u * MvPolynomial.X v)) = _
  by_cases hu : u = z511Col j <;> by_cases hv : v = z511Col j <;>
    simp [derivTerm, z511PointQ, z511Point, z511Col_inj_coord, hu, hv]

private theorem z511_rank_of_certificate (t : Vector ℤ 150) {k : ℕ} (C : MinorCertificate 75 150 k)
    (h : (C.minor (z511JacobianZ t)).map (Int.cast : ℤ → ZMod 10007) * C.inverse = 1) :
    k ≤ (ccdJacobian ℚ 5 6 (z511PointQ t)).rank := by
  have hk := matrix_rank_ge_of_zmod_inv (z511JacobianZ t) _ _ _ h
  have he : (z511JacobianZ t).map (Int.cast : ℤ → ℚ) =
      (ccdJacobian ℚ 5 6 (z511PointQ t)).submatrix z511Row z511Col :=
    Matrix.ext fun i j => (z511_jac_at t i j).symm
  rw [he] at hk
  exact hk.trans (Matrix.rank_submatrix_le _ _ _)

private def pivotCode (lookup : Array ℕ) (i : ℕ) : ℕ :=
  lookup[i]?.getD 0

private def restrictRow (lookup : Array ℕ) (r : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  r.filterMap fun (i, x) =>
    let col := pivotCode lookup i
    if col = 0 ∨ x = 0 then none else some (col - 1, x)

private theorem restrictRow_entry {k n : ℕ} (lookup : Array ℕ) (cols : Fin k → Fin n)
    (r : List (ℕ × ℤ)) (j : Fin k)
    (hvalid : ∀ c : ℕ, pivotCode lookup c = j.val+1 ↔ c = (cols j).val) :
    rowEntry (restrictRow lookup r) j = rowEntry r (cols j) := by
  induction r with
  | nil => simp [restrictRow, rowEntry]
  | cons p r ih =>
    rcases p with ⟨i,x⟩
    simp only [restrictRow, List.filterMap_cons]
    by_cases hx : x = 0
    · simpa [hx, rowEntry, restrictRow] using ih
    by_cases hl : pivotCode lookup i = 0
    · have hi : i ≠ (cols j).val := fun h => by
        have hb := hvalid i |>.2 h
        omega
      simpa [hl, hi, rowEntry, restrictRow] using ih
    have hh : pivotCode lookup i - 1 = j.val ↔ i = (cols j).val := by
      rw [← hvalid]
      omega
    simpa [hl, hx, rowEntry, hh, restrictRow] using congrArg ((if i = (cols j).val then x else 0) + ·) ih

private def pivotLookupValid {m n k : ℕ} (C : MinorCertificate m n k) (lookup : Array ℕ) :
    Prop :=
  lookup.size = n ∧
    (∀ j : Fin k, pivotCode lookup C.cols[j.val].val = j.val + 1) ∧
    (∀ i : Fin n, if pivotCode lookup i.val = 0 then True
      else if h : pivotCode lookup i.val - 1 < k then
        i = C.cols[pivotCode lookup i.val - 1]
      else False)

private instance {m n k : ℕ} (C : MinorCertificate m n k) (lookup : Array ℕ) :
    Decidable (pivotLookupValid C lookup) := by
  unfold pivotLookupValid
  infer_instance

private theorem matchesJacobian_of_sparse {k : ℕ} (C : MinorCertificate 75 150 k)
    (t : Vector ℤ 150) (lookup : Array ℕ) (hv : pivotLookupValid C lookup)
    (hp : ∀ i : Fin k, restrictRow lookup (z511DerivSparse t C.rows[i.val]) = (C.sparse i)) :
    ∀ i j, matchesMinor C (z511JacobianZ t) i j := by
  intro i j
  change rowEntry (z511DerivSparse t C.rows[i.val]) C.cols[j.val] = rowEntry (C.sparse i) j
  rw [← hp i]
  symm
  apply restrictRow_entry lookup (fun l => C.cols[l.val])
  intro c
  rcases hv with ⟨hs,hf,hb⟩
  constructor
  · intro h
    have hc : c < 150 := by
      by_contra! h'
      have hnone : lookup[c]? = none := Array.getElem?_eq_none (by omega)
      simp [pivotCode, hnone] at h
    have hbc := hb ⟨c,hc⟩
    change (if pivotCode lookup c = 0 then True else
      if h' : pivotCode lookup c - 1 < k then (⟨c,hc⟩ : Fin 150) = C.cols[pivotCode lookup c - 1]
      else False) at hbc
    rw [h] at hbc
    simpa using congrArg Fin.val (show (⟨c,hc⟩ : Fin 150) = C.cols[j.val] by simpa using hbc)
  · rintro rfl
    exact hf j

/-- Six bits per amplitude, with a fixed offset, give a constant-size
arithmetic lookup for the coordinate used by the derivative checker. -/
private def packedPointValue (packed j : ℕ) : ℤ :=
  if j < 150 then ((packed / 64^j % 64 : ℕ) : ℤ) - 32 else 0

private theorem packedPointValue_correct (t : Vector ℤ 150) (packed : ℕ)
    (h : ∀ j : Fin 150, t.toArray[j.val]! = packedPointValue packed j.val) :
    (fun j => t.toArray[j]!) = packedPointValue packed := by
  funext j
  by_cases hj : j < 150
  · exact h ⟨j, hj⟩
  · have ha : ¬ j < t.toArray.size := by simpa using hj
    calc
      t.toArray[j]! = (0 : ℤ) := getElem!_neg _ _ ha
      _ = packedPointValue packed j := by rw [packedPointValue, ite_eq_right hj]

private theorem restrictRow_length_bound (lookup : Array ℕ) (value : ℕ → ℤ) (i : Fin 75) :
    (restrictRow lookup (z511DerivSparseOn value i)).length ≤ 100 := by
  unfold restrictRow
  refine (List.length_filterMap_le _ _).trans ?_
  change 36 ≤ 100
  decide

private theorem allIndices_sound {k : ℕ} (P : Fin k → Prop) [∀ i, Decidable (P i)]
    (h : (List.finRange k).all (fun i => decide (P i)) = true) : ∀ i, P i := by
  simpa [List.all_eq_true] using h

def pH4 : Vector ℤ 150 :=
  #v[1, 0, 0, 1, 0, 1, 1, -1, -1, 0, 0, 1, 1, -1, 0, 1, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -1, -6, -3, -6, -6, 3, 3, -6, 6, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -6, 5, 8, 4, -6, -2, -7, 9, -3, -6, -1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def pH4PackedPoint : ℕ := 4293441268912073113212666188527880992661108427468162211836689611992139085559133067453192508804840730994290024460499432349436040375838464251225349890774205009966090460903907030860098509885934295402049227884372286576207080259452804425088713727866149711557007381273225070625

private theorem pH4PackedPoint_correct :
    (fun j => pH4.toArray[j]!) = packedPointValue pH4PackedPoint := by
  apply packedPointValue_correct
  decide +kernel

private def pH4PivotRows : Vector (Fin 75) 71 := #v[0, 1, 2, 3, 6, 5, 4, 7, 10, 9, 8, 11, 12, 13, 14, 30, 31, 32, 33, 36, 45, 34, 40, 46, 35, 47, 48, 37, 41, 49, 17, 38, 15, 16, 39, 22, 18, 27, 19, 21, 42, 44, 43, 24, 25, 20, 50, 26, 51, 52, 23, 29, 28, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72]

private def pH4PivotLookup : Array ℕ := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 0, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 0, 71, 0, 0]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32768 in
private def pH4Minor : MinorCertificate 75 150 71 where
  rows := pH4PivotRows
  cols := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147]
  sparse := fun i => restrictRow pH4PivotLookup
    (z511DerivSparseOn (packedPointValue pH4PackedPoint) pH4PivotRows[i.val])
  inverseRows := #v[
    5892434961038055394511338658005206230375627126568861872964991027130251872877,
    6106237518691730932147428063846400451666454847178935490220264576816521959241150065478422367621259432051614930083117089434608737155813180994711181173810677155126,
    28241777573803014114507553130628950348307163756139302981132367630018944501223000348737437284128974420702400733390861019606632261692447510083340393919383762638375,
    18318712556075192796442255779527037130104249141634925058530578575432170409250124423292498695834583844987340228326756482132202614710179168585427213592626422877114,
    1908413749518045192958948849633838490548705577568809333459153987482535193898803149488759646431611027443377929032142384234009596843300013184037354458527018517314,
    9923065017731985730631428353516488480977397421720326518128045168100900403381737534710885546994013281355879026442422553267098341092712702014815150541928799412705,
    26714360094418399862253054793525421643914233732493466507285725306693811339807246606996608669539546409315964091413740675696038504695449535567033707046609665131163,
    6871662457809483302992996963877145489777951681887954354600470670336682912686092113036940462398854817434560230488189935752625738392179757918245865437332559104954,
    12974467577648241539420705857552214846453036303694864321155888199939361430339482085651886266399952960870037400828621722131764432367459900055274823296320740007416,
    5034465874716133987659407496777539174016118722689391865745953307008018724252060647470480260726391218015129140581346684155449114914655222364287927079810862849098857156970616,
    25179877298433367855960275246110199931813659776443404604086165309737398132761864485943086003492144355449872912667653042828619701687993593450680810536404364739207910110795136,
    7551698812094237609659632560608775799114606171259060032398793156703899715506030121181121070266984724858327830867366997994436154888241095963743771047110530048601767297418717,
    35248809047844646712433234304207034305194090301929897994018930717301988521790114685625703727434191327508180340005589178934994567160294360454843337269826574425219912978926522,
    5034465874728727458966931678865403444821998508165188623948475467374841852080100630473765945517845348440601586523872472174779795434987707097759256250982875654590922913484540,
    10072705711878463064185883269122737544553115800332076265961752407261120292364282234966897898896183141272316017357113351768278186544002502182235796714632667593440253100171578,
    1028933075108929555733637853177014186524881717275427801970786659579760318395300813435180948163934245864682216009010172301916492474826782243698810542860322208551612472506012826955324872975472148186518372322411797049895715013058450120691800159643962391813765884184310000108699077359375737728465328966040597656705831654193189241383790157856484691650064878359305686500048552544713737260471868042096948214722405404944858087157982194421504194043268111588319451990009192289518826239988145029015183996940047599640238397752929376427042250030118420028426188237831138765433556409704510806019084935123097489687547480332318197714310364977909009040893299040225054335187931232954773276712835915363928244215744548790840257426028063469772204103597143159513245965248398591632894199369026620004681480429034644903257876287807981400908698976883397279810912747740200960,
    1881018277929763341687042673396066544566933030836710134075926287495228016274716808845484839932089455424650004086790456001380199324410853209925462260513604859232963157796680737025471918737374642044698048133321247227779562945233965134501789052507859361508581135430243927523368648964416851066744621608497232695746811824116051123848116320631397706899563302355385443595022970562860415179128226850277619516539218073425671976938440081869380959735956021610093632496749511316804141319556659250797673568973784833711029346799802457748620859722932501332481042806270159949827772350709353063922631959255220097016203706898432447231528255338634327039511716598461138440603852723425790509342390126898330403576862843670441937880254746410341900774657735805323964076036458704139506061707251023920096589718348008408302838020835352496915796274436508212356106046830280704,
    5780092795431939385751547621470744213269021813352498734470069455175116469250097989046946014124373579233992889592774093435146978186124220321951997363167491445004090345518589133206899098644968529989920469875458043653531105710194752424159415031366270268082803458012796896433988419986788067032390258126684689059191526940488440189042798895523116653323822313765301655563733669063084802048703212531930997021904680277635194462663075959844969279539155476364583564097734632493999560216695319939652159433316887447205380062794054633619658607845702818376156524549296303367427997889710026935607756571148538670785740073946349022169611106150826282721877895721381236970125384889899575325124202080097971229399377890800181626136507599039475826199893736823407822559869520969454798238042930538600307184400171894911808020928292387152446075497742214518158059226280230912,
    5001502812255206487738495852397519119777096028276022246781560033145276802688520767841452783117448086357970657555829039167059039400890792970269550358366619317890547853909031712312303769009857099940884126467475176849936728326629515220373924571670427734893039196139618312505492422905700805045412343339236900361360509800489034861994228852004173219588509914474108823253458942275545459249248298237277915286840974427427328691606651290849215072865385400748768388860857025954467612816882711142549334940333933256693971828160245933433077902910604057350390230589234931191032933984527393729117494875450854083130385841148851726062170429467999729246047707712627841612715186979481739969298610070192289009955171162994991214875428911646495584414686717106155828917235832918513053764040112225077825832119871367675847806086788216541263867178265924235537562384902127616,
    7014965600597201503191594321555733511083969686863926440769610940367549683617445935933597079848853952143103201043455088341902217275964853641161777241518812830305241759740223655462576334422654382971173074347552210783225470757760902736893538784274346137072066087646202774500070442558241884084785498983524316253847053814980934949719874442955167416121655128768001563514744730482110152888664331202477524346178424899876460919425353109741667417271370803007375588537333210428210690086536999852163943023740224229969494084644098809400190494391455503494645837933834210718842301642814808168858530804478051528586666689282359923144529538776496975781583982100640780105418705941734294405942255224207874184314645729186637111411579599255177661927603135791416121213805335588460485071224998140415503294444717612286124268103574240191035823298958811557676707334345195520,
    3778879210365880150804038603548467392798245906423515564068345053751803069280410481760208565387212546859532621412273146176208305905451229377919799006856154334770372505952228539266596494390890619286145437926893688696092588731184302403232005854405955492005081072062059580784325251350651335048980455138916497459719673392897858389559340082904423840954125216937989158151450616067891650296158045745473151376568611208215532079398847027063016950573696282317995150871104209242293030993859790423521643763020471655025701538241995839604111005082920215390463258504260515043909360362588416438910492787319189159423894152702919698906184814282637008258059886586514712696732012090680385678474329938353213036707359144395198577002105039246509048941343552501253636399636600465056478426736572761124082572307021060896437497484400912730175951330571112133406486037377581056,
    888067237448045270387208384985411140922083018526429561014129730596330949890119668509444096044688534051448619285026850568088429261777009409648644313084234253135463628773230398935880163933360560309563759731696515283232118025497550809131415321988868507990554757990059691701552699499390566244789046523353920950355426059540497762640339881200909762584388279691795361916820309917665898161314283432407384041803088866553718126790273003567352740089736955865097511210614304111454473486110545836420832569290867544442162497672324157908605398705462413698298872308159089047748913949065488756383655593817708585229350575317987760918193604077719020360804297870303119532036924064338056028660826087679551620050967737595337645906782758281022485283396092140100668929684783907646061120944050444761062031722841869771899547590736130916329876463713859151606584537302171648,
    654566800015342960874101799421102492563123193494102732454797356085396518941108101464325830301563313547637357377514571979097270792607397073750491613581433597954507175913020023507722252192715726988559353069762284182720021244697645935272693410164859578352439479844125483226302049287955621282390620174708790213321605128644090016786318669627372928334443344693756803037709369206601583111098879813151333586623834481562663259335995702529605735485486945030449734353170873086306070729813979805108693562180129422920647983271355310139508995232994825314565423622796048942683755223438146092460082023034388944636231309402670081155941336397439849366601958626428973397290349914403297966602132550299541128393098982612768555016910976998666224730886883795262142287734781389321850867088995835055044633523137511499464344149624793802966421297651801330715774114655633408,
    868162282123574386495198649297987312436954485687974207441294510249797395719611766527149276926787178397361533967374420730967642078550571016816232103223845558248425641588220050459539010207981375495197802308166578219390362168460429853432152108529164269777015803714738901623462440668424087968928276030460960097533156246362070572246786978518245002084685286888312867075923431703033553984896324900408845133411214801762570925870451267953789400823250932286127417438614495708801004939014689471781955536522619042931244641064214040261257193401883563875884868506522477879445353901268573837924562337193457982528177089372306764507217404037783819262909874284936295675587409961709727788797696358120344582569954396153743354782299513257170957068081633796440882725079587678338367246862178949139216356006807738162067127225460268649732134326627244685373044893425860608,
    6152162344909314136312440782749335330124379099420157291708871487079702396064854028594786098931944223703362052758493965983354290036596885292874365597063344126707636073108027599185616020064813459591435055566228102619728646653141619933125300628567990656310190189309118912439248410181592639708057608088636228028571224194223374716585193868748033670544136117955462953401126313567016488146212836115693025393860007918616297830364455785182076066264352663947672686553742273714226376185141875164601532769895409490978924832540741973983106051740875712137689257376573312124322192373457022882686045927622535533290225933956348102022492303161493595805265230546059436222979439392261657232953836184020425129977703464458491643378812844598664345462417207858096849160281002880176515071706130061640626352639954804253379015215465426892136970184875704805200543550197989376,
    1078695463417607096596680400195795878702458641821505084433348147306943692719949434193580099699125107528739518143327663635703852577034879661782791887743649359734297008034010363534946169689647997009862827821143977557298810756986383088115932912592005684792444877729131148075309762156559160037293509950555259051586285195639632276850531742792898841454904879927999452627955260126703745970931107587804154009725884802613154555215264796459398096233513661907263074982274566921431896512477428049020100211217309669019842104437928179775430923973533120283465724404895908945049870581458045870697267738555767141353154319155559323667673356401805836358245149054568744018614304952814200044340138464172589541005923244776535961812153309114199309345094387099685458616238620190360681411763112848857769968198553518198223672572419422715896828029039377964884872286473027584,
    3046989314678172065255559026674309503595585347538288013635225354262993621390478730235018190187539059853934106495503295787525407638996098313695143425167434277070103782765680603029770749678376921457039016472261940168050929516056838776704997814895237453919103958933436785073928872315042558745796442106289717198081585998710185710198540641301275595281573555791734322594554219815287044472041144967193576940412620712946594850588423401439629842085694455229667463232272925088237714167378308987224888413244259663736493470049464608854723957186326713033411032315913055930361482812717003792331585086583140585271494328927208129326740888735547397071733473973210378565928168504398237771628136774036620692940812882458920522927412822877406754749004282878585212168151615460770142916104261737997084605393823487305028566243235424415525175923411022085518029039035482112,
    5459316784661806800906235086563200203091968860951971838176561123541618113068432540071958411000256009208301660875885906732269272175476310529159325915814383957848320477833537802837283962791484142338190491975047961887750351151282666594043543096958420117564095270598667021450284566113916546627830683620280574388260837148909904948692123350872670171992962035721359569804305855702979956356673461142643783279858555036356393479642759911675804214332758273989359591457476116222175323369541879746473507000502933292900345671375681781125218972576110661117841024743989256091590957391751572087326562834299560543554429709329496352338977311449337588332880992413352215462962682546100308873563658708376158853477121139220708068486623515042732811222282707552684994477678001025369996831602177199651387174912761852055673502812956019675432993643680189230995544151695556608,
    5885742173672973860566236178458811550394163037312586767210918548805540856690229415651341395580767142792501131017803760363342360877058118192744692869057710267595154548626518862671636236605028941538706478157094228149417027674174140123570251912032469086138511922364854439507625118577317536798132344324186716827531096299323113779390535136734022388649224709178769169825294070189489887196516192356011412141657607291982294812299853073069460746411955883460744054041550616769837073638878817766016304051277718033119957293830788045969140938330861249969824478057827406104554162891125937140191782293462595031219922996926726398942559646042243169066948443650632874979925517662888826194217647769000174997820473097777020843653084510309942436711287156571651346200282525266440558306494087911141896234847764931122201339195464062381107920911453306196923961265883185152,
    6930752328080668916685206329829219564937464815433108006366180671287602091013711062473525672210973987434200696200620917048727086082592489045716822295752448336668851858824677651060223324200813967241589177679886028495754314464955962546302838766520446213125407310218072145851544296207953117448910093464238033218523357350763802904505694600091226680947701198238413341127638284644464043898591809830308417147593074230774753013093047676620758017364183272549415111057811093804603941451799531366563964478227823338967054007848853032077335905650576409428643972911023508003150975800602960912600946047717073821403981779362225237435390689975898364799631853097404520707232723325092898623761485273121330091016373357433910166141845724594861003040318230779087118983752753088617704873479795405250605926914219693255406627940501413841320938615414467393166271192202477568,
    6509685965500213212651402486222022376797443589910956417326275402459790814747902663297565927506857119123973494064362295111580751377579108687573066163342640794319876749550275654988736829537646791266385144927761943757714338407735055164500897405649494277622639419301153018457878627188742329857619997701023238410999106717352635870770651359808599912622187919960085490387928567017566412363272887802804049780140721913725930007566141022422876230922369342713513638403588626447028536463679453348680279634868980410062398185890447923212299687651935400829392708350840910739545634116601214462916226393419094087330664948216041625607223448221480932363746561819365379823073388704167249201902738773634713674650127818392449995009495120138713007720466555704015432513679422154786188540181613162359687363950147912664282437697575229183902136377795305358858285111895392256,
    7076211616975041512828817770159388188506679502335377874058689094874432104807996750099287565676603864452742557672449772672200731825309582417172550951595043904095302888089206800989330352855495501812855578329994785038667908792763991618728908977470752343347470734800748705324246623435368582159735273094814842114476707067569242271056344423350011895632749683803572826606578557042022966578512303923115603040555696829828282430687536837700121228993214766059681896836316268461571515485886980386560591823911515317817827534189301311191781119012791169681796547357013810543043294176616751206969468585012890505682201047476579220380173288362497178744926647600828616145083251572569382970364084389289088639561698310703826198579220590609720692186992414713073876251942368440149017996268575303434251959968226689760874390688143871224594983874260537941766549933414940672,
    2454434106242986191558247881473527544667849574193492638140076721906885190753905444465032746743833400272302039856533297676050555263997059740285201065827337888847513253224636058721459899248623942003762482234557988799518044350228389929080054847175214802303180419598303231059611913158357008237638933735511400389934539603404641726206160096194528303794937028314728354067910397429342799670665377357746499500932402852453627725486020393520903773943009277291419527846344311757002453062436757668192059030363677967734618670193549343450408391975644292631100847908597403887719631682402727530814045394616896706032100751170238273510083189640791303604916934148150522260612148334022919414000493070352939123413892452700491773682785872244594962983859662872888516631631012760980572576379976585940697395994163503625650010550090626263852725481674403630525438136676253696,
    4343873711428286330365464704565244039445340643331089252148814800507509324229302758169626419366435603052535954742144944845401333662600366901313295695617180406834510156739059292801437824594040885106772798291843740577385997147030713937858868318225942983398298723449279798531336043499436313068002463273260271717268167447293582078108994939372855902829291235813219627498504830884104233515280038742962477947601481492171854189752012908891963512253959282606992961555123400546738020463461874474015302290403889990657203727139538791041438638621293042565108643040803782944521615164100818451238345290871433432834622166700455771569964358185651636513903636855658938935573911157677362957544513219440526318632400179787130125686235011624097563410596611225367804552955129814050222530152768937216871169393715028497544458683559163189396811503165979190750420268109266944,
    5565731738112918467333634334295866006061610758295070211449835085726652324699095290891867583800608387572717153307245351715100601862582913064649404232929997523760101552746212344473075586590572512306443567609459117923048347746474781094055668128297982617449778509417113786995664880411999789459085980212708231130131667860655444968630138932703866200234029200876523877589803798901946792950232768217420713114110210576085054918906158379122556867760592928991422474966507334017980555485785941266519234993090046772837525698096783708315069555306096417066190248303648949369966956763054117356837059670397140810247394166959973463418165561988869588315615400308537514031443699399911130456450884555455893089979192850198426992210061439655093474646632842031147111856565104082549607468790550830326667769570671977054088455466551378462680619803615748910425138790567772160,
    7287510373468470378214439030551260793509027014132433843575035090624000488829039369117162303385176876237243150031381333260355566574069236757986574284191988260432089845388431990870945825240652675731738545544273866668092107634001761495188279407399402596774085493132083508031008964761529852132862328384066843298205198812312193391910202760076291915757793985616311603983331024712154406988947909619338536475555072359838844793327991753908504787629419694432551128179946128323361959592673179578177635610402835964601064135502368804868716817992744596665148041498904323251711540029943440153507447602865343514218234170456351646640724867420836977458631294105532091913824230522400757416898942904090626587501073243638619703484434512940249395360088142593449807708501405625533019077385496177519358423037447064687488150814021442827940740763533004209944234662314377216,
    1631440761202570035179811256939631937602458298051284579145047392184561344361126121798593095520849491697616765450212868252744445227488456652680010667837686194188654899158700279472645562358959348220952651763592311276473582351241300771837673946540202086144283619278801326582037875802360659055987525541675847236383993067007683841630170689348935079269405599451453157969548477219001249259231022108912914595743568785202795195247056114800285233413621442023077867967231386362151884865646242706181783484955230506737988995114471771383512517391910279677417529967456779289695139156272852801898556451705526568379623111802953452269899962833446154134443690024816977061293974608801566820291704685837903562855609242392775681620610371272012928603942495419555363617420845032031110023210930831297240922365404965138629519522167143968316278381951578104256931830544990208,
    5159976879630415165185348821103279128965963603318659295130712149433796213533955026171459078505666299271031374925336979884703562515602691601379620674823870578471940568153232384353579125018435640000858969513145824345064764917714899327632045992027028011662138027112424256422108741828850994843350697757301185028614811110736529709445812967467244895247073381988158186834055550256995709697233238336467699876402634244277444500281735024163983433577726589649150256793975188367909194058842551945468491737949666336086803308644761648793530844988635544634728875623890955476380778683048042906573082700280200316720168969977089478106186652750696995655660706943423220143719184224543864386176447167276826850350876456383829846051987914652458736122560044104277146272673448537858315483378915898032412296765195665055683294656286617428061794341219586940263603306399531008,
    5215863869571662286349722460947193507945263487167481662013623274261018093640619983377607722724784726092779105573331195407841025638879596233032244832241618275788934882518235720590250310044528741595612824497677589680792292940023731725129252540842265381635937380049597518097118931861631846445341400426158126102643759160688731059882123204858679665797986708817208660246803599128911149295494359498524246639622105143730907901158572174388589281466605376760225014680567745364875990030259310636941721405355921052597160497637307110307756226677938087918295060407974776418501087842770107466925800554450708016109158474697751336409309934466731625127952566350329232290605044309861766188488948622732740170900060948667668838860356321153134265314714907590399109455082358438549193598674075345304679714912672124984949105702127803032062873714471385873342407659860525056,
    2324286321445853696116051640405407084638490235760253906382630353612749404053893121968784310569752287799618236128277130535459194044255650304935220668405550405818986708179020873083879285926805014884535264254039647349038990441404736145167528096301849741914268108889595060742739828753213884100922892186094608887006167360188544437117782472612986505610694988299464775280089320951647402384111431407235736271135898413568411346517241338819677642556454313923295760769516254069782094748334624784956064567564959537745705001937834190297036166281446417629618897394782788363853738887686643060912795102949556191136496058273909736999450263740561823794549544363874374195815105522950794826569217635422415457305828840710048338135775746292286644742723348371188424058148926544875244858417760366510120991812270507917245523993150418644630018734051507827276059287461298176,
    6039622789822761403676338156098503292454152757735915414840373197265147336040371689469207877568574315952273705194633968659863332587101022473167961741943260827238097972491744829843300811756148849663546598383454607282575059291429520681735485477412147843526778104348190650277035540441312850985724891452325559432623505061283897759357764606338329467048476078586899581842474870147270621497031276168933592085411775458484391792167629602402383268510501834020896881007003118122215735215486694354366704764179750406460853982949324982635599328225845686376295481055496459216615821727904828476769415502040986378174892713776398321010022780653747602672257613503842276662765251274673382024718782246112976293370607026252167727260246230781158910750315301634254569614437804677280559550089316951776927556011497256682836384225618689961277360353441563188242574007146119168,
    5521328376242914319281749861327476095363020449951669324510897615626222548271445406887610727497085129792991273104758868051631251261109238749095415066518720101971959658415890600003448355989111826084163332824027404062119165111614755700184281181974915779503832203917333255331316640464892717875296646183739967056099337944907517969531231327263552598046534406725231110576873624640317694783875912796150309422632185483080919277009401410648948506018972906838660571451701265896658452302602033885859366279072904035760585169362328711387866562608371507531609542896231911735904862414914640175422564713877495162903725334316732284283563367536526723290609189070846082750641834436222897278580997052065724619054424669849285190142316330714965715392377203883080181982917575329277721013624639262435996541505935856964457451899540936281362808468246655629943727951032877056,
    1656704742956824124670251795866322970223681094795307317195953368678209186332474757732307596744606342024384035427979720532269730203061499952015193585821600397372880251070026753865832454469844350923632412495147303795886244180371628724616985960867541797738614933841326932943204995609061404673527283341453830525678529413322821110064632298321839848540669084127613277507391791811113075019899685270146174419779637104517518821560115333797685229883442872603091262311703380181658230353231917791245726919375573062964708522307704735752576823964503842939547139558451786447683305915973711953492621230876549000862220454861510701994282839010739205908223362567792950526328467864849858324094037900699463412524580551151258767306521212091406388863241075732641995489727006728413247940324986977924589858773429111534777052930879126847392878912338024006073655032543182848,
    1414782978272649242877251752777488654958435050507034905741877282461471667234226254542542868714934040636467467127228710168572160497508969379928436818336750411262006748828359908374490591173008349179810972770493134027338120514152718848594713835682464732737344092528889398965316021124485376185432719777944766795385526946820555303267937465582036776237702395427532976811711185551491707922813156176802040612526426614510165205538147869209906706972877698166230127308605351865015036676079367973406588189403393892744374907178163607043772024465384050528313651540076130629797931674172150575675367014276797006761029018926314908564966277351467172333010692019023591018506368617354794125824651990879731230999262741557718732077954629327327811164484973249250877254203521753833414212094927592524837951089886115248625224636773991281193998043319743051651283370817617920,
    2178827032553979376266248354174847536063070121021358273369481018994642379768325994221122787501743889494329088193370735915221614024181215383790532215223543430174547213761613585410398703604194706676158026916300980164233814084199957330608813046297227330730043862117670243816674916934408772240745204809476258138103986433179208388502787358059121323167519355499761522374220444257412289358174830553702850456977471833767432919745900775228266439918294093623395983900784818875834281931205956504699740668190461278392226937236948597177022773994262805928598329766039538680250472542255069159862036925798337174249325764255105930575060068484953260207476838345303858881944980675703480774466798844485833725660532213173097188685202834502578041585638336527456515136766140696444506225938397809351777079612955887359477933427997809713485684525865717656079475692984598528,
    5294718115656405665584766103243026349477983033119801992807201117838410754153293806156453632346061074671376395492164334916386536438237114108595318055373532785968584679554308070217677679466691537988945155179243414056206452300535687186679738361278266074983133972701070047513903027744820541498076937546874682991022248568437417668962557001334262477821394796807447300753507578999376304788050372927033797585189916817308966960596827777883635102265370783153254555530211645848894302438268181468327720585446476312385405872130391127919730007007642573007178364578701324255467316276119159121547708609494187730141802376206256768682522488146934092254133614092124090813790777729673296226365561709069448689470724422205629345450543121156959659213738705240687674099898478038802802479214425801171981578278149637935981199040561472112001263603225899092800918974403444736,
    331494063631692464556431274380118403376986933402006023663948968482609278761131466708979186193942637777838286030765798040398800651622626703771296551595566345448496938726048414067228621665558191896810933335834494560937757132674418643380282093695916183711420833099956621462152038689963949838214085010833512036810952445528567261812788638889976541188794978903660081779840120715845494687316657326247831409375915822464127252491951623576781226142431765517699880704490291651568350462922826325844466500407486691802858992740674121829370054272995528221281944814166114579935961871356316869160498313787692050829916129661755141760521397944104323370342178372414121440930234670198378095050533782815727644829668176855922228937885186805354815085349768418061141787903555456491820784220156365705581432594584707783295240911588986450390847945386306091661829139236651008,
    1397940323772901446350122365011336239552472377841749781727659984708012067541112829027462650133186774664114003203821730484550170610471149790151801305173442582867205608541718948683814840012512583671590420900434984526219099190796168905303362477912447269417544998321767969028256346103845088959750804576732388781268139304908302457642561408488224471832114368068048706680970262431778231515950811437713181582542143805812320872449641408506341226461927894852765486322640027519920068048560375694094701886935980905091867471441870516628619582656336935201527502466042054427376272179843540546103828542324083413757307376777092434476026171396810300021351193763194355490145304964188585978251784234301111130291667805866032005381220115339682719885493032768589243522899508470915150534217718960215658400804755697877766219313397603966178263587519411551670863451339620352,
    654566800018098863207121692503805589722314893198882282571302407722891449686223598133920722091755354661237953122002738805559366364186082994980246087435726597075892823325047886237513506863740711596061173852123189202153150325547647872717843612808762644069769623840346270272277396840663461903343756026412356258898696228771345591939231797979167079873595644165640299590873771637742137102344488070551498761095203273276497647646678630596377481938270664663728226169939266564828106722270165479185146700016709523680877069256396973104713250496511345513214382064427743803023912541769866045780862641092856309889996673829617672021205690177352817830533131479743440923148330905905799269908414495423064018776192331447256081636635758168967888918329388564570560200042640952012740004351105899143694712657817788827652905612614287004293339195874835236465391297783398400,
    1517370055703478205780181887912805859989246073042137508011977367278911687705685102715130788522119784720429268483563525559060387069263095945573572382247639420671729913870276284917139467580708899583692419681309524149018807274769046036420577915776212686259543640488373626113913035227148838168445637353518510449482945531593520242176048052638248873543988849732765260496790669905700048949979011727079031810387531699771271836438302728321067588916135673931865409914901832699012719909691673138082285521749057284523007616105922937160436730748349003165753777865402428366634128911804700744711278839876702704302752025117189731438721914082739851646760017123732813541823549002329160116985448494203010047677821388651746029528366455511443822664644412648929105379544467033858582766565916857940447476432392273249248401448401651225051017632479403244107364208409051136,
    4065204336919471514764867510482275171014584932508847654521089024840106811806917731320202364188768397844729166316428722822538220380752412734545200847968259046278750276212176413878603146815904547201417062044649348141099154713607375556646121547769611915638195860207511928827098646277699005820145001104397553136755191181298489605452606897659041492778175033255216788891215056662239389924759584040902080717549986275162329341268758656487255182360092768538934550775020975988281199314173170814199472942189259178795551894791510234518816672844698048144843264909648453255866772019812992884197921130855905112794285695345839404333177807176067650040592424416190855487081929164455070053849631911802886714805452140683372326136796689615280529077736424734781971978806107125298072656095319617759966129963149679751631607408027845455863934244646271124567455233893990400,
    4735082641027341412395914497670589357321951292777667146935244389303411499870606159862317749097671823355473675690720406125354774857222297911083801443806553861943099946066480867078377462520341404536514354735858056927450767415116100498122488799127757454377334444939744648484216714495437935359836158202548892217427559579337423526888992760769475621741648142104523401427287483186114056448888188395246152592820798806840759954392919230917083032268885476850979547803059592494267490662535309081295377506435152869599666219647889385756219249358441651574400339578617586803385604132627966974398826202677203632851595628625163521101337819316506692859861695019089515247720006072911962860110724951391945517961116459522694640847123904584010950944108655501809495595174427585368531107900059799078375889383737221737049455217907152224097758451828488138712586555748253696,
    123257607960926374508559132206498169335159518072366361833256609236888078382616015480201761752232255936759130793169261484830988053455504657449519543446151931801142871667187316762882237166680306842521813263059047543825599686503459764147060027573810387095342452723988081982631749693435017446062539281933577566405764123512873771485728230572278538471611230946469851392948047157605308011315681037191103161788825706390141519011269860157639129639979428735808407440100994333995440780514510072112124487109233175781606090353660300438612135066992902169680515316631581818351417823407568981103738628517326007543172404812299160538173092782293326329123314365569866136739343508525479703223342769465332174237244176890772510588126529049789571975443430427478005598953377100163841141373840995982590070923956306431132278093737896883604993218984768866450975677298507776,
    7064727988903858420363276373184407643986794169375380594871927533052793156547778722119669811030809106973723980025293815448733545901631306148333022913161812585560477725906327231870751505868584049316118901180714041772942340175875946028804065457063743168337206358388657359746104410051438163063580444968818523869625224432255784057944472766496051196307790118430265980152033621717980371518994555195251066550390413542522897203310379336478788462408125115670907562508422818389097811543080886467424629463248692184409839523480321144829892043332233175092103171430376703992906736340616708542726821965511177585105792010301629451393711354296434275566256262141632141197045740709463128816549306031058860740937628635622394260279437972841242675783683804524484247286873666909892191469948689457673936753968349143595856753647015232813255912923224681085293543409009557504,
    4970114228864715476464150188306470890529012287108697711909977035085583471617636834130233645721542715845703891614807539664185869637019220218995624056538439947094585845312034699210706010558433542219728735306321159979981807305406086967569333721901680204257974264203386012811238888165110068467248881950716097553972538334422157346970603163217203901658387265319639997192518071598046132437629462757759101374995851759620655445630209494993281376013059037571061456273026658699979495849988111571411170687632018945907273698938434436223712142493834657398865290767469390718090980068946909307838753356796128383006162983204975007588061975518436781105388310457985691361829123544677767209248582750032019297352396799525622664507706471802864982860258206106308838115357753802122640375711435649099679719137298961698349206497169684373021770931277680394991645772990119936,
    3204697806843729678484292173849566509006122615313751856352973190127397056804000149171598190647014983566781296659101192455915572761812717765290105069835424842794824858997367632820762570864558391719617774361981088762218455598871546147927460361791075976257728159703912735111220530037850743476051229776417146009346536955901861479244963651885631815893857102341632987039327139519414860590583773866625314449483823818755899333481058141545951893735881884008098706259841886947781796856520703012806202435763405900898392333490973199835892759230814516155709332107396749414304011292874037705715689568950869191555069274675764291110688968438850556622556717188732586818767917577423562243716546683824058926634887507764889386100557095410684656882351196829554164248911922818102076156009766800204633578942110648550467650967322985972172187379421712683274301020865298432,
    346805567728220264073744502005082585966278761256244293727256075399085176599698402548170366682598866380154489027330381001259148297874280848174383587923415783308551750913613554243283736203629783643815062486550733173754867832023465446668336546797313051794605777647992989985717738885153981455836797202431089107568262288882425311261815193431455252547447285221474004147140778065306714465368116192899578181432984827762205068681355213827754171518090041501316074079418547997002304339434031824888310341514896237147925233222496953473389185793280924951056880724338147639903359784570604845911831095354741943323937290158546211524515489273490123040744341973906813622513150905882246692752762622203333414018491860290180116817804177807868315760702395426336513164699014193494278775945883604146767937432194505143831085657051626487784293016239998224627433667202908160,
    5766312441745797764853826647540085198744231064703667286024678345698320384618041271718799108156519748648361297269256029498655437634575633696698808929534339203586988754988503132154382669479510426870407268673971522184258002638952208243124735354021504427011161174442997508724690584436965624411654517613527493141028504104494326662485126736273656413804104018623254537024710209232633789972222761509490610370391643258729774701878592506641622692517410392916296841350250625938469803676834178229295536426853479279351868221374370809869054940828083961276433184995257934243161193896786780137721726567484011659551118636199588366392933834144290831876142283543184789240459575564944743157290324554207248453026405608188221968658233569872744003264654048366634183981148980968338037100440747456680321991344967519517269105908011243786179311156934951174433754647160160256,
    6239437918241936552723596332555040215206698218066719299182008628624725171406696463559253575167685481165004383563665563881013145998109933850988217111106500974347956642261948522655649347571802426796310898521677970050075408394935605822424417086322107503505554007876215570164942274132701793184267313412257905597420464981760368968848333032898410648607374560110345675283364984243738998306633937367003430094513806791977733903966130304327675928242882885039216720260796492448522493339273656289200485108170026337600000932076048910258306659875783234660173910002855941836159683183485171542757276342217508650787303860857193210646675637003161900165502597697811218685228833292532599735896164133570741549746729687491474914363283378755393630127284696442618106381581122303348931849406282047100354247519386656835034632869742106080517391627564541107563544878954577920,
    1064915109726769022632708608629477521331411767244661311170140647267051257124957800240734049708646966747315708628530525752891025543290863066625525877975544926344136493962829599027398172773180690039392259600165184307413280807644821447472988943349940670566919205282233257225210313424658062457096485625319663500267702429502338217045265671767024308176831279534728996525548067926733789020860084274204364739163674519883946016528183943131875320415442466870679904282772030026298459061554236735929003395597600968734547802905912638810384939648291971549785846320511544143982856961036205959075291359591977441676102796910427678894057958090866403788520087015234596836710768886849168678278722730005682961360567601437728913132879858418223354983189247027464240613986647465630469060803180876356639064973111545840785559933359001590991626375209532158053756005070667776,
    267185746444488753497761620692946563373924327209849916668194322558485549868979811060193143895369435008135207303636115549887322669690555111025205814366219126338846805277616854470359916804424582310029575643330087060755370018084278816471394555378049659681476368807383190537585781544205509432121535668397673502682239540605301719891819356774301972370200129337034226446182845622467012494689173737366048696520108255686859086449404920351191479406425458974960561604115343247387471620010107577975433693321934165600794326964048680980637583262024083905769345427389692040035390047132505169656287423778840939451623357536923342591096224957527343878942198820747997434214901511080649615972379586095422787326392472310126592822523876776814059498228966790582642024157193165725168113154292171037191472997514645275820835165343513324749142298180720069979832144963305472,
    2340363400750279310211632369941768414235215195812595403067146531731259478708664426455381442661116705010128836426487401753770261725614768393457081308442824540849721889579822946172687334446483641255653699002501386144359456352379163997453425790201520010514740054791018690819440103189064028050836437331998456340158965352099456031928647152195730998665345641072959606311380106012875067251752176521412559607093363152798820243131952424518193011180253108409353003235043802510624252162814699280863396298903854771066003244000169159970321619011186912457586538581080840340921954558076041093537080534057596247252861473639884900149655344481632152249772736692024976107773960306780780705288450367324472253816818328473842403357581728996392531625188361481150753041764843069521398772517612487366045300234512262082042765799967780458833513960086927851641748082340659200,
    5479987315189992905815512216820575900797628979806156157721348952349648410020647058155416829088787454090834180036601037739246346953789637739477461231273812793164614934877927517305460673681841911582161507250311595872231130293023075804146966939658969278419869773596851029718217801219224171920793451703123810145008199616415017431301020439860409780541082137165037224659357910146716912451109635405205110687135310297249545242575518133081746121035991150622010569102123066122731502023024655061634741712672141434272691751849463425951430785245462721935525235589745499230735424745445263100860156142206996519399123365424615877991641675609478432519916350360647069569029802943890008117818276758135203931363770573982535863411233219965835285525015487797176393525603605494107213663219454651339217500841595273117001427419640635512747490347453521984695817866196287488,
    2520273573847820246944623166255259940392341531678500548231814703539220524431704593799476548536739949097587740023832698410323127339019345553276542184943780958565072813580523253219051829373838723623635876062528546179553563657583044067341479844091185998306474048233063651120126824660011088002233081628981825068844387954483012457253994894245511302377052930398906831285607503961198672451869996763804462601147165053614856933083154402628376950684638364187454509503127054210533358917182549392728922153530917730943811381907096683842867255764273522622014726991549617924405910129248520011928832370633392946403646430838494311493726689958787808321784352415082906171354800059924799122446140333669858327463789982346937325774712364840871640381437124403082425832569197228551393289586588909068758406226809006934812361199029621778992916423270654882361996862090641408,
    5113276792143445790741763283726277465777674220858941108972065370159667949770984087260744987181787829944551040089310585878609562858761762564361263655835995442519970674365022887921979497976790140072944361616910634208470841563421913355085158584522956280750675016714570278667013324385525468017785309323925484721629068757577589440851401612297655155431847462023397757293639450574662985085418504675437975209629729755989676446527476050286845830071925123042562797088398556584331775035129245748248818197172033346832348083787797156172684952479658597790952147747457583914547884549347800048910269442761121634172740430998823791310491723732113762325124273727854205509626364669247127160002793644056201490408081160829134437574858375049055865743892516498971608569065938693861546277904972966031956107264867635227039468816451436083793558822268618486106173437552623616,
    1427797756753850874641548434039469082819308020134774612849010872753089898387689717864395925553964484784438599949109286494573468823138182410301566041670988807412865764577445015932607059930675604162640065123902784411406834675323838995814170075503037458741778969397271110281604960231756340057886353356673292805776880738635447432018211366672538920666124177175401834390852240300158707134268804433265274492018465965476061770386636559873187711891814401833628838955356397200063069668453455638438632791278723633871377048000497158167023243350163197983782036257694250923286845043153604284593378111317055991401345415312184432775951431304756410441159992969553360590186522139252010020453434871563350487702851614364289526792042293091367761347172592994452958022428360357782395387252760555644224519764800317292114139337356649196213078631926937332139801431852974080,
    4223678404291418785812564579738289126549877729325737483155136351844715278717189947718550883786971101094621249040618843849192717057038475640403631344049360331525777914740435651605801131189972385732302505133400795184567067292991722876967000343062916378982348387162830602159018496425185071301155242031039578313282420281886649024266060244889105822822242871382150259350672161458333105048022244102647825283047784261977463923796887807909212772694079505635282951284131323143146805686282062612336160863646202832911344852416970491649225161132789050219105225527954013571925946495480963216421321130277353633693293052526898454452415729182666276806995520946421069522127051753187753153397169636299893708102493387723576152839351999319386438968229993774135519465808123200066566538687458733507507101907661108352015355753881648655572900963159308749042975282523275264,
    3549206648954311407031408295887900017011960248362371208026843355905061803152282992687930324648353890849417138313120041171893749126495849697240477688498460870774639191999229350217450865616534146767382137326522547821372833899429738287890366904521584230350957375903749527172387084789310093358412990068955509521746868855002909780132917630008324442870953720272572128906230879014711990075096251408771085129827725068411893204374019865955985468850815048222966742815045526583506361525226973411817930937990966024568494865324114742625106651362415915297204780200899532052294245530341338815619440821581430879650522577871097213050998121378019870739661380538009190519548490679592639807868470360362881487451606102057769931638917668859529675515469402007748735502855362860474680902433154708344842061881366188409202678759444732997585663704580937655719938663257210880,
    2929856308359402441140135897041662201104572212644162027923554860314734768471327320649645435109536891471708221505942960450515693912304765454049653768608133354381532642444072678956895578995617535137386378705854353369988667409183926587820947195974555967446001424862119275126548218074811697556807149769991515981392296697175296093652246692492337527434730418768421934802177572209016614756400446960872949144517608053317260396979057614144677231887164272613811175520256430296028535762194440949101510825486315211565709654956578564218745837626007651817537363965683473136450298827857204558496586500694864905762665120279090200792171992069195217711041358535307406654526344717939738879842923686064392386368709131037507157601233527340723935283601685854363137117118886568501547012149179439811269402180288813683200233596734343141280237090582560243750107578370097152,
    6901660470301272043254810025482890824217109020640200905233069542545598912279947416627128899002120871687612400346640014341786540102449449412240998184518264402487246262832961459403560350143385195248876977973229343553660458215065557519304069280266146338858785987980664440887943132586405788969660903176053095642848598445649032845642487740688816109988731575417966625342668564945857567823711631561534744184287371417444079184169362204129373130285516845559243274044894805982617719928911202833637637221005012788072024354850957819440724929558367026685319243830789011774577942144830059752196617162728641822162333207367749744450072788566094025846942787607325437687888860893854067565762190391975601560371474552034029498062345022652634442385258146769428601969518014095186351567814649564082170011810700385199976536617275800562937210276404893653141499405852999680,
    4450288664877041762963926243476244966362227379503389947394518166756715965153289623508196431182007567419620581655946988333025274638447125005731739545400601857277346518209012487657318496268675538718300850874914433464228562604984726304610208492508005069849553847050455643029730427671532643842853436953298827075759072614426320191801890206571582461297187521875237014922615683802106937461734260212347545113016101727798403645050564379224877182799331034811561245664031031162405383895472241923172300812610508879098183017496917622639905559893837851900587263467288948932033472462450727058852329407590144932739570581545266243436677009978287451658112506440147363543054727802198526122164068018320834355067824665977112750969691687859690105984804487212380041192458300480715518227235600849264406032325244513036332184248745844270208031606587614360950146673468768256]
  radix := packBase

private def pH4ProductQuotients : Vector ℕ 71 := #v[
    6133696709332278344995758200659004610877964265882725464032496556798781866472008201869980791409207311632295435625493306938435775039512718374695340903313967157159,
    9936794613052259437055593441797286928048899794164576239623997889835328749382989623728280582801936455113997629396090650179423844781628812287150113122387482386914,
    10297196490205279818123813371385068544570362149585261005402794373326326606101766486526735437662644706591501465072130767664443748721035670388647048377589041779,
    33592887349888020018458134301542966357212443101335017225468488494958045578043465914595003246817127996593025247076598687358574682488811019957969695358255712180420,
    65448056371347477632310069740214826953398577930203061284395286430453144679063595812354163474464582658777683308507828602249932847400206942923844100013754348845298947182317758,
    1922143344838318899383113937914636937620207950013044963699610059809635095247916248622242821881631673745195060481286819530658265547563504783026681983928964744009,
    12991629571798583672450912189511075237497852357045282173378354293808009213253082413644098606404168203857457625058363337431912925998964302770963460369386831882341,
    12586164686830979719894774015599285620847245704599676355606173807355004335130792445392340925386159573319348677411571906777575416002633378892696997168423590714537449046941010,
    30229439022892259340211478077414903207568377319235266559932279031640096998049562948893315341176947612570228501402821869073106247698544888863552488534816224620064084196347429,
    22643774550868553452437991640091483925688828499196303034614242648232199303853725585201386922632921756556832626915699487481949868515286909317504379671528879103711041815369,
    10087801561577780121184320100164396441221030912670266280807641761058774628692007013179919488719644336696982694554300020222836201528514645824631442710691924611954495503475006,
    12586164686833269129914420294021612758267056581286441470419750383663303719573792932089815721549397331916546902382711371057211635456103182985714612090005180687497112565337642,
    25187425223283062424647209369184272887381346336099792423338505207798215316209958470702444236676303026728381432889452752858375908391312459996833238094364968763624721662088593,
    35248809047857641774403862959427839808960306953093639511847542095073227988770759209013376801910611227303940671736731365293722999452062876028062510152686959727901729053747635,
    57885035671997094111149781462040679411627193553137620525812030648599393144417421671265826448076342522282701640094263880266385726230015332211967635001847957811088170611130819,
    20668999376301191221197558963261137978443460593523373577866553873470185770378716611216271859098817055645850175320097523819193276127686151917563384197125757662373368054258591371780334906087382609573670214163602620210422114170207884584790505497732676675372846982224047075839728579402034877506039994208912751476091350352218110403297701873227422574254502740904213149982835564289471323565405411630549725779437646039107918660403533031175716377008674824826098459411379523828700363261887510897807137844566365406931894896542810374950734310493326643562296543647395903456653939495773794193407173132372261233825676247202937471647627015987523107701426414043595137663615159330945934109635238750803320384543406835929313691521906606437890277215737808221684768924684334810516300285174830990606173642412177895116136530780512248751906012328309768368669381544770535424,
    22289722084628841029529824705992135824514031088684378238717305518575934767012645968377472659514008813088598232039015002942416808511265028214852294841032956035559994453252221543788523826658994080403268331531053251120041916621908310729473300221182515673912371081143631417732810899448898184560184623534195860101487439226235503764643179414340346118685490981898036820810318941621547759328507443100523324082893824933016570398107993379224202469326809964771874564948596164738830781497339984582709768905832595540502012045098861510068809421499597525235630466298108102007019564265426627158203195181600458269631419198001325982042395585090616170418209617333342460751120783209142035328358369869802370594236212585405008566449897012111783204678797624041680559249845196525783059988091670907801480297898573846998744147228569066575005733542959553899887493559546281984,
    23644024621725702055117680234283805938977945056026076502754289820240469788265437551329681476166997520078250987032034799928064189685232456305103395440375310939740304770251607407749871509818581714151929333341970181548696961491545406706096844349820027304491249643696035421757903474884430671558788060430758581125732293265260360101627648111527918746986077766505254587501975182452586470157353441610642925545754407666990620507076380354643281951234977902309874473590960566167081876018934070394253798619289726673483389693524862349378862348009673171011781328901517967280543176040907892672751102800999201337446381314340197111796460545657789733409025630964269440466687457350860890915352363780026001571234234020066082456471617821904590618908113500806962011375470992989172746388949283775844150342856330117234557933446488590109215551106320415628094535865494142976,
    14813114635606229852075687282842899684484065020567701426033008847188668269044988260682048569503536275863100916908688347522898752482542761689881979317704492282144299283589766091679630096580901456876974470522153289284164674432924187577918629834912949192121312951420485052850405525016045980318115886110042107171158545144240703903727759979987362392159798147792484327742979867346757144411278430709021100130721352995702978817594335857702551522012410527008991354533210111852738869077042160340577715084866313418177150053794093715891663506832148720752520027088743396608510313883771665670648725395819367628712212782158405302304516756144390658958641070738867908080196788989518213324705486506180894865833595679771536461806835953236419327970969149049217769170749978474595310233240543281982481579972229385156872748056830066650268136979437029438248938350319763456,
    31134412424442859032640729527630011476444671315597011184842366371757879662953410669226564714825768319955447410053880311791498048159809777447166956994195972291592821581927985048324254806928741729905009296243137405018698336636830419532856480956244895288011534126556876521954569047317341664709661005999879811086709421322237239323344794201717710884316428019814833711061348918662816868358877998630693634721263276416195677029388117798857509799949721905206766721243688329796778477388227701737087750572028701454639030818281026262354271000817596405691181868778542361231459578269638538173563369922007349569989488936164016985073743223777263953824126818748503880783235024636966827776124432266992487713781412672123282656171870315464586952380306541552685410391554114206655031473505948105947649132754124952189523113104253030992259927078451558982958942380045107200,
    9607203243696158246287347892678897817960239304916693004910953804790339935696104094598641520854776902010334547078885866671159287259205330807006006112968284769049203687538097134767505026318652371849041339024059406080694245083763529236781900704493648517562036236474100009462919189945242628433981623225455857147526125302811661778286860817471827366831803622864056427609506349747290387007785209818043068005292104630975855460110794117373978837145944942477303874707350404476745000323167317959101976868666744410016120896967791934004514283162812668573460307161357566754914926004424199291395143923720880917039795612497994383532739053827260576886541301846286196226759511621051260663180827280542934256957608459293803587487617111004999569929388241122779824155251418902689381283476903440926769146537501235041090480712562058424228726193535887349803473888281100288,
    3594375586038385950303867809414015946455014878288215130223018959027776273460531904987225307783283145326345169391683091262048468497908489003498966724088797574304848491144342604689514518267123612658754920218600390903221914648228590034415181857215526634606523796952744799379618471255827131180475229469523355103420461622657111871662401221546552994415897805742991337182110003758266519497552647297931778354947869072064526521654804628493084542845640083439070816116829119355029376908237272596427375536481945221173757422530702974133948930556676903499131421185741675324191953936866532671375493467826131755117712321456997241832865644598710415708858303558983907051461178975029238517443647080384959863400949583748800195209643404942274965326637276366026033828574116186851440445780786243632770353676026108837192004364217294900360379795293746294547313629044146176,
    31358725959425072090782713474989284408367766433450765907555129263041043656997043068594470742947856148397534807299241841808267011043219418550454697962370547609700565165804617709439476791415246157507192105590144584967923399209858999088409443990528420534048208955510199562586090309414758804287069910223467847559092567659301531490644333869208963264972606039907254827744229673456048611913198044984509011439733358259228794474187054889893142038098988136745256167686347114311286475266636893356782684329270064985119364836106623654638494213278776488031413354898689098733226275106812453215308308508968233811611566829243689951820267954428769584325496917085171094943777544161062789356319275141224896818829656521959794959270406916285851325793353486638451747453813205614762771542546701531332856287843877752161356557143108963857054615052762212028928553930169778176,
    13616520590675050378730015140410823668494165922261532650362340153702412589867676458746374209414598871872912221320271611661868834654158894209789243288579835318836659756289498031673128918362973185721015631235806485117493246341925799881247967872399960153482508067229869392731079152243813320906677144605246839479833437881351973503786459631883543370478651582310837929414022297733998745214523389893093667937303458193356591835730766405666455823417543580192247388615630685295190506997847223020310610732348824197726525599861474518335641084920174507670164682585456428965218604421676762878856929162010761137644840019018924352295029199411078179341216989860933116952235228392857873042633008731435339359459955657688841907867760358446549287899706332342111329003031432037846311622485028954470892569433341380486695454460809591790112356013182447656828649249374732288,
    18402131195199718303718233667832073627717346265087029395476409760973501683004652321884239546962266814607237811381651285373548029342414892645403708799221301065837221907202578494781801426113526934979197028870176905276875706153383084397451245215450932206175797234787067177827183246024406264971242048099411396936189012302089989282749619712198566203344491494050607856431078653772239855249085919954760512773029346612829492604821569518521755938627783107307091998092309665119219392388000051431514495519223044837627059575122843936275849175433502462767794481613542207902048679685887013428960669647696252169273787489154222436446781342117765105454450916872217517771604470046548266835140775032357595188508686791650836613686094960084632140154289090351410077268397495720738150701450515827788840803204651305151755990936887902273584333686435315306168432216892243968,
    6619928794983498068742998730881745047947849925033178870821563017506801293027669212671429340832600159875857739216232155971418077970621589928662881990388292288333141297521807099909958611217307301317421258097013931777264136438187448814080416151218073379143307281091711612478108917184751282162158032471658748504604951709721078684844298831780231650561584835945296041181229041416483301799105524916036699758732212284471236053236525144207784575222661148405940639816735850343736073439487758673547322723477926815196487725135043481109341475926242827080644748242671726911890039135737231906559173465037924621848168481044490669635191860483983308555212673068401522939282736732937411604058231332313498051829065665042005688419972491834541679279652316381885931920396403503503734796752952160903008874074169483095529824302102897630991855607193375941868398983923105792,
    18255906331120100184709397805041903100809877294900325376400933787808791999999425776907636944132843835848518673541950420421983369302346837293003453710768000882571254270323449742924202133162085549226223474019905204796072692760242678510690098348423139280805990964950574801697132017817039566576586654141566269929992484692572518796166434203469412989668919175878136002583135319485267912231377037713253684665790232895926568513833151419834879588074767557296249084485623081870731027877994241266938210071370822486304469617707147879274269970579067308010869212330498528052792705671514436857665841537365104162577641795932312983052143146765269007912421733641800075001646030985996221514147050556407669271918726532019566611056727319657632703180173907734415167844357904098298931299526942893616147796554690495924456576427101768016988056392759564476841844808834088960,
    30767701901396674682881662976446431173822998435391033586955291748091823588340762904284104694525443347438561027369042523893628917376576266114503388674554899015675010773829519430056763095917968355743841730136582639908418736778566413948688196730031199505773077798427765783714266217959631560974739282529107868905211626947443315927355445632201690753515316074588568583757825163670910926615514854239566487610803172937965831195795159813642102080731536162078207025072292353529569555559378656561042883042450389300089533025556862384636354142281126910472780188065813757848200400369842625073224521411249022946475092030368155246809964063787310628257761967883479120622077931521375155917262292807595377829095986893849088821686133865084390685080048670152580486275527254850849684704714338182404097292819250053774352512903149530328013751516766010477315982630705954816,
    33696792634555774403594266986538219653267154782634282000628141343703365549605186664710316282405621350171122306415577552993833979613932619016521961745491111344349175732827098912884156222096560282057270162316650730162241076351549684106768555832292956298178285329301987923950032785235767049249700712690063210654326974775264374494465835844372422539007833613712271504350586900076424747172990886256133262941809896278331811683902757780827974768426639804929164992530491555987386702275821833940128395012974279310090610783778682622721117574536907563549909017184032328643914910708092754984953912136072780804034316479002012278749207017430044890288708946521956531405658714656154869071133248079819509123242101759072683943268802476933269228533329022537141261792299496788256392946916287277915155919070003919226277497943124985412009049563770413275726661369171279872,
    10185212523237621494908246727092949554852580922705431094708742810213143705132577035637540048300567477469143489929793249350511756289429625376132190179451597999688168862798463167640440482611683700595777599911903491396412349735818384335075816749687033241001125441361390333451309306258032749499158429659836942206642718231110820747610240108092325395351593614915945822365025336116854611789487781800416896458312726180733054205082062869363998635961643610042227764924958320613649605607430908913913715647607890569777427498216143984561648843857023773423943502371884973149774574385759546337393202271879262653620029430486490910846832015334351402252302709781102450605410890421555447330380119720460108802467901692916607146363748491360259234067113209195018693943789374309810285140006205106714879062122136190209147693489938237905081819013301050251879354295260282880,
    22811078799018324063403496113375624686998021122990361487810165679277933339979615032816166309686846643385995285809164496168958761672310029939193916089005406712593101931912520349035564026942788693930916117855410917231460318258045201298902504456690788070196452179089839549073464410871667585069074136388583098048318461524430835075231192797459886669372707946349498454031586053120139819605077171267818111893452348241640368191280981307194245620574723575960242236548505339203956338733497718449844224273230989443087786814980623480509059420474663435722431504214838000320067914623908193104310304636766510877173832451852052088774562622228219508441516335488187676281299255923269572090958615539562149997791260453494826549450893559534436674683653306531110171714594820914599981551179631753484665096970737979130342514397607632063078588405862670629813959880632958976,
    35947583736350791335274342032765654876812525484941225750350045140635882254797678731841571234424240559348709806274665027705711256210436693159559423273081835481560103711169240933393959779689016076856748999976045183400961563015203710646418643728874427547414425599791638029200027310608026060046334466686940772432802992611790162749425392843942037057707849177310778273090324779060997508021062658247989017581360121074937118285282316336368495698901731773231702672101832648374664865309524481157408506747612844968516065242702721185512244308814079359296061770202812412561231130012261411164099928652581956791535706052550754655994018828836269820402918065133982368299681694527568363412944281903024389726746687979788972730286041748162628198470376100234020327558401739646477543343678139433460989453389437811111158338147877586736811173456509070390642557079926079488,
    14028400050786880654518474567458306697278002489496642068802484594412782601915725848245530671558497351403957460151044861545600520138417746592140514602115534286445067721404046261767441133249046294447918146271808097585393762655487116592816926103494788023224856969130999807259379535386780757563093674713450450708587368708882410995356023020259980533093183378332475379968976837679635385468633875572691870082932205204381399314969432763516816545961222098308383506206723749229244994798750688792176999021679870965609529930678413750574202195838196627079094615386962342976505916849584424761339374009750943150924064563711446249365574443508098380676096708299372846804204723116646790994838979122740503674292679356989782481339407833397097955163456985252275919414810246487604728470983632922170950393211994675455251668486542100808681358778450342270244045060306894848,
    15543473380881462899227151681767026460866032959155741933309923575659994449921555294020210590329360737315694336432746208558549701664071657571841762747612516334706983543596214485996106982504838204704562444046238757776638639863624771962192786675567167369663248030198699933206744268734608463769094994458286160816715888045416187866866949171640837747745043292176015398010261548066821551591185845130014144796185516867998001865022004602638369840639525960406238055737179772247921197489785607069869960219160552602282282751042033663353841559992499938352932496433605292625034723106682236063426319243730413252083187309264944398726698147759147025175559209463656229482710627812870622714978286807014807553797683150482257254268598289790674651601402573026587122859719819313467349427712300382816645754193182620300797249290246577857874782292680581738458507985603788800,
    26404688809845950461234025627592548338818517906542859690521204790119443791396137365574771085166719715290375930282944177669430187958902708551630638468288593596270906352167882804737994680986734542146950582380675228704998391202866951257112461371260307215209119579595057001836641772945775203872605526281709617793609241657576236428076216059691244483542154048669717252346227217108448423750878233183391336798181411878570185112086160094493968200852613796148690486168737613961940658349227980379539294706013222172911956051413521951481491359141807381400985459441102269397424496386130719603015903259026318054283554748481200334225988705745753300811152330095857550063967598543963550604886533581649288866665330019895142953770706899530458607368424527447903330088195333997365464659496582200615094193209319478438382898261556708942788801686280568020956707302125076480,
    1730199962609286022013060154416555775901584807972386607936127914184605952883633056884653962289618542366830855087575830048619532368895067739188950355529268126824123230500824334791050292435014182517706773985804085767260965294556080231498591649183383362378632603769543397455019740463835412942413815680311941612865075593021530041757693404912093479960557419769100192843042389225816344218274372629012150978981532492803456045805297636521378434100469621405284383982532001641810692112646591750584353309544614940877750942528661693730804941427456030448018692881005526047810635468861859961423412567748188532657640163540256137876606614871580109285900953639442790061357684772639386287520011264579843478163171938047762785789828578516628711961787327365864404020685199985779036275092142038745558978246684355163929224084026589578435215234201092188495099485338206208,
    1659001468570903939422733724475111361432950975225827593507250050242934997717248604445122296298829096518732474263767222817413697882030693709065613733076338435886593600428347725667004849632355627760043094775763194872005154900363587591818025323571933566117742219833811776062429966698463211698745477916643559616827621591053446692991476489494353001952385749148806533459502670350250931360837430967909267222911885158068726077539780912682229801073752140157105165527096495211828990287498603036571122723846629303548872498400263235002186209787783588727748825251916609951507842990776093743077096347225001181473017434848755222350005502161753177573310031531102019087402320171903513371535171415301253527748442447846596028753387292418095321407555148253349153617850148315267509833594252723006033075309795248204791862206718562610603289672393856442077441228930023424,
    5506782447358635429259099659597643247631146287595261784560337805208780013593413100340879840601029829311315435136828061662806387544153547683080873711430496657869046969745908784559707828548552884804441951147462666929061574952005278362252796516415902264820535642660911807006809528961492305766350162887622315509441610465115880784370031069129041437548003331136062798682999548262041918334432487423050580950231689466029364131728273419321809287592324481012846122129636340915679279387606543566094452831947490799658165129860915896145015050678719779360106016583924259613663075911838885368637598987585676406722471615027600477612273423782460667449217079432084384920669040305428427867742957236750524672795091004219162502154141851131921320690736507633104781355791665553074310977898241754615666787096311637802120502245160270225649136177211300026327745776104505344,
    6710266669133747715855116847245697962447635957322499060171181547182521852245809917231221989042956420559301290709550433809876005423043073364843453292892561494228337529673645245655049722193069513706627463058725392244664045287456052297536269240812423852792237643721166201274554814986869225532922497886270818576369243241196185518423791016454819016665844705705000602140530317538892321736081595916156184515597050812792015223662190417755781510821152001273939612783725249876370629789793888026583400826078025224058405698414527545375068016548403432702367659272404559785295523000852027052124837776866562828231042496044606468296764159605681607180089654157103874276952905834069455152875844908885484196259450904296723187329378527289599884558821532112456948171792108665703755016839327366892271794037318223412569533019628767605876430917610306927371164943051128832,
    1531150409385614786197983716903849569423635785830136941540210145210782320056511229140552874667574527770542435734632173221962319088943741346346087399250966116016093506123601036281697530166562401277930842787528451380875373073976855317524694249043583068966628984149340989131245257485626277412375140795585451027889646508918355942372696230576629985414911801262843780713731805258711170739248156189861472360642497655114131756149666680044968818661344020922823114699671488572122723341471192607231668378578160651837060546461321420340537650277594818001108011068006346693791311551826634086169504370272612827110742836915348862597874705211248850610394526926901556724814667576788683049070123648895138445606939008319688942300186144186769153112894687191035155358780696140471320964857694430753354425347007634398383514775880885529896796174678550652370193093754880,
    37454235739185723817961092031294123035213402758437347107308159942030581572954053871046319870262380065544450567574495177782017614311342384949767897148650363416837168908071199787029173839529184834015563842531819411196110996151754509941890848295527276701310212452059966969758030589534630315109047229900503774020163203230351234020285664877073438187894459783360511572639528102961707906793225078263367715476612033232563770771724024445552262865180434376124973789857190131635308011410781354425644073021754960817079116937244952932567388208345861013046614103774315249610639387816619322656477148009304019540708588022009796816125362899360979590204990125161010833677085770761958614670148151122432248487057761921585367526980914616986806026371873827971481583609149947756506695264870829932369385388956795909030660098520658326746970083980240730228135089693446373376,
    21955165720171330218798539703607425623738446556501164361843064984730508226937791544951703531968279182111274732276219816346707006038428393838652381730958505953639782521166338013223911102400900046004144272894507532511512025539242284788617434230994369884065507101828250777635018427648159096365401713103756928753964129581521825844580026427816934992872969141430775995308155809380268027492078837710467717237866427616473329409692232108869704581599657810319815833244052573374236509736295977174151384736075544585547689814682465871059824874710066462860773366770841557396905216218579214004641338315971804375834867734411086350296985776333785952717938336183625502663437580084192429035301404554498358882476737203958381809780342929410390342271257400591041370054837802843052962018385903277003331734240977072437163853516029802335753415899241346936445559520960184320,
    27798801257593007963045562516163078178785724492165101982135825993081712679031817828185390313313610850890378477926622230490145118718672979908065176318516277042508085951589503724619577040342948702716114168899242777584974896863948606474757380366664098797736762247670903228210273750167817535146488732204106436208032885820942877408296920742131888192777999788884964367525710086755969183372845055465716340576530724253631694943926649960503466287504580144936954853379593607063871317325407659265298187083266870336429658462944792699854665155503942054835516485352797426767860571247505363371270851967693174709857694029755330208186982520814210329057120098399720298467738638866954052003395933274648780958456106453136070224950513369862846097197275915317072567915319876385156270497699577992178907199156665595713864145964308934181300734727126284341245198340622123008,
    9832282353863873757047182400049088131524844076871683469330869669447774460131941093654839500423958645804453468741636979711424269658694257623433662274608337393100585663524085841978133737215808265117407056567153503311209601873532813670650379311317716742526390185896594134170420696674445568507463459660054692691015651556863420832216289410740966680020537571250140239497781093616604048935093919163790781803345467808976527861608478923647442824485611039992072259254913063056214807674627493867503396296930683274158538865227409979183619438012483115425377338594252917671970410808681847672817551562947973422661893416151063613978806404204723121677895571134488872166713141989059696312134416721977445986592268769550335313672821604279092314263235290277607150790768993924313696784005865291750440370577848308038579054724212300973080752528881792415265406891300225024,
    9831516778665269279618694158022360369758815997217756361631091748560585861199766867172043386549681691492336019069119770359942754742936051567608501715599612997101663739238309994307427515834917086170984203007714084497493649150230146253220570998578208522709638137170720402935883872672510139312302060015489176414588569637251524756349868002508110187728206506947839465045698999877057635548637135220095146563901018511494641976869549870332475084979556236589987988436274779121622568410893609757731272100042472222179255817261882777452764449939252015491123954179973528667009420908886010453405457881571569238730624519256139794878497545317414381213356119781589826166771681225293759980836544496422934951835083894468965254904080117275753385845959401513987766972921008578336722021581782695075253032495967519393261062693565574551419440146518333247786815240240365568,
    15975257796323593370259823569335701490228976422910004738001625391570190892373314550489461997119550671850800762402555019654377578209425407661891983602367424855683736123893693613741218009834077726672374065850657489124980176019372596277028638322890693626828535881634165445837416616958885243166037663181881525578705480305603155999278193568111149965318449117536781338749675227030358825145492444499782788777366279853794708885403935078464845846239170185199603615465274720653964443781274432359479158056561222482755298803311385994532311337024977206335823092934142663038058381940274125171767336079079719805214501915397561796457752384477628906181068690587115126797343099765264259757826037222490466924012751979621459230973900930800610762955926072059137325884084588441831960403866476348088090054798094750193987321306490770325769089105670101055897146123693850624,
    12431410173805151409931683961887990906804501862702376269539182076197383627530896042506801123441129793444032644620646669924461718007243886693143843118802202170674892660783111391957288205880396510363425523210867924856363791674396171033832487271116965139399351242865338185855467106778789128134398232963964677854059899424434220448511723128780383525267513705707693274498628690255704367235112806606518890061444797411056019139962616138698442527836923324684250331304541177030793659677753031555773567506696275578868965000089287402182473589498891874436573342423963580472672691076360405843892231913620430497643851706657385562575675843416603672450281567108769731504735079101154913618566244256091208692007295077154457732607962387992234618205821462326346589758418596439789877997702585394803875969231846123934989140999419058947158998182233576795358800040165376000,
    15531224177607704406896236983183372909964442287603276314830596361522927301845647662527675486428727897537975885985093491636846902701810699750608024428304244548849585715226548522965269364775330762001455666444795925589194711212200008450735466430551494839791848402072506241381739642018835411928171626994451398848961008252400846236356676747254128806282720918475428330551686779698381760461828666168885927358473336290183577886025367800558028355044179941639631930029826425454632979667150607498437606942403416509617361911066203938194438372554825036318931872938754752541548624276460216716439749366089404579858881274417784294805983550263439449594726876879164572363925499577663978413291745690666594831277982127426304906600854535574876724521961135839167213279705776629948784934715725343303229237057449791117779839665112344126788721855974176194034593824591839232,
    45573926360154620626790617347577964195018467148389971577034990264577206922148483751954866429343593747531219019993053271332928840361169142462764338916655527953386229197826006802539451664847252546552299415202631567310313528488956647187891317942862938757908383929609435310248025412681336239569368573829008571205266920130929632848921813553021769684324297752215895190094380034704355788794687088319468451737869881838476230449484448106980429244886046466913845242073788544149332872403303818361186731490538099919171737009216743010157833538269700027793958499121862400705310172463792138957559832976388465324888418589588829396312495908194268756408491357283711697392639023006339477835940422490875857908808593670275245405896092306813560340219132281246375461787984231775059566006766875528669361124159933823095634366439882587683579439256225772008811321294298546176,
    28051441075150715372507307998756734331979910295508102689108326756757602872673930944563785153565108879051350393040010882049261853996817777793451220948593396967023951987690412064012412399199869110389754529333471596989396749940806910666583704097904746039876307563486359999470628529605759221967673111491578934550647620017414875584712029920382764129915744792220028015374101051502073449837880371036262559841542707225399329179744989802465279370540270757502472024102192543985364533046053425830758172322416992198678359432737237099309770042263344438493065294324530245112394485589904751961359122578265326978657084762454220592587530722223481025656319821704407206297074875899885330926458615650085998275881506107868398473529563267956325054407747286398912024907920951185346963581537139738760625251431632451425733541234178795215316455427236102246038606324168654848,
    6522700743989232750276023580269551412782847920401594107227434397910860706737785141290579306767152025975955862883519530947577593761858881295127316030292868264444407895404411750770817757638389161862708390113640213556474629319746680931457030465196754647550249237019014061931216301164832748692486998712988139648823828518201517938842250721795002966009551692928447816332403962530525741282235936242083793407902542011195936008810220284517458985272058454698142427470771288665094283275435082422346407986666668179369031908814713826146307448893373916489562813862717449561318090121934585274875743831528995059208941986386232628197875055418622886801165940284543619124415859485661312270792579959024796618133628925805961880635714408654593094650492196215940050434474390528708006133778393149577205944569157085430708825833718383159503058768957257277536206274487648256,
    1657470318161516932063350787724774895008680890073260585520017419267051655946913577065345096501650563794801834273540598705790621621917420920573017919188390802032850020742638871140275603917438820220255796895369883594059957089524169505181888260057786255921392635719101336790615102442447767503063558558744192643555621656266201166458073478752112142844541730793288289371364229222373048457967908649816295831178209034048580193631667378564952696994260317942078111592737163958833649121944807214087241336101388931035124619433661350913219624854162064433601169177065271916082315067197679162560930882956385078433340818246082558404971999833233104646831889410795580089347371686762547655020488114714198921026575422359224298734358569160134378836102436888091825714464624664352365329878556230443084686240975539432219802500986596976927501437129636308381557928629370880,
    5767078016950490572246925638765268156756600847939483294715580965307115836403963031479910362882191199342418170078001195143835403882433994954914065445037305140060269717163465354592589414799898910567427808730361197365349497127358280224656796569871964157583102487947199303158654279281237690218477813678775175030017633115008675000543952182557890957622947698150142493307460635504945867646791191631579707700974773733729858037785242080780101556075390199269769037949658037874965780422663791084521823679651486535625628478131770910468838861993283618729054267180566534789431289876673280225018955725369609148340307245556792405732090318600703134502372159348069785709179137775326085435566746544620925100305010627972096896369951538687719373019261340248932973462603259839334699635935108571493601176223544232904484136481414855146151932207234238656298489791727534080,
    16609919641015803710072652594659912306609486151150318838574841066306860935091618163234554060842212431776202510420710174162131453244680082464190997437859233619759126586639435360358453785827956202798992124164676836470915367142464953806543938799072332457688455297741756809328261626296997254385695929867191072391874958891014765233092767540630137952427161603336313045087635194268349391243170207567701597783766860376546223128338407527437498283107110752554162358346469873464598212552297572927244162673625835557304154763865324650121067311731533438559901415216101455327743774331212365343088406607404945256079058667284060060967487711380196256419787444347816031278534990021823384432168671912130286344981577678190299012851266856507557913221098934291619749784574682080867477820623307639347150234364905016725952244001734759755896889797232191096477700280111071232,
    16356514248270322561128392524765626064073545030927262653362579017948444187686156457534962066592504504595148901743508719590786150869413149789302334365895010564347107600474977064139963345370622296837679465738604266930547708910597386546047873494825038307540358358426898090923192166528635305620058771411480956128010523348856046447481185310262854590863395469663590334195457979280757197299118236291526829053070014316831356811353723077325477904485659266967912881527873698835044662406233175704850441910609946358473124999165118757240222404547566886306013942492536046796607682382095617010707167791664039591502326990608827111472302058273148180770197783943997362819531392710031249994964685290492940232797597407840665629555573199855345594236715058004838688306415371261856138840571297331769818985946229887708753278963188215712855849609905414212175281966309965824,
    22503317566758910091550748680102326082536774399516238547220874157940463699830362586584050681974181834144739580391712698732060135010104334635485583108545443059092241243188521856179135367897480063038065549270782231246518420419138639287519627528567376061004278941258102200302318431308019450589207697319156924277382422017086329414800074775131216481834217996912177467293830859611558185545469508513001600362627376348972735793318349262775725781705520617688571332856847726053376045090740937820032330639619761136120104459076670505566290369294362173964668542226240691579614982314853213644509014848158020575501133282222005282907876580682941400153775027302675594455592113747102086057491838379229220363097540070678618556328647912311556781285148648506799356166217686638327300119570581723199948684805607699464791893223586972255087046244514519297515722443988140032,
    33313239457003923821272017838086232120636585007465947849625404054137437587969792606464947061804312423406371167667010922220523034067568790049587702687585336163825800372443045075843321673283145754433587922955478208976038661024149785048390474154200352648827820819570373183002905463455836136759123484641721730341153376671614655105098115048712411115324728963445762960722422492254914447543047591904720527142266996286836783161488521104167859607134535308265740968316802012624213190785686368982078810636737108705345925540326216327279707945799246099263594714281864154023357578673269584407306992981558008149907987250272620254063041891340551406865895434613390248591511065389003880567075960487472414248141074390255382057655619118351689262446958422142382891849194971077582236603333222810059852263584429891769379579740756831532670907685396626966748492340446363648,
    9499257139841043956720168061298630460600060774643025311155871573923877500702144998400424601381638105182450881558280861123407141615063578217154891845871196076170097721824451778257558682063453799831997576102128907750828870257967698297968666815190583300428951974313361904308954631458686676974875711821165279589361253876878140942051620673602102723472866205887244415929466696236499657939142235425766586686013291757563078774703767168198631004307835613262296279723538240212594513328949580213262460847215486332072890175634994243204714924730842508655080579444507446360999972251721753882868722088819266289092772796214803759292643389227010265238153077124814439795083235198070035186844042918373881819612213679008360641059841642677023051144382813179566123811416111237617824109857444213471112630901436190363957327056861551064360441805914508020392192819280740352,
    18254375180700967253915123836581568592441040042676135020950058533595328962039884831449527828971873709681265935531925843052699748734621799389929535524189288176448438827604956074489326199417202979753325458009940189483587719052322213275254160123411076509944225582256938142707734670548671063558558932325935662588555723556596730004925186299579982494277903351718966875808358755619984874427852683698064590173128228294856629675581311118631408658673856268036671389803149374139134551648239047234932591862641898990640841300831604472045639099489378487762112311699492048143269515474197408037922799336297386493940575323348944731176497029328769411422179387757417040940962113374359207272061726521279928154467183218338179422661726262486535620977487718756208201576283655185440924726792677648069180152785452645342523273256351419301934606484857699410775430613908324352,
    28578922391181484798533530031908253707781878171878598685642192487967748871571756155252134341997934016159002998439526469813613897853301194506143967763400802724354926413533342304045610624907107573043378533600263427744791589666139286588651948276340530181283448410749992023649938112302957366974522767142670571543613978081485425347901861058218696121202016582536120734721869354595742185422701762525663825496165444865417095484878442342194820616141119429420107137806212646404773802911081279498799109841193162961222723057728508527039273340590706101252099246564871153140170699003177237095893320148287530357851967825223290242450340143648932808448502525772556721407052103919171338632411520822657976179734218972238503597494071845386493995453822879908841940114418595359005056227582764423282952811620494049635616194852083875559340950790498631103390287901354885120,
    15918605231181155763262515251294036493490214866781984900556064746177186771727224766249707153406220101302322325554887056002315344998665292390279672224773761128275990986172871830469442777517425249323237271095808943158128682292110250985228786537451897846949216635819121516976088886328241724587214170527763495010118468355433484626592156699111494579243974177255901122180934194915034508909281826793100754267693190517151908785976057327799868751359124951404774577164297467539136205581926519319709131771597100656981841932723950430990401486756444508675812110008475340497558126968101876707596299915317453396193784854887835102374173524918666913764429391301078013751800928431562478408883854405669547204544149158426832538353312041603961362111259529492636095809391517714527088494503038832023492965732831998983021107992935285157605690408577513148813714075628339200,
    19555087453467314619727648270919346781289073803527221119863260010445356856994259400880743246232089716471078644982315556780084865068480778008628810477921733100645990823728081458606084207247373150356584259118981466444706773196713943691263968306965416315407694305170982280553745735073035263087201571844816197166900982382282653241924655120280457867738004621976298078223398727654129980229839560571993369699749009267319002411988390418948494947897264496599304508183033251116468933067139357404417325015612720479924966907570308592479407010291380942786196113641111632641131219324889303747161027750209128970152216159532166546372509152603952740380649504491373927531475392806817204057774713804038845881828458768545946263036400257714333381193901242550677297273333052718853897810427019640645654217870305932847894592939730867752083122627077372979819921665890975744,
    19840647004829861089794513705630739660795275284665597370259459930862958786842295105652765375923679007047841638570953358952297340042705120562088509144657421926699633910148176278085373068738759537540212758907096309499879431114314358222475556959581005645708500563964134528447641536392711603988170488274914454565706233224418496049870910163851654316368185077970329319399634421210791347250233210416838580846303245494934647939543959256590501906379726394569987082450411907546873643919851590871201490161921140368204848956804645870261468382843647705957642329876060412342547725296181753305562878227176728950799532652869475507899539514539379531115230419826202425253766666543684726122709664581521065466011219400080331990474933465942391882426626047071742445420651042697644116232747499187019625337615990597803919937718243278153704858390522447813186115945793323008,
    27940432670465894672432892913414947612577587611022833803313280041504700567982642144989488308347188097079489299160009306168820695180539264845441616703565514458084751810644406216845195915675110943185367250269036482896447264915297497601200014011973670330076230816716006176052461247807284129308210080176152854398815754761376096914239891816238247180513120610447889097053430646689486775697904377480878658250961441273125456470449524377516970154591639215429232734271760145654524651852288467447502499416858880794911139711682845267658260459454523036808857585357836626660424236087664031809673945216211900090393380608257154131769779332745381228681345059351292292750037669450440199596354797927151382163145226379166437189191810805238219883549956007362501187610534596806062060536086081443739407129527847260745806447368188253361739385123202966104976973673260908544,
    14804693308352433771436696216505673490969235774341990349388527230015370576469644986921582879299579793475205406319125904896869354475803738726056390483772091515127754592919201992727065378895808236791060148168917248771502196202868251473740851175407942693334410821640683748712238602908207093830706111570635118445730185344587226059178174527037482911365697405235444246718919075188052814880263872984076906579099147327082907177582886970668523925166416158078361650754783942106417933073471511746148800429624208638477539553426620653148862104214313617975456256005089660092247354829931333775965608367804828366915254929967290470298963565544322029826785286104503686788877963200825991443280874635848417978768414182586201881679528494027541410989284187076338551038490608370446097022824351690880557091894709701979129487215167817216141739447844138282295891699985022976,
    27742148692458496186330409466453376729972142393230852185567936045846812600950331812681293951229629952315034756724357305334691798720332527321393424725174261518207555451105488245568479818152080896250899613539226770742357454470973464590951311345939169349796077249156332898711544173647536917451910055544187720027887640659128280988152627197238302113588560669991674450544237200171653687629938466433137484956774444305890655809266654898841027747225864306128961036848864194278528543424918480777527571300649108154917940602267453354137491641366940955807489734460280020796185765423680520362937492627612958720823892516199972355031937740285224777331337049643740549802182804864889293682831121399300509473572079436853299200763745123893066631252519383733829677446300949727127666264385776683920864466210317875147516799098089163645937353192368070771372909411503702016,
    21441464757830529204782281119152731333150214893508054011830338148996250807662433772643889521712101464850292688991629279133822713877442050594573461871605121692873502913376633084236642261708604547110822566403555438460472994710476492348745426828161259625301718768911318927970012385179311722951684865488464680305510880461195478973217866979969937803499369366086448562157005126876140432025825672591711572459009279870839919916692952407145607906998955169396461276090052469940847539623869711378513343222769785851248970540980658186892406803247976606950797098039554599396588168450362445137497800323991819724272086864987676387588265810094851486002095780665498206820335343005809128589125177028620422976530107189633495435164029712460612416777335875124446443270937991461821142256763234246053124074830522766919170739179407697206652554164452352392833652439975460864,
    4059079735284225408802068613754104117918988357748181415396612220303845813960314755246329272780532036833132464332268190617375904117245362050281050552942112485167248022419453577204887400386888568192001315902963849661348038685769311892805787611284894624659549158072931992756819392135964698634280070332825166171622581467785556064524967592296311283451905636711848334810822144159447173374794854159706230609190131930659025588873084861881866788929691054365900421118966922565107867645928535560211310943742880085478841863960098409159998302718842616780688188627769730134982505266521892064743687563893057855396154534459411736008589575309922894715487473304202385698926274232226055298402893540912160291953164067596039368075341993843456686386640085461233185511138959196986224776779043469180088811177465043796023012155134862935682199322413393744079500164435279872,
    11806700806764244116276391038534177830548827317778516033768049261446945909358371039464696250618030068817891686185859422026756486645378017155400637863035751916001672593306335557397576860547033187977821818156491339107614959669853615298488043454592445912574963558764949030555116625750704747849770202732220679135628431965751218535508068931607977607389654227759436591149533842014561115953714141995043135465613317656522000901063285540236673963207378479495493945422588331482749287400507473603025886429142458851091640855865633355704374650212140017302312569904279308497441225047700160482854890620669830742469763449778077374519723568773381581409083654962780837755840712492922827502776872733700635518085929977932773320303459433129309497480115666524937606138519091032326433399611491451094453757503404364945927607469523504574877910343826210060585788383286001664,
    27528553210348782366553930878426286574066412675728909524120486410276930430143830263989278463678742455769400364490193638459121537714998693530766182588268355164419805899691844924850697713306022197208133777943259504445524587971629418418438800384480523625992873294698322689396377470507097545446299318964411987599318598344371378758230183477050125971281703690463544924350472419170181748620003253878665514605677116329775495101859692479354069401850016353004404352103669122115409590752096020614002415591990916952097245973292308347053367647407402682859157285698895366496148497895109097331033565503869969120100270081292011534545094849315198425375979261043461220553121486735615705024902148652095307232509327237201521420723782600622137644838411134337772915456700554333491223618736275735453424191682453089041208406080780808078133490193289291924600148654873903104,
    13116599982001705438615790873951685624497079823521612836846185809120292836898202005507884037085703492526562387498255147901142140890108651624245897581166568842534453294329913078803105427095935777375926701776224232600753739339067074081614375675750819457559438666608206943932936314992415334123320532217958815100867877784911472152534808841876897567462365983406882648508283008790221976902962737476607083939738494234003580675210994453281213983650193042113209782897927681367764776438382879933991782157582767288336424471290920797814928610222716242013554394848899013006373859410463149414363225772309454283030706730299415681092528749461482185036031141451876629194265245910265934931335000983667903890519136999799185843999787103728915219888765972048606668860033419707168592080580355076443759419052336717186796780678367084405176457350502378978764013129267412992]

set_option maxHeartbeats 1800000 in
private theorem pH4Inv :
    (pH4Minor.minor (z511JacobianZ pH4)).map (Int.cast : ℤ → ZMod 10007) *
      pH4Minor.inverse = 1 := by
  apply inverse_sound
  · apply matchesJacobian_of_sparse _ _ pH4PivotLookup
    · decide +kernel
    · intro i
      unfold z511DerivSparse
      rw [pH4PackedPoint_correct]
      rfl
  · apply packed_inverse_sound _ pH4ProductQuotients rfl
    · apply allIndices_sound
      decide +kernel
    · intro i
      exact restrictRow_length_bound pH4PivotLookup (packedPointValue pH4PackedPoint)
        pH4PivotRows[i.val]
    · apply allIndices_sound
      decide +kernel
    · apply allIndices_sound
      decide +kernel

private theorem pH4_quad_zero : ∀ i : Fin 75, z511QuadZ pH4 i = 0 := by
  have hz : ∀ i : Fin 75, z511QuadZOn (packedPointValue pH4PackedPoint) i = 0 := by
    apply allIndices_sound
    decide +kernel
  intro i
  unfold z511QuadZ
  rw [pH4PackedPoint_correct]
  exact hz i

theorem z511_pH4_integer_point (q : QuadExc 5 6) :
    MvPolynomial.eval (z511Point pH4) (ccdQuad ℤ 5 6 q) = 0 := by
  obtain ⟨i, rfl⟩ := z511Row_surjective q
  rw [z511_eval_at, pH4_quad_zero]

theorem z511_pH4_jacobian_rank_lower :
    71 ≤ (ccdJacobian ℚ 5 6 (z511PointQ pH4)).rank :=
  z511_rank_of_certificate pH4 pH4Minor pH4Inv


def pFull : Vector ℤ 150 :=
  #v[0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, 0, 1, -1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 0, 1, 1, -1, 0, 1, 1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, -12, -4, -12, -5, 5, -9, 3, -5, -3, -28, -3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -3, -8, 15, 0, 0, 9, -3, -9, 0, 1, -1, -2, 0, 7, -2, -8, 1, 13, 0, 2, -10, 8, 1, -2, 10]

private def pFullPackedPoint : ℕ := 5610086492357776915766869919063285307698777382820672705738450495231013875185798365531403950070477450596886595043206982360749844513239223922645919333005787807296528575269217185340995168364777043406719258829060279471514916288818710757415938241163390830823596764866417920032

private theorem pFullPackedPoint_correct :
    (fun j => pFull.toArray[j]!) = packedPointValue pFullPackedPoint := by
  apply packedPointValue_correct
  decide +kernel

private def pFullPivotRows : Vector (Fin 75) 70 := #v[16, 15, 17, 21, 18, 19, 23, 27, 20, 22, 25, 26, 29, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 40, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 54, 56, 57, 3, 1, 58, 59, 4, 0, 60, 61, 53, 10, 13, 8, 62, 9, 6, 2, 12, 5, 63, 64, 7, 11, 65, 66, 67, 70, 72, 69]

private def pFullPivotLookup : Array ℕ := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32768 in
private def pFullMinor : MinorCertificate 75 150 70 where
  rows := pFullPivotRows
  cols := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 105]
  sparse := fun i => restrictRow pFullPivotLookup
    (z511DerivSparseOn (packedPointValue pFullPackedPoint) pFullPivotRows[i.val])
  inverseRows := #v[
    3979974162596393953620210253330939116249747242374238127502918265265821050710762005772983033118808334316498874666053872959989643172371631209273516428911684959083094213328068259341323988209464903653200772748236876737337851694081056335855100152412517725772011636489122196644743278442918461170679299154872557054451150003640922153645776370878792330686119350036662466562674768572413702260614040520919479121076215404357534736410830014176102522579375572753502993625327107770155575391038589042847439759304958930161557554799030127946189422811739274595633554243664726190710636513748494002832536499958428422048056310405602682037382269678538416650445751711145266232570939315324527580854682897227932740580336017866013005358767987193411014482472299973457538542332251067282584577095449892552094438878264874352696372606227055415697255453226804195632804,
    2654940777113099774898106966929153476285696716565338236130473716143542471558197105045654941742350558913166804531003661144759694402117475137710030017439080295940858781839976248984260448773878373010835577813305778645720711255909924427827441709519636414417053656060361990233305608339707777959559672510292762219066168400445124258223326242818249058571271564906871010687196412082018525306403070336928581556399872490611094602473886448766002115130224397484061187578218180549622209119349414405783472664611476657668406306216234971233668600957475513569602437068235489944618581437893486149588710200540574105305227539019592369821191940173358681312837405624404707586293066272500495771806284747725045222086544646766411734166387211881239751503318007774496884955461442971701047754747222158811689456820701112796819668065971897074532722862557779837592749,
    1975365062859663922684862396442494737299496836473684401341540139497687335837186422265011584322783164259030395171053979542311825181799195071874776777908164762307162244712136046799796419684536540902211409323313816294938623133615553719799604684261886878293783925081198344361744950259725012827123684653347873191327586957781818620837538490427513259235087195129843643422192473704560068219191165543501584729307444133119455089850193259775060198712686031168764327542219837804149876738443225768643542473157670284236950124798129802302983230407992448169527340279830386389198713365637185481016070708833111035019962685942948429289873795120884393050765776665501622303017373379495880006346847339744709122806661683804406880240422206042267434046085370957510333155799296541048587187728486592919521760593432451067779281931269283777682127330304938756548003,
    1661339809648662382931993205027063318841307785399591774520280130900602977736203074061827092394209703608061874029367430108749841885673884316646980259086636391556246741156041047154450163445669042716087873514082731602519833362024719059737879052267145269657475645816355564309159982263539405462492077342284383999990655639363399251540756864024813490487837570687533164001286929389991151463089646093242684497946794268368252027191024914461615003047684123795245883282363322147153280941312614096883495217282908627578297622852627947504880734364041018869326481631116977951592378187176195585704409063974364394627081297367396555071303009973845162349044537591001086173901255930193202609635423035325356470582917765816008071566037107229896577543254467333505010466634954660928091599514499116668280477696428918703536371993224413032143717546607243853562033,
    1905040117019454359275480608822555501828889375897744588631477231943561846193907121936627117206734426861134446505595858151548896854057938242282382834908509773649337449623667870526256807331462026065408413285883887796515425581249748730401751253309318722113658971722568225121933956168025927759084020610395781389685847641202902642680662129448226850540377712286258986692556412481181382921622074588561116447354235781876113837759071741231900193377279661660551079594675344726321632246311821970838848044654506167091380793126728581593073417544678540482538912993825746351465655687990163923829482084964381773747965573580693075985439170172091372094104312899739576194767586627647147824369469367326316578087823892341348955660762479105807872848252325374824833594051772687542199720355163050190284905172727952948694082268025643617666683333268293264870291,
    3113097354965015566895817408218794264692913832174774860136751707003736027562488317975472507215378593071168481170030212340688419366545589626356895918522159445626048184140394556574410889349656522245716201991368547248386345497832603941308897303977654952483109155719367570934002313279557564619173497935834866080889238042665850766399860529000254371706856003169154676094533540556753016936056897634105617015528086799826121515289256031526357059958634429931261422189034069896093565721685567761536207118925975900708595285504816552253705617692608737101471189164656530342754880689064520405109273332120594045229166648081880422208441451358838910229743751899287013572365011940572002771761037281573070453177834792653487873452632315176586368844457203107615477742119344729188200802482560172436788935946499883398667074747476382361701363505762806668463028,
    4509848259470925967944524529890470200360731220079472953864771559717184947437433087203076430035087836100836166493517650648844062432313577570391175583306802835141583018898448101660442477555685733835607141140519022549892638200267928786338957743666821074920791441190687709810296387457684620331645000053957947457741172936093348688315562444493877829038321247545154621382735262592977751709663267261972324828556040977055115502770365011831323843185520961037909605501973644195810968736515501849298585372006979883864362708203238895919715922750679985647129843285893708103634460795160822437172933652393021345266755884531136583791648358799032481148683808169146922480233753432986555185456643320247562548244637643678378019027938592771136531698671059244294620475371581144820459711998556407075451479196685482755999069550330974823576544328288993286294082,
    6779046264349820307161990947953143461123113635382237081435644139488099535200338150385340659069744183911633066239973443481911294344606927765052336629772783230165271960296561983915568432513155019733761940051224128363221604142994374156622961099325266461462414865136692860821913260341361044083525306814213212681730145209278933000030568459941259374631441591909944709075842149891956921617729326830811327040619718117133819196582877793403997371403099306900163015611194589134125139239589704299750802966348043901170567590923212491697925216669486409799775418912433696989625068236600952337698692284122084410019960139491664632242592529988100858620379668262587126088174902010803327650027553445410576744252599947488765969700479773797091184982334597268048191878856145600070734149533093336512618168701850810444523785254015208339573207970672478311685608,
    4764689152317355783603114399867044789490858000020506611048170399579309354798966355890251817168813049241411257648673924101475437955439155187534047080557055743720694654219018339910054476298422152338916678202056670407669322283594562462026416049518784709108081685550418633273102564872083902377670831043549583687088332849348993893533739682414218236208251573057585534894279893761427546197720392281808653609609617075487310867953423334209933176905622300250450533427387466923729869033017129640879800472947269386442062537880583945636127929556581719617085441370943088365246366563309776316532148216411548228947017542370929851758800122898041996481676996054346348153711012964044928630878735549700311952566444001925547560999158044541715708403783248309756075996895801830846191713946271153915773409084850261293228987008504227096003795614967270733780287,
    6296519655766264401358644759986380092795000283306485166368999624745215567253745759741893460731253348050796534623124039346171719316891713874361436020142477175763458231324623901640861108628692931251640642015654103944662521897360462137129260909043448691712662321776147430241020011295512633971785673127746651617619157993991163685574364874636762176492861564721571330657069701937646953171128477500202415887554151385885179072576202325349910843635412788354097766330901866939005013072760066283980691398954762078626947353999246643360858832039536372013184145600934532188448701740088822964114788679816773189167562432359275110857182063081353916536542653642365039004470513697169808729065068654935494016197023106575633459452325328767142480871825926022377064106018613312731558285403047353336861890220511001213483481523067019976958139180957852304935082,
    1514423338640143363247169904017912840513384304943189373442969569878644753702832375938762967112601935684782316301198684792203072348944083377288770174944662986628202967967313587161540767282104336821889312369739121117196148448550153734917549054336320907667377369943086955689331837811382626423063708424184031158897212726301671443461400992675089188509045090556759409713150599503718668328093783829873353379931520038247014288680996242261650501053148043965613532040275167181502118370818342359201308409577326451502903083163694823773216644654541991540304595493736436871485332859408152152850970273642216639932970286616444012189843764208900253185254101971651791452774771625868671808292755136089575371633348162368755999368289733004480643369716822343834138946694114985726339853101075245152694335279204887879289435695305099616608603355362839310107693,
    4110876041985249297230606289138650905528821494707047610547725046223569755506310165207514940198047179580803767925268248815744101476899203853832631279783987857939905622541799256438702411738304904622679735395781988868691910411409323191876900018767597698596685627543504312259379795924289172826395927844130623636582510488722517718430462143302326240177948965183253774551522756645594186402418838900874785329893886252338726575800317527745692462056081932960497885487898899088438630946869360734730613688876333947864234589786697513608408836558768411399822897932657269162664597074956824163378195362488857286334690863565708281901583667593839706890707630589179880075045292077035980070515132673804482213766576266334015642849267600391124060980693821046690660479556785484876482012040362265705397549101577920777887788634943932375252539141231985991618970,
    5880140273461828225302757283665094877464634990520706207808213248775742596336840989923630394504731729457491482962887432675694226565253741429921123178842690999737916310939019533954243096171913189108096011201727399834960157507466803177401103089771366113866374451797047269038025213609224450008143430318062774741048263441427000223646900946508923294894845912930689215420045849779234401125946318499476074564618641721235087470988170359249750979817466637691181919707272945537944456496325044671462148016955149547915189999753856898062958869982145743945785306683700430143538749442902185899082719984577445375970761907423887386579861411265409195856881691624835607323932021913284881952306044661506173907286767984629291475301639561960585535375104383331232639815923122126090338898750841553623462380979186566231216792128007506482582612647811327132172388,
    1919662135462674870292777954751300758545057166225097002850213445329630195891786119915949649783516653613722798491431077800257871874520786529252545144139673720375958326314921475246950864202736301213659392968030468354993528875066622922480079274732994390492841846266753006893814969206606398876795640724017577567983189463068480015481151001393037604350584962757746168729317750462692153999250959524595624301272384818243827053460313233395679880024079773740972508886751549996357179131445573221967744314207171436867425037269036257102226700687483055874317785701739064648884839841445653217062290257532402110726765013423568908515532339283994838571504431851215623430922070131164249606902319398700346170241542517841771818312889712745739603532682755072981404321391590655593063938712062143246583747347802832170187969559589972703281016906650600683342415,
    2290782889251680829434954368955590161066639219916347989734770523494630153546765202005172024165611633960321460791878870605257122386501682677123626883254013057243955088215737572586184899308520786158768135000811045388430851246493324809379758352685939406794708442052453350524197592609177165892051856159037753975508759081825342101682500431973771899076765083333493959153290851865954605635925322402192746193212155384927350688417957355866110738608508315657488429094751168303846566139740871777626479021839635413562430026149852071382846305804512040674246068526696059320563240516184583007483603431140034148895668621175839470034134841011968099018837315069717886796334899920221812576749404007466665236787102123179295267878937236772056694576365218150674811637364794977494665511088031016051679322011835384580635429104263042632179270109851654872373774,
    6278416204360161340910541211109258761199083495672491802566731061357436407846638140419082600743290971828301463946465258475233808111469048300058358716693630426909167958527667507247790397104681657063709457981463127468930789685548429251661914792571095333303643121674918253936015097376555297539836570567396317738881186254280783287991736687531610248507047557620146996547004298545917139206722281279792961409314779522370390897038357212529988693414839249048912727625636215458761439281131919466023199601326132258283168550178095527691124438885667952143725356843650829092246881268581483173282072482428637487717311389685557819191453216817435053386342040668262484387485046624847843812611983104291155418227539711150469771370636541072447772666395907816628367235608193684137674105845635188063307630682563408647644186034484265527355997487322115350726233,
    4446486179557359847453673873402469654792817911520066960210724894302599591442535894573368149878163708335238821180517708395012652821027530984506878540223729885398847465075657169533234393390125650082913767496106357166974946154833214827251127229557622375914093388997127655714797745856185362745743502721329375507165841476462918840291942265152206088042978802216164729578354209377006855328372377790837631637188797191751211254701446746883781308218277207328817470757825235629581759402863520012789915606041370196281936523298065089818279925526334896380567032601991327974530600099180735989811587144410568183901209469056689714165438708866526800855963375433147829352965093292759583806645145498706596023361584693258628150694466010143727637331075552772913217794711727760586577586728126229172340686608122448862791273383230524356371678398386420802657178,
    6416977236262728210545057530348053843675165668486281624637950853152768600854240041934470970076758022910937278899909144167851111286077710654342903829894937044823074152782688045428071039662635062378940073455513847863320964155761694683599437948205009855282207268497054422905600909657928195785056626381949440584810840597040663988580766054329132824821382366252233285004149899554053349214052126555815262974969977191270071390535917482741452087048486848823484839737556674322577614472493717594141696388774707184200751298792436166315564909961151439442478796373267947407100034439933100085052432502882445714498104659702181771196528932806364046862388414323214623742458284214374128028497301978452133384628180379872256087610483566079450127904909388572704612727186406013878754768345055646240067484278057419969620265046354286310003801886567540052726463,
    277818350399273536926576164814521954580309636526762140051865567525352109478719923881732789398985505425912758328432896894182975295992597492374262605239332741538895953213209653000145814223088784802993982791329181191279304614420853624763706187841710117720433009193914150978305137879250880906762466911598209035892588730212618242584295963495184132604295896727997373754585559876383137572501845056540091292347788569960895779036392275312184786381789305920244349123821954567712075775373425396412136345990975277948115451735857044735731509438166971788890841670415582062500135027627663366878551850155551792409116984917018522358505600318969776759969818048230302644166482226368410676453822829165269788278229578393764409957305559152889756474696699354471299608552428559148154368959748445418214392338072867351401999190423660622313562577090627625814317,
    346750723054289424695962941229294960665792163250012382092902229162832739072270282294692801729862405399729097294023421955233108275647798912584168643916814812437430847290970905954426666351892982313462142208992496121916381243488237181579227715744397435957981750422384828867905424194387745352615830510021904135626808895541843145759077431837621766292268027215109080003416755086717216550520324191256005819041430862960278595589270109412940545510560520435678151888733345113238082066025981442298213040268785316351793756033497224727752384280755365827630534112300498218692019113005560524025961011804287867983533965368210553435386784244249067448879345364921695426788915758426084393643433196886009094415417659843361736112688068922457574636296715329566485797257713968564903896577194009829554527333747560519341540570848267132734476851659834608590883,
    3807991374252889824771211202614228842587015435555627410004749392091346858354544388907648855381710550919599858214528354498321006515161581539618304712585613131322174896453454846558904037026101199375069203837469018165656592917815589969579456636395393330892684110844841954257094781436680400662397558598402789933251698943569353570383075306963838472366717781967198607225121658339573256570540521380275374426643945823557845677149729465411280016826971068155009529711869166925850919640511949995863863987044300035153092555923682905332037861802148874200815607799649587217060722909382187596563108876315711400319410779018893892033635841160868588278444019935961455395911497798735625556157428985452477480107296941393233194218159179919795723165000012975960805880194260558299438227986289601213261257218021381065854360646884744614234543215210155634327901,
    6627952073783567779339138298800473753120949310830382545166988543443998484906357934610657172721931226000618099708325158537265534358551284067370025210866969747499273538941127121998575721857474268896963646469130598710010673573702008471693914096925614654657209451712368829439588760655052824605557460818893800628068340317667664217496411766533642882542406696301511821171584642309743692534526584256165475105346301449125258615806232463225137529786741185630559021264393191066810709400124705865453499078813191918100232993117174853308417803243926644421975912719871760800144577205354341455537847476164833878398895767944159488755004838459301452425203050403129442880759966319116841001894883071635944309596209302017004273040693452150625601328957300582787942707830659361265379541607673504303724523621474015707063816840153547529704404003991063818668351,
    3978581589409694364377236508240384814334059400727424380744935357730090063566735987496802818902348457542915722435076928424354187501922085915796868369301810854827455872988379646345823335084007455209336405067834836840660654211404828959571788532454479009788891021465904780193053172078456928306460183930325261906281638665389609618244303920657504847945849739002547832954808827143914361878518099347327551519576631879823109280946100717096013645631065599120357795558077315153259814957558043750226124005192929689185119836081672545000122758702908121792160564572722030166190302305433264679541009593064924289200346025455310482649594537316104753879657551966251511322588059971134258536369121650098535701998025170674801897885788710230006065811509765127470259765095709579442711445090350569364577506986903802800650563803758136109241962570512317500366348,
    2953647725288562920793549370570879251694710931077307791455029795731612686006957369754363442506117516077108448878521647667661463028261315108580089798386241498841420034086045401096250031286665261979889622285361830761783756691969167060225239727362974763177526306713445868601266639344864771793243055471988776191174753911625848702392092333399231573013763521273625750244872071628432848632883648063500401878202870958938309934981276722636774513372160809191413410135724524531514284406446533961739320517695391530355072223043678046253088865894195334484089379998889831287986974654296152994268353556013141918541592517821100482982232203290720931616067842312688582528751259379693125115141623057426648743530846622328991754770751832263157833942124047982156807560400075794679071934437993230012356793614573901729688019781574542587490097341794668228117991,
    151790477161412521785864821672834045681892383250097935113619304024360453979931653199942088713302906614962881959405960787607513661805920579313209448270138831425066940971441941950530079596665246550804198795679653802812570975586542049967303842410034317342667901964818576729440144893005971445630785695224566646630634506041250134952153308245876434718520410162958178288636471689624867086859785798649080103342767100285807580107520497660719297463471760970791073426199560088682946848820645905459743431545766186519896424304677456617115074170682444936576452957864876962435771157371131129543548743243674906996824301065351390269918518929507253306470687327466758570600029050604052628275353075711309818585491449570902115884647095863274040714553702550227609048680382742917810887977080694992626354658739039624560938762493880142168327289579464172768977,
    5847414803615477851636356749836928172136378884797653277553258973495200601608210457106324936945132089878436664207114957640401277245393269682986133273104470782029994594536960642566295868270850378823693613156601056480305578121934156590433046460313276156658704340252584244733630676450861703838442822081082857655204085337932075014343598835171337363855586068823558935328162791992940946161411879560569838152473402104954194163989008487001129643072797799101855839038983505637133226784026789678544898461296234553784940972888318044977460332762870607132035085781426964555618406204936653522851719849545317412978196610049730414425691893715402104338424247178578357418628521693572813279572508012396073044522691035126164708914474010680181493028875673935201187225761090933002884218847943664776412483107397230384814395116204961402928623110747036955187754,
    984549241764967314383649679873434497206592477351354885264903324858048263504605705418585206704658295068084080133627512277180121171270240507024507705627246762872218593841857628772476607137638712490665498719126878427312758434156126796992228536271238198591541301572220542138985820151352213021326937924008292879592405506968107159519630861670199571348373438020446910042116570753638184437764117180950669116713851204764330925681070344991442757218491647425063909545173369876696018762315779628742949761631338787587295940700272844341293205406169957575752770515113296102461086051173431820263207949107156096487954298238332914996473485909619064933136324458904338072506661075793432998116620396843389945671877723805389834127514049466959696927647029361972950815655228431949432590910215030984258449011654837457918647600757489284604569231006648577818736,
    286173789510987801305543157310330356490129076664203564183186254086703198808002201721518800111489873704704614338903918805174941362724894553901576343238956611022752840029276105959052694460372641077241856653553551273663520737241280431490351742114000097199993612164653152549062051668790287405380202300006284842440706903160095486081840139016185483910387009488435443823868337810747461961798721493793046602211739228152142291426974115381971599612010647409629073342719571549688407155505386694749158078643768773698926402606075281440772930203395681293370144637785386490752855749530929716229858641275345562807636086477830049510025703870843848491754050015489040965702356832081112206051205448049765566601907311975524518100892110285643369827292493132256246288556398280046876721700526139601256357874464875245358535278083540784476015087800513455982561,
    5397613664879522392439827945395142578914083996856720486348350646652419526909132344068822685426648088411828965686680651629050132088450926015890281202138673931406236092044326867803324813503695609793386897276019204820296534016165618929755090589286691048724804749782099319478873598958421967218618092607029744351676661996074972171927020072409258914285303740842971123580812764354722623785047913850614338138091133188336394735406527103472493968819987167941624713820846010869166817878966443041773681339413973720312223103956459428630419911833410389844755250563324443254287165443032954933771360516324065757080645858144837528750348978939342514034055212261436701594205575674995324945542985066552852366217152401204270806790822818796963636466900723928935418858279272419500946477434024749198853565294336896764129621825695682641887640055262035182623594,
    3220325490205774738006076644696265745298481367900207732137008491214742475318527378951654345749274126176056613440210403986049920277565149926391058342817495595687893217230622473471892550706833442238502256599975755677861201988373824021387425926835903245681515544851353895756448576034272991788136946116942514467420279600866767049499329840093234484735458888692705015640426061448115407669636042537613998638342107293269620479361542961698338567203398594332380202319105124162260613588699544476618081089696660019885301334140974486967090641340319895114474478016013831297506877042698595111778366255286495768577808215174250224769965243418263375546066416379309227255468371958731639598825312616087962618311651594739665980114446197903441752002747182099038864026952247259567974396007198953441041626569547860269515623387265268767953008417390035055158947,
    5091943850783524316079339162850653100967714892406016323516828378565367821565390743751759312030285310815859906515138775932371465001206707529532802408903361996978391203222274369638983166811936274203663661983963417250701764644974514331806543175114107647125297237449448373551932577766716603246912402768553423614707950912494850746316252467561422808713589152418515678875692655530205184498783134740831985974523901742312305020379299565512589417875770720645098134371756344059020953675555036399691375379540236082580096393908316524068963317293931763115912006030476778179692186466821335915740218757731672814925374071400526081793117764317574788898020905091607424350743701730929724133959816344331493975019412254614006505137048177107408427670384905174766178001935633164109230065795090145974684774139397636467496761650457174550155909397817854001159265,
    1041644742348828205177674061765215557559206905712731650469630549999536594098919367818187311190596671357238547066693093630795191786785019038833266594551179762501381576586001990117870532991065900559521433433201503149955240125796064493333192313227905245174732978828544856644789662955330027816107724021181753519073465249439858761700284158150000297077909684414145711781103237005342927392950137468411548902001619830751299822238249619911392078464156689240492407511486692192122306779240474241127287650145438130706849378697201566745835384369834957966013836114573615231641164362812287219975488891271328959440767281418706922481492036214267103040948265783817742637309071364753097742275997555521863319467233449847592050557727627495056627997344509643625427758349175408291539859333488931809643482012437504824306185288452962408751823236900738245337791,
    6648840671560735155592702572680333782762385749281611802133562747972374507751993850221002579101996802868667911104102016152478668139619762079890139749671973463673967928555377210137724951732865135601960309394898725008614551828617708801197298333944858794318263872314205125649519755638081355063282132375156563068303553324647925840045588131460833475230632664564510390097945492833071204606718312450962929232491926879132944951753980133015994086455037134767284851806294882945810024748057596757185502601909275191749997645481233373249603812684221972811042074612714828127761231167794761780390077314593797582230184193524896566077108920383833131627514684236877674604605136919683042733226736175740885601758935695978017300392876240506002654868383339133215959247534514129005026314229397954810911075991657672009531022322418895187099595201517909836828695,
    6013131012627459268853887071623996526291115884038027336182620704299656461351567347250141652428282628252579447607025813858397450417096455717896760470253706427091512299798270943046178739190921080204965118609145870930073994575604240817333122226438573969638694505353552440843608260608022689387957379792766422433925355223692417519464326180144010427084364693172881036726892124174497975849232325576865069294551306048762577365950683679678080352174335014670312211748868143250431222330483063482183018795389459482911793147422902527196409593928507305706310174174969925447985344773589779914322806073286232448396446281817323538491007605594200203655652687106551269805961774077183662974183455258860883716791783064723432298279894718790977904517905267947478373301620392186639115085115727600696417685827561534223672721942029291694064910092589976793387008,
    2415418189303103162146997390348501312295747373708469710703420500574117092532796988443055071490518270358239546704879180186687653125663421416528695620106666390562325569510978939857612935800691889792917890823103960443414188001667069406875580537352024232464264879630873733567164136787388146548798999266803343595100171497642863083428510390931996172887370468728086563647967350771252287670212816014718111875114843505294509238173766681102183192748153195943533756385313137355598497229299170585850434996981062685677376592903681875088892234862466715416437160038092053506623247182518190757247166549774398006126588133798683133027543057503318943627804884072066459817752516523116208698720939097398355709518886914404960445937252023094952102912146014723921328945431124591224353664336036380937659923574927752403064078021206297907681982047363364355581315,
    4087898584431676050112905854272105421682496403744428758695812739373871256645271643404116031815453997186017929888281042735047729454084955760300707925385392812925164825518349028535748184390996598806414920786699569154700224872368123533672909423418017364291076125023260864886885266257322927290145954809591332268898631240483470358022330429841276718749682820884202743963129190255002860041333423526476332758671573590593242550050273048692087206668828709492570539954100713080715831738509402604181167627844195134173996367357357019804058377524337360641112594495555681323237808446650435619212158650507683875018421874384218691057062388600660219949582941042185969059118229400479893575127591483336009166200620518047018463310323085844161574824723659998438243667257951846381789187964214422054163004987467176571345440113539526567607311542080680505644334,
    6710810178287528227640434679731930496025790909191851048472547089330731810934105176091840856201881358006285645614524514003904593196329240244010519181139355313656163986202952146635932926325661021080738153460553679937757059663301061815838422581763708298342174168934735746082151192822497809449111715254273893263357291443568947904044150600134728143889358722234210655212244297277698844998109458690876394279102427830935568671683532530480018677279326069687648792150336439314859264452071414599674668206427830005250074366595229661584317862717243237043991686575780742610549172185773252166172819656532662171721279635815896603739642884881744242942673453442628045541305428902657926677760970128132029200207943760914610414809015045022829895878503241712711967683831732865813766036057417030557946451880154552297298958722093914250943066092160098253148071,
    6417673522856850909940491671834979832809327600057874136706872033651626756559377893927495240014837183819152602931249918953974683430155694058892839452632469716339023218076962315829078033590831444634488657288958662488173111809224124098253918837458000571897086763127391033342077491619914290535889405975346390166670186488355761112465236589077328002313731621781743113659454446883843769179495744523001573688968920205939318372614205446440165149451438403888797004679630232380659903702394604574370293469056082996573143721434596102915268784425229826249298424132023090955414895521152162644488785260401483275526589857976734380401906357989420859262615657166729117595975335904598875100804088810467258205718819709650039842343333313686275477875488189581976986103046838375301699298299147537298731388301415371988106127308052515731818877059942813074990334,
    3478647816016696872809008123960449694007225297443035172055915759610176995022007789286711061349921107525878254009061610086549778528631409483936759257631699331664516936165053284132302547209201839658128457527411840161271991289298713235431497648020188113004844238867863891608587047278067597020014555840499652647314429300993400376868251201767106198568157304579927065023344651131839032687778213574233303352058043117973678488400076624413526244255637872187817500671906610949927853676877889060136829159988680547920958243244994739239464866560103126387358901782934963795880767780475631725324446376897854528922795861688896807571263980037328709278859869983541963615334330924999759706242396698938010959541878554549387989750367946416993676427581811208862570022186441976847118729295127395848261156045150000402700744594828624144476378571775002388993992,
    478348889036255503892894788096469922393628256837012203701794591873350358660156617592446246366718949815240853462031881716822947023764979241732336905906464846484567528625093655699180671130406961325627180861090969246141676943600970691535489926722709945250515211230642308741408117511420676264245971403302845655659558649583089782081645766361520428275816922898266554184134584892729408742486040904228531350389818020127697673796139053384770830140866998927485768291776839632283523960312028068473635213531917367794748417790561307335748683182709345935491285779088130839115130982721285777100459354871689160847843569965468636829392150029030113661343176341736750386924493405989031342732879204430056824672787183878228091994171506925521433919460798536723951633270730892373255856970635804941327798829675538225570518713418472565162359936204888575312615,
    5430339134723242166818257668469700664146199006980002649855002694932848230999863656331699398057985733440773739651905992192266074373344283497389245082064261095002736868650498395690810003625190845781326911515646977481445576318310419040229519960275662772804700689427632122553630801956123377198207169245095953953600997650868465503661923617154578448417022803491227733070066472131496951889238074220473687799122770852940698072561409197423420396432837564401109942529965413695172710284536410646129194368040578638160787567430100985185436721627149815418689578016184618347844427248965081769998985501212864528819434231133900903300050955035100325096919559438650622750166614659917093639981223510543622820856124487816187262179028423692342944331625884853432841804172737197275428593696056668682592606687135496569590585382873477262601707400081846189434584,
    798640721574476059379037448344584768753195294621502301689611991498519746717153408175954906274296085316723642228871945764481103638436430615040007867795454617460717194810102256314653558730201975770390531654256506438226309328445958333627871916898761977491831551158730408556617829845459505489461607470664786932779852257693058372840851950719349580666402595713525114116962955143673937261222783254071303258628757280459769341899582476943533909585981455387483700084613344302529111875627929497924120812463724406947005302879921974977590137757537699853020140462633044026799068171531725562685452623079383377328669125751151400867490276084016371899075579658967131677346708092670857548897366790343786121657053240528808742399200764508815292828691918455149614301746110344426131593266326913363564518886351800579233170358791283519604355446633752187379672,
    701856885220637612088819589140204772101194804754696236216971593353681839426414487050675300273340317099443153151979792220486077874634598441413312075823373261311663240341412895699884654251265501898835518809093717101893446182970761565766418671469140480150813125200516660807355909652158598674910863748876617828835717024889303464986020266467844569531563673152147770932758463884060019858319580253787204865809671613698468938802487146997391031662826148315340408451314662410973315823044315212155301962424753719032367529682090308602909593710870911851942756721927520559344362286272355180206364507605629855249185474563296265179571111350232217710731270158148431521186945937115638992590562936701468205856549806245493828074948079118796153029946004178522637206706021128257635156988705944121358570639935177271869179904573398585007256879575117177299181,
    5818867053328232013421044577093351370345559801793097729198165020899232810062883795154335492202212347644242562485998602674462113740269441964220045025210544055482409630381143896424926125452631926254805841010566463260337545831107321280271529656831099679887012571793844080138099424958551769672036189870146248642774717094284230852202930156724175682353190252546680729418804036533924702268511989548863795991756890499236562005886237714129510208366156802369776657941977110338968723742331935014290352403015295419109179561705168256462054014408242860026485445233859468147101399149264619307539524294449659318168943819258213377089604392029657523786855135799937304400314569346566262898456782214778684470965678366370220552810809952388242064168427061940260350227009298111608433817085104126823514103544374224906630918340187984657306877372816135351705837,
    4586636320521886288774195777578879299716809925163938576436543598179395197896085345860810599548380439568441319196445780742135236095651151343059886742656518914403085295057863284408281930840204981667683419185374486480963971018408622135622597852933744841351499011075950531629350109197755935138759270093338497231602786173630892077807627403731892750401592529144804802821368552648925954952153029912344312951578720164443083477375239169497311014358751969944104909534816578286174366118207881654577461054072515360265984582036632709799641829095175793534526522358269329412005754770761225067927925951601031525015254924376091290767545110052757146857813384463403217575415407215869212238644021867034300664849945985389993760437894733550769029200788480305744340657138641716979250862471209781134144018464628714680352768,
    362069028088769626109916638340791723475376667934355363942529484359516343468077178483867113711448058242825894187911206745531560165315911002562159118081397126761959222309300394761933543956519292548862895359373355715143535595926398119637714824917268189450075642815356312532930398214204235778410097239824096362358843271387404702457171004988960519952293321082736303508043103845661398869233435724084588942650635710302062379455655297839292223724801447195496548338813184915066698732568266578738296251799731395032671923856734468341797345245543602198326495007366879464599083907294435661722140474266796842866134381733293193159136425953483882764486960776773209377940841987161603840617539079487964410152656991241121968500531611066647384584813534982919779272251684455972971027824200594869328711609773159391475934592308390599582667254482449830250411,
    4947812526140505711057918510971513515421329141766576389932736995180526361431843151658158539901007344580274790086056897900787997524095196033287882396920334564594411387544962391783398564683796497154109856859466778237002223029928237862892112700489126664390588686586681102994350315291212946370687356120695059510878083548554545182859469187912148902200680039364847624915879364201823412615089381103088097691285112469058363040111930311891543200619477112399309764761554237377196961917523140413821279549649038890308884827116335042251533821690397826978131458701796471152775221377868630119670783912457462942644424070668856988495310948022741808047458828336893766509132379803010397618599884891164547375174763603065611931320042679049128547975928751254036582747918435118004829136238890251517497835316370440921099670110646316858301717246904990848524525,
    5478382909606660278896847880185834884990916956342790200502307950158215333886161348971195272547285127659781589174942810341227891456893686979065563437261876736719652669409479462516482920169399859244796396563128923080772000632268054061640067173640727425122198582780386394000259902689267300679126884567371697996122307502147790719685184690769908765398651592095771953730978130868010099782794824121401998862254517621504017051097999908785103998608020092441678428354165982174956586624832115551867308322881129126767835277772343734871563212185296371455881948233062803290094033104217450190081317721003943074104810720038480725354811130414129405886577778411986484324837850851659438235392952175501052349643037274404739168587185673437127182256171463659675311191188376579775786323563247173792340181603722883622455736590399181959623214006778924655191292,
    1740020194600732495851667333519205044801805754351378659327203319924665536009964347189372943302497827521697403882306448924190995300201218846024002801064914797519017912021522208640862090732733772361505272765145294066435284007702243529140992144760676666501896469925447944882705191778097813231750626384405576813261908231071063621291969573826741519622362965134406128933131542613797391749184128354109152227555884708517141674236624307004340749198874836046786688278603509761879260548030275350956386796816252864327761925627159977589345747436274696924077122260365730232735333180014154090005101054478395573382823526655488226048673112369093025050169138040175059659083783044115557873290301626083520933576413678522311463699574247718028435826343372769843179127889346673130467693432102200568143223644601484784341908160377761041131789025842334967795811,
    1262367592162772300576276464712743213786052565177803389771274510621819949476181022892117136223121919610376737404044707852993422866893869031811220941963222803337331821892535262597875632022714430921087673220417298695778123346132652980299071102422153078837399881195552168309014985819541181223511404422071371996155692684280869358325093307623047454373186594796796635985683297621476506579482563306114202686931054890312479459095539249712782149282386032028360143430216544619114042886645675657541782879494334765413850492032995598014855505437374779309080514682542288610198234946523261722146821333614285538347048034146496291042976526898684044391492643114365246561233550555781070545865817170216377535739136587016448467040169950787178979738947693913473847712630095885861219908473406449814782456637769432167253742204930626411824625663866680255714881,
    4125498060424404221481224272493672531096376766808759110950560498498241819445770860205845622065135802463425447917866002898114304745634602800992897035217882143404408325982126977423581469172549731998440672371819198501895269519259636242431069228344914072399515945319073753514655991163716014177244303730193224437955476862035373531327990938014944155433530425851586403841268988584758774379216201338470256343890900639770633980186979969190651998126261330775504048394198239998678168744247677449949269199644014491891290282540987538858821155109887289520713148252957591836693591930900007923192494210284573734578622119209102811509926224213971056746530569464346372659984020177558508482695683462175903101550841852811795230639028082525049138473204387772991802614964224942300031301482469531378578279249855052288265781202233453431522545224098954656881347,
    3544098755705567609430778804800993798549897316863554090782404636644359068827831897461881089750582203223959270194986678624650375905409748752787612272523512309398909127918353420737634810074602188427758884656284020058026844205444621029960688336634219296991869339312607157551107324694273751673369728289952818410799708916240162769499502420162724574127341895138670476699967790476264899608505577120516085013044349482373136706607167185686451250634911416780254374544738743272515459358707866194744146344739272363639273293045972126538713592131153609144228037891955339007176160053138270993400577275090341059194470472135035594920963999893469081609958404001135236453354832798004828273355873772974002882647262118504756976020801777266338635499084713143111514127104943457943248012497454632747311089130003451106000380665401394976646255375646366755718698,
    6478946742996717751131190525370036585237431859695294590104908591458658213529516191273933788844647004847341863624074355526420038321928891669766919552522263534813007508212241794593148638796416482155451352122337792866093235601971630155759174433953567240887314823943622327569461482169130051088359334764821508541180142110950057223523193334170272972332758562694737356412729769798496188757232717463382823749682250841166775565220762789526593986209002157864279058603189457890433885521007810148580115922064535955679429085936641577138283592428460326081182798648356134887104995236038592735099218690316345897345450214573906032180769167015851474169597405235094958547454296696994486071191162523220367221452234826038528536608203126393562148408912274494928242691219469016144485704113927121211880691234753667320345972972759731318933247061291936042192957,
    4401227551043060015645652318708474202911646338719231757982950006788153868089181766121341154980914645838997439606799314842771480043689040683112291769011999328562819807498636406168403109192252064523077633743669798815436205776302970721138902658133355087172865959771359050491772181150386397995364693764028956186892172448851510489038030751691855810943795321592962844918727246930754362754928097063629423088304836223115212766574728286676281436347434694261451628544494091579086169349375640729318494987967496399615247592398098356300573101831290237149195881492673490375327903984484111706233501424672076825476581049249340316432237145381380058969278909344799142623423771264646312297110033711965688241084168957198595859249365326981591037667955363038038063800903711510096215100554599677695668629415203513887875471510202495646823691208602477500828217,
    5440087147019195770504287517726083579898231043389273689761462913301954903031930146459197781812056769460276923250330932726083383818864871310000490859308765185726576274469486665834771406883150259155626138241867869480236275985434785179637746679721188509672743170782998912525051468493083882854052496676648330747402055809702008334541246358527039548981863131051113020169399199894821260763309585830992948206696020385241820078584873854667267164042247438864127723257012938361296809302952910888394778616926854805960001092516994182378591016320797436257889873762896351111888427069761474491850406063562257704237670227395543460961006454779534459117460068467669246472849302021029177701324231949055216233326523215520365185377344847526842418047950029307852545090924540881924463956854025323074136879292789899259368771890513382323670431374867056100901749,
    2552586648022377429579778089341519735988545407149838477014453501770657980056716379352798716777692578613759756874842719280674082037214542812188844650499412386422471445366870647424554947705156570525984561336448354418564225966734357623541914526249479297227364579570416100185471611722537874167556210051986084112740150408919914001415807173467236439137994285181894081020015370049291676796238519090399420411260398103358181562101671784267530087539956945805977989465444798653704172388157381523494686864022854768608274924650373107778367429777707900180983489216907237194966623817239248996743642137020260658065693101622338882399170311421585408766779800683081650623027932845786404931310531331197521847300782818274102561463361875053818190620453992317481527252728146844646877154344118256978566127963634845000059310881322698259070659911919569282801901,
    4173541835302760614708399219691780783505627918591514886571947595812034391331693496026884942341470545849697235532859331644221559872711586721295780340719829489339418370285506882537083257209686533720437368836878542356721720082415435333631930935300203171004095979548501168428618814544293249385227815138512061466657749628180425721557268360808434866107103593772851360526635130860091912010864042443984726314466098396644320276523622219992121661525996227753177108380599209681469983173926722440876659462874438678963257250385311137175238838630501981990837614779907126281741817596978798066014804531676352924700298027440355755523321046462623424718060892877644184224668008872478676948290286743156988277261884169726350223842739920159148038060269770320785767715494357948585272184595006761999753959485668277539128019425847228913196773188084089181178579,
    361372741499065877564622892232688287401860551919917770895463773881142022098528019104587036054127761955208262873046621831883756030172092763761638808754624938746348396236993862850667097123652771796461622604210761474286841377401765967053530405753848932538050667544079022132123993710751308947770600104399987425416459955586842475686389645051893491450199059759269197416128769081576020450946597352622109259291274352229962586765241313497246098527777303309075264251992289723206599709410273994353824414284362785665214649317473887488053047401356628827564532486564880023274990811465987475398157631700852004732749841970927395391141022846750911023425523663082553642637024950662407722944836818400810150687893746049423328889541913310975589912330231556501399077054402152338494108757222611068459830761488675581502039289017218216483522231739341292446972,
    6435080687668459542109669320215669528170780811777750011165704382890121345020168107383537769649866819090407003710523119257124550562790451335763960722612723117703487252906749625345793367773063113501647566766774000340994937991196489272970258246617920110235509803864046368588113082218128622044889969662598003642815193922383142349994424697170636516509699049082670225756565759273455430518137026733717587026861682149914803960958838294242381142805583572704582794482340818762183444691250196081295099085043815217519456106871290696607522152230439773793116357015478064868148222525281612579307074188085771244457854167038276860696538297609430314859391594014155245296093205662713774661022414455392696607562826764182573803943451520483951284816812866856000243024238721411202118167922604257337655162619957353585143777372479462915736015981261841967877204,
    358417533354569629367220324489962105624901344069727589661144103796226197717988689933521962883623928388311822652364785919484355822898500219013125716179638134445852320972668230196690002897826320488542298423024730854541539414193645076723002505438055009000773312896539735242485956575598267927915237010325942063114724065406481612188880842802858005676468732229075384296217144511247870865352049238235653774629697709912974122184032365034563266826099417146078638827187117948236070287825186135505712243749847403947320963083031322005211326867018717289276481148087263061112901250696603534627765718741683647034268651764443073397352264402597746610027620007962732012321248873012068477529533279158830710201597464516045774487345025526298139457504440630169804210176,
    2325597218875346448201781870770714939359190440830552178732524649943356621953135105651328215889050180595438194806154278841979322814157449806204848425175260595037431851494609248035949590212200830550736906826640647623087772674926232395762374445011704262446466319497341793909669102033278962417372393130507544382308122662293986266896265618502159795466780494435262598441034473663030336655369794336258579428918064417919926378206336190926693756078965399373442253755004989842259266295158795535529333781925409776622127725724085309326022175728779016466596302113894720587729715249251475851395901930547109926985441014331817923897459028136556437159242821146784210877978290417075898599250035882628367318002263488917655468667395953855098821805865496831223907661575650964038554096995661802858372988842123214263854477751340845392118153241137472920880182,
    6435080687668459542109669320215669527515472219158645426051894547605610380659075232055250657246308437315960706269771881040656323714120715570751355477186474011016483942066336415231757124314588362327083642971282157161187092523542711486863132496885951896286727675791954809089617161154041805890521176573093795089623378599929145235352631201311006128448477598811166034071134075728887424302987959347366918007863401055472458374623846782258093449567809977184156685036479242350222291247847111818623269453306274039614687999954802296276498075178876171904974383368822648650799035922890436432407112684276879462689720293383908349417479989536115939119388078966755575610636045733474603962440300792695980031691468593830898348077562282582092326202669602370708135102261125973791806664790229503759668338675499652166023751516697872264461955120721532540685396,
    4697845639442710663698821518992129298756787182696579559372491450816014572189173134112469936792496611878595413468591656395666507531546072449816875174621329577203195567921691611288155013161644180066437926805355592552468102412006784249749987003298105133589756919614504113577229715566912702640315082573288594028708366882532715190843114546190412018984560381886628481175971163468612216851946804521397072750431002225367647693999933630640767455182840735542584860917516531040922870635099465735446376354960007278583835189238418821264080588241097085544143376187280726107915921627810999505799832530270298962428472555806042161665985903008550640402800124953330304899478211419314297627116176023901314903299086311858406935325224332836569024926873409842582763767966809812474786000469122810797703107185519503866396993412705125204257263325394344664367681,
    2566512379872611325728030641555877186551027045320682149079336157345569629426801238435037387057985269924896381794375489596618985640318648627030160005856139590984414149698278058651778210434698448136975823551171804516593894242841187617394753089157122174031498326016838570524575495015926454101398146626878788681754873095284616952587614950188216321559601630807643403732090153321979765936616147834066696383488382924992202707971951556320244538681321393897275425911938405346651209873224046804995136769947414133441545836426504921087197482891360249590783392830126253661313905388663992292665160041161602024429182308249119352355676472080053137691135991329468470398363704493217165938716471361090193047367873731959067415163871782778716520825594071314821444909963172883226003970967867466851962829789178526414889261996627559220627262399535977162874078,
    1182990920619062535879881500477816596823091893857683056227068943668702337509963112203041938398782224336744137441017454126093533396517949511812701651872320206348642218189864264170707376927751827815100721875260349600427825554330913599863215618029338497653145132606497244035701480017056497834309225088249224344700443251617509930670060039374067785280870442463859334630253574512809079980167331226319823766373689901196732229431398984071313207695065208469899387944679284925903638095389887606519569173182825254110669317167037879006250982402045079116474935214431843857912940841503437203716041592232840217914110268641072597754968051643127641160988918340158494646272886844230025405190544879828062025572002087840891351815778229622372812564238260382302443476611148091492784654035388716551737028297322550317315186379216077328431790559136965510299879,
    61969506734927411925926971522355530302690574559969620969880581059900600603621907226399774245282340436899194625091052448597332434981687682494699166131351154773151279527727473143184092851113463951900125165926299937789158701215167113577944069849648804442721120489475037591081055963984376302803042189145505851360329457763984385632815814255718061671653999262551825068334440256077239242781571623938706237565649011761540019460306955329674321290650622531657090756161821201235022347745168766695786157006123598327082864138696121373257307969972205166230373734404317134116960446572682265497230405923876906487449529015137806327410156093454796793440065749052063395304327213593543289276817286864530913799184509462055851261072876190200274976611888971455106076622084266162610419497549476967351177144762809161751574490849675413505334453375857581888280,
    5225630876533881614096931355910785851627945686761396470134009449240603252601199300727021980376261065733809202320743634715089998999186240356436926842095976131147891064334692704015725683146135817855386481894904056755476924285915208218175128053794707932256546510243226582024979715368472839077731836869866349601083117771336427978641771974432311804159868549837363725386945649395482529628391413552156605512770671115341285955137012502651447324888577291289647844503579245228473229566409960728701300450649169379280331896126795077486428790690530467222399184819785357482318830586452013077323630867735921351540389687131856896707626970612009418108129247919542437896935808613732398458526792252593258454171747051919296316592368223709581259236741628530876168414793988943660476966439138856945250222267885969522016149351873238982818411501148944780492800,
    187997379973363435288467875385982636004027358351311456114853461386631044920563489664305043753662053987127539134355118469197058412526683141686607035546661495996356779034370874627570063899860495167647470000295818298567221760545982356313051787805488011390894301492770793227408226531406741451345283606795009106322405766159074940081621853299924835395894849035283759141846089513294133312284964811916094093016167472535979759586197214937279385624341717967425092426481106640033916962359005792500187906202638011563669554834538421715184154248382579232319394506276296293449336441763976906246516368998773253071492869134282092364352736829563059389068007559388172176338738931900271163769812073371844006119634845064663868536037162853477884657630548830037391868276445284763914082948749697724853998818197216731030231775381569645359774691422300050300703,
    824403325497158721001778509312201476047257132648534885434670270623645767802838907619765402541833994948092005751278845598295635515131854801798815477311246296464558693482738707721152472365455710270483662158941507079609545113394326504821091047979256638236095651755789783287310085655131204358828534422930687746457343749285037243306603349731524339636120969977515870720930847008764263645090173120248320921597509835011660494955443030564020459951425707027728980688136829731923687466708327571358690068142863768981936336371983583454592055158669598387259020690783813509695647242234665960729179962799114826581554387379633450837376046392207408081459277134546828224244191639867589894278636348625750648942900298434473234806732402969892301618536041579581552122294642818720607669812682785556918295654292082316032556439169224140957270026841324773186782,
    2395225878118128281478140421629993784674728647762496307931776389983910914392971605415709419944125812984642575888632240255793767308044468438687788236792892767177065336062277848239751519054786073750845447570868733316611369442484814985931637917934336457536794149169910599306186280919034061233647370254850144055488317713047741208873833047333505772853386210904604100952108843518582518912750211888782800805869965996686306705651086115292726498854938589003807010119304275840523285209803987409187324079310376213942730683288556995395472788226482021324018762581574187394654412586388598836913879801173062628568909532809092218475818768243787017472640158907383709772357878437748130799634224948328601882330697499749815610281655149878933759706501322811061742281481780188354467456668421963326746717985948901925459505939614178250015863173740200139423744]
  radix := packBase

private def pFullProductQuotients : Vector ℕ 70 := #v[
    25065621042570603791948739154819189474934100526102932208809491471991467841718201668804649002268286593062812598719626415941271364956316876300216281733501615472141684608519876414501275293951969688359119920306659977965652699711026398553581184928674784884786477153085642729845645071370027842175765800350158540358958280076297337990688316346620473192067431336901472094717563938266105791730442636584846241372058958695831640181825476459944342518983265861939825302193450838738474341008413028976458214898716068001690490972569217004021755293127691281744322407215690757161542784158047876358716042990196023754645161321792585247391714639566361256677214983849273487510377679686503911411234806175763040930993581526159225831412700345292214791340752982266342805699135383227516093392258471631297207771957855030527879832225124640855442342828974258958421272,
    33220529613663376412982309422042944399929790984134845468024479571311793311990534267756702768063457583296099743588231714500934241517665374844086467118448397398832139856501759053988468113170223390526703382790924531565493751654013458257934549295752174003713259042553907474737300730061129968257589203744791670738621552615337770664615232059992811791471609462235319859126143502226711407580390505899790117344627496226466490578574185828932085624625320096838679900023626717512059415943633708009666187316265529033830450647018375752605850441959500447748944371445901608266765305356274713448073999927362722787263439650417721509699163693016606458631672429316823543736771330785653872337053725298569720027923329388553468562002621902620626211890659476384481844968646558198597744337913929084176752452873357583348152939683000241959174742603938548548687584,
    23340222866421737195048738678156514227641197327908175705707986428140479772667097536522377075356425314618126256228282808201478524123182122450409585814137177163742178722862693914828691149273061756257789155760316994397003627789178520443563653057527441406931391529661892308260711317055397822167938997910653431768355641613730963094431073375727733052827487461354718397617875057141014397804940692482178345926639965041355542253834941781783550101502301732376926833774538153721354368490999155651191185657885015815268698462341705215249039228611619603511605499542536734491626523398169017681991678197092209998958257587880656007861571681641849449355227407415129343839046529834503253883081441726982438701140431856103440805169134478038758272442932552477036496638135228753295217030387567821512594735751782435642646621495312442692395400845503380026593241,
    27351529925670940728444331175599043726544677714833996239043491495905786841350153843724846365639693382497545631558264926834410172566020192721298753229837812946715904258589333095417870969444397676289446347758862342322468100822230081336200511471826881217872417524647527182707218136787559929665272570754680462956674102629462403517401367459431154025802900622100096043381227514481506115967068466836374996618580697568984379060414793447955337085129883863399788842622772405199342338844141005054180339015814132766826674058907467259256582021282995900801015721953346874421831352256252871615665101844900727594720456669373704353958091223575672785513558923636994085104251020933178919621587946767029570696443337600530176040327841457050915455169123860485871467469582478248263855674899600587543480962262362479270673905779396708289271859398422509261987244,
    14875466761682290138882371689267945863998350415174049007963128640383219485831258906122103486808233607458002845194080700682575459422801020868752709254196596789638967038527187338063064884450357549815024627048698561988081165067799748590444796693824741003313028248960114812606248311479344407256529565079869402836718306721803106044462731025008209212745346129585083770349712854244681729293634953236779077402830090326019381995549036742781308344111505003939737435760284200767296744500307149597783723344620260995620799654526154660972995955106074198120750552379432226220806067447428796187929898293182370001504627705143285383113145293542358281924466925972032507731317320285265820775917555296330348263158849297676963395643347751892550986011223313147256625395134372397089161406126789388387582615823200963210551113593706577490624780601830281289175133,
    14418006470419957774326259830368949436924634092335149884661814186287874869817279029568243143353214557362489472781764858517567752958788953514962275698962214365780842395055293115589031889896612182622209286783136694446017926270577047201737643132455072754600685058872590726416618074674054397417625233524967222941987673233150820250061851800277509445668160941304693554165411801090681010690119364739083120956000990560421836378695044961550945681096109574090710286686587463645007909946964882490865205272300941167146715822040342598189663653464628216426058030828637788977287202175013291227441918656475725434055796046776806937227339285372496781005902887663927537147841729948913765528938877204275128822892142912144696308997772960013773290773783262180088532830689237786207380880063937500075151160078449027395346510530437260111855507169049918232877735,
    11020824185728302736370309673125328591004359218952635604899060676893018957859892038405342345770025348534005154644791989710408944411298687649987928510213025234405347601375707455029123369837746423538817344176479746014173344176277218113489325095937871835530502958348803533697577928016461085222759189501210056971939934187903368243233182220089566294126438964307188658562952921049684561664991128451465507847358002816866854456861848960225117907313762917749482255114802809481915450079817624646520018941808068770162058684519850541090043858912760086379013831491509285051716555584231687200950944872520460016320988614981887518966959069299831651873338548876960142706385673892015765358385279577232351214631654674379149731594462595226712340069079440996287632584571430842502727792002195998678523875828359674892551634358298089958653248244429154303364566,
    30233460131933502604283874145022143559055433391695435481998622055162047738293498654600458576164780784035910485193485130017047192995712280545890009877531859934321115340529816538803260640969297537831654025757316508163227396651810553193108376276981098473522914806876234383288917084962583530094961821796912681772603425481978952093099597414998239450886023912806801771451726216372380507296677138947374134095395810318349496346350010182858784627596194012891641037210059183673784777442386783617154941912256284595741698208544468744806558119657118509496291364228995950387871896603450449567023990602559274685010081247492784201012477764181896359416849743419346465957175587157666165499299785752456994632825802055031992715705065358193372013517852976096265961693358033266684835846240662883444110621331973191700735036186085780663141342129425956120598323,
    18018504440116279338578332382609740674562692782003626481292469783304337617871260946151232750071929960219046945246680182631471162466686520512094203815967745524608552601157192575041185304790710869696420331463119672310802000096108426320473428978872595869873611233056966711505574877564228969233394293273551040693394276597209628762584901729730506206764565785494430454795823111044715200617736909173285359439002878168477323764221554622264217633291926759218958602632740042375138405135905929018690970509234602787123695233891732239434801011482197726439213069066923308917221844539651016509262748958102372568763545544201852420328259177621227135741871849204370404365050511306909586990147867213489685320517157841942897279403503225112428311949080354697128255978528798496612533833723004526253873637148611749869422342594937158735519662064680378325564701,
    17532496398563187759579259323066602709994646435486871173871304810820717847425783589244255548462373746640054171973082281519015159872371846180596047004170968823558185564188381565250582167720012697319024948709776712458092868490905366906317353090570843365028710779379449922863840792988316772992213255967326821055339712490443818533633084551626157843332319551969893787676703994197098195225914155317470080392625160346694363331870516430586343493583300272524595651139604891057418405948432544682374773603817655252485886710870599686463031177194382191868798064170848277347930534729596639986881292663886923441214176505423816859023421022945807616309297219401328816441936495379461677137132175124099520140860270737074606321254346291751087052824408124920131560703874567595047672040067616868046376677598838382178678774994174678870344320367133806710256833,
    52316189412321222054381936180565793993976795304398756468922666290514495383388964286363018176085761047327778760300089436345973093022665149505098188569197136581509249209590816678541370405849143208817187471192435430526194153047718360894141069464914730060261203270586627902330377614444271265002956090106131410267547086048517941538484219954187185081572254141241885180195208769225827657366421359875356233946211265228151517581734253095460423907757581785330377680918003673773400614261673139726972079504309877330879637385477112233902185548729133780119964842014201645065075384357674794684609599677787931448497329909423260507708898990004405911809849976668905451210330119032449306047546662187346160235505835107572539269543940392673032092354730295091656628378497255156066896366009896901323097351694427645834120521164703056148516984299501118887607217,
    34333891875034865169314256786325456260221250653978383690926963264661490718672490861744908166091205482553668371277544283783610531721740989850967210644988672171798629308346488111225489079483771000007628652785947290717425710770835955909515259067590747036304415016240061968004261523759716958461804169055096912644175506178876203708817129722769600202644937133744894068192778669573649901362861618200977727990057505836081767622189051199259011409161459599348225367980297628951139978996411044239598073940140774736331073298880702717753253879185616177530327465681448963264361242939082736489294359223846779412284393323373905884918693774234938384861210110375096594877244445266974710996037683433717585881473621016514012729328483954341924422011147008940991644534922611782934506927834679526482472596580848252497025625246889757503989211374845342433450850,
    35094236834008043592990551641433980873528032773642909110759432029564144081743587321308457357508257080825756966216236692405982572706891015889253526041774026246291138677670363439049128994397966262985880987022890546346191149761208999038410167733120012637209753886401890464406017684586576431320096006690794107840773939165968009784795468692788265047455673578423895951180788488475243315305258322675099869486842637361234990613221120719479695182377475988597213430431897958056744324113304150410824910115415597446637964658706134374308809077690717693788617018010204755688993388488592135146879101219119303947251627296350282237052540730670926720150625756340159661035269293442353656310031956879392611281726735248216691355613378614278713906663883013801641221169035638799781302730542916109361212536867234338059928200698344255622619818228888563483712592,
    23104877998154715123896058203057177012536964878692273791949034312388095262792721549055604139212247682226750606065033549319683887446779735687629941690937533073502142390729083761281366350539807091243574199043693094169453567420490145018019134484443427891683209809755055214469934738893879260591898174756782579580286597762644950937247068004107281932762565227953667477039333137208238533789198106509551333090598268492209435741060626459343069550479452486125037195449161547909721417256415363154083983727409918873791399150904635074067167855721578428100393077292729952197226960998019451971302050928430105014320581237288714460518044111189740582387530892031555138716140746273627775592080019767381393669877237584988981129512662663918360454184748443801824245109530211691134278746494894157969211595104298433002394096718289217933139684192800885203562161,
    29143075328113718318348683392075274540169830020115739845026514827557275173869818318210609864820733842042311657248245751156243551114860285269930742067328012257768923897558630551149749406951610995334805121654740296252993756966519307573114495716943966597092856613851714616031102839306721329695602084291105262693123441470254639449025562246101573752850733081108396526319291264238921998816665632033313807880837260959865262162992992830093539584939623629645088426925691867624370276891873326674858253638309009388703015577610194905453060217064828100048683964999471848075915824155166540504130371827090964440899954142626081094382354515258538185916138587818487417605356197372303353261337323957553407897719935458023616648640618277411277094676011843390149941370419202029393054707159483894582358241491490681318038834911547151682922643170760642294480668,
    38311777177862959094845017080759726350475129049992576827891958985421302601484792955927447139439518220855003829234913642994398724817418667702420949306777125892547359066934750198052627304590444363783947302020791300451425882780037587556363228820443589656657334678799072481148701256216501698421504557593827611234599705172986694590399445379339288352251668649558581815737805803605155717535779974049712568531803896548129941081435332005652651414300388548462726412903006624012640024111721633663042990835615355072494434980095166577038557037873442421027685039230677034174075666910493868188775231421904978768014060023635613825616023249607220879495537633184538194357946787788428870685104009279757454236649171027189927707195576778068883759273259303187377658762551864653030903234050653448645539505675050569083212190097454797148963099844477822460556555,
    30231371272161919709870680782590898629880703945359693777649458554227393342098141212099433363785258147823643217496666289657957613162181840628290010570860542899464592533972560342475021024281723321410341026669899319350073731694076064864678713638453968816839795813546172688729648051699027831617076402943794979961307335880292218770070877470703653271894956880643082459485368988067775463721008753974563149939313153925465793878667454990015427897687583106556267623293543462216599304540335363592592711532234938892165115707988927396707000452473683568873804014980339206133432390830128977986280375067898386081265185621244566954115885853824973033315907922756743081226102409556587609168469170401123168556580287745359278540346644544511145686960048986439330889864741936507978851361143654124032035385461247571985702626548252762857408498891207225873844312,
    20950567281052914382381953466878248259577852388790805002629099985295436513221559995959346780369812448116594189943906374468295019050114886290002974422677814628085766005302084610200541640661230275789838634720233440336548218408682692259746231564095872769799901618892389506679402522569773147908720528779944113320774148857604050003593282356603681480340905652242193388094166105943458927592919393411108234487723865177362523364904046291774722858544520879882064268678384468484951018853522360836387697257638580692868983133320595930199946659330682842719337184259242104051359105647778320314204886835910721876575241495041514424471034473845498519386584079876381952129283273085757303976007206327995584018395111239282028929322033317177498017486763379213131178817554493263085586364127459671698896767747958015813733198078602403758712594884224570980606645,
    10812634494577186219710061020182330449740519023565995629334459968330708749042295063862043696074091094868931207149531540919077416625175380280071775928912198139274377001333948531722246451521850526702248195786676547833987728364189580929543001420669787475367404952290237549552430720238091231646228002840262323758651093634393815675800673748974118073883290285158194435429990044854016681492810541437158608116971656185636793720475830613924934047545103353288086964763511883525000745529702194180396169066167517954250416111294821635959987878384294103263050896689074280420457434053053764501675060559304176267260752260339615668183301783833402404538017463684790197569853290468649923420041498484174002757284420255046668180856122496227612938101009241065155356817022901509089094302127885797265873098837112129723137516907055202155383643176203649816750067,
    17418305397404842158313254577137135046675898026413851987250627927762526872370959296307788550536673334549263066070274006472870768026992397578863217513021554967938744947155897060209720943757466671463115397924124690624976200486042338256816482606084973616620252720328130202145025079028610172052832276134375718147273398794181645967893716775095938234034496507504551442385895958459513188795718174854041780317351941281372874452932991630201453118331494721704830270361380840400056846249785945039104347536127014510314492429897304826658923407205541221453089854388723333456609685837011293772577071444785141618173338143543851865568666987976238615750645386760637670621393783444244447352409301765084848808903816568042455575321952021544425005763573828691348025755022584086606291204574386401338328575429054358477293265673550073058455882076952097850421323,
    37256206703653520248229542011428187194872136795506998298879797468104830676103461262491941475361391266294027325097671450205603989437691975020583396632892018947804651244285735005311190719540070546771634281180449816752608751796931933352448129885818858242408127124338930742662164922055620609575506426132527695917227191926375743775901722668527523752772399792828029990816949085194731735471895617771006836668223897794837307571535995633143499168570490997129923230566028492066573654156660736665739402344733735500872895778494507391214955469761286424471599176031752858570125795015717724749645060279130992767022806895651648112325417120441197619439978398463173514783783951047831738203359738993923408711461565258300954020258919714506668183624838133611846510325275787162456248866707487204920351614453836356761748003929189392008527004793784450613822250,
    32531205887097637218898866702660218122532867911078202840370884322312182114125000435863091191696273610052153788274134789753027718553903311321352720977904550388806067778504725408293577358234927896200832004584441398245981082596800234374814830787411145138616466273396970057471219046062939307243475618491701713039939464144509019768638555889494940904389482621934461363696282059106334126815238085681321885220919012673452709493679456501406551515344241802200045242737331431112574517129780449802111618742989152954996384288751424070657566412603316693629939458768161155721514267849581013255417879426931213199419852768387258696123321624503850838174037185168361000255068417331537644743098185261209263225375574253192338660345009942520951577796585776534221958741590079033637800525419557641027141344011624744168035473643913563723338578350724916099166504,
    34774641288070170137574237904049383115119929649740991190972039489572597877443002015552328025920741426173812385330844633453457089223870317899408142987226943718078055533352511843097844778293459718565733187720582795019560425656149506546105853183346045339544025291409489353385416271944726843646280072200342311912456226174221722730163589089300253415896669009792350093972004998382114453179802929150565313355423979653837490724896250204340967205487997638007772482543177159790385075868924691677102747945283751517503635553049287674281097721875918849852358436067363123238937126393526444633652117556407757411230093327493664215803479273556874006245364660095379386511706579462488811945884264168173811731452878771128340774148345873693891904771511391574742573765151514149301204573417534535214935029071030165085760867269281537216148286272714968020331392,
    37738037025646974712576469401766467123913257681186003205067459428400285689707156927421805113416418687926031373397684557561962005089439135626543033326081338246637553947527006552235677661296827075245389179651035231675940227260317127407464740198316875511969485395385859740605678216726186046989318356655688379229624193567849228106527984689332628740073145773671812652659826333842894518420370053745384157482848680279802110442309937498623782978900642933816693532161731017436680611497423062761531272373972783010644421436240122448604410874750031921121179666921370899693305716181704122310528953756118901212846866420044196307026270788388566230455707705815376375780293697801137964705539864880432833190596310537002684307956079912346429851837795672049499830964397052679233512460549212207319959959954142449918289235818235989719122456122245702194595144,
    28091682573492408623738409218356787295114355310755474103731447081135302037043039985258646003220266843014455462683490659592925623245237340247613291878419375543836152680257403300266292193824472475302032255590106208233070458318561791106459192855495184007388854988445642459547510605897559573472128458434723261418562789661920306436272139993442923448171326041350596408558696929013395473028723445412385161941153032437628527184943477423365261520657997608387745498020632837868235177665100401964621641176027642860401804309417261570896586282877285385640060448709601629492456691251374502044106994866555143454817405343496477564731439574057215156645742736319507573863556309173504788024235100471350808122647012502268646073211140204724548533040716560950365267453100962658480922736689572840517691249791168361689746496857851349817439818428153188753383217,
    26894069634411255428169327907413128734836548177402174507067663769635225661973176973345116699368335489980893941157855995327582192203259017490660168135370168341742146543279391379112639996627805349458644403024857218942986555758520104564662930967229645683556059836235892888520786314719327482878456841755853996610215882829098800333977569442159951304184583923314219952626846557501179133521782204595248509604125875658517444431672626189961040508929251099959265524210698816676465802924368986948219249489942813353047584480111000678388672532085535255019349769964827521051097732718162257536914109383518306388336988619835684096902843991724233590787995056428119936271653860506745246987607113985808949715550853583913740228448339492770066874021021565373195802751295076227337130283582434512412636022328706412474389065360889797144948759834994681799784251,
    38009588796734133965165226892688840395652551677297168069452726644846363721778473301284407604590112016518328124815939766597962286615587631426562820102875269994010743858084364708824807689384398572494670011432164318039366661958180011292516021203430295601987768869873154893478721394208335800094567558898312920914895733500682283089101245381794443343684515639407171200801641001069052111234030972975209081588126447309375897912437237236976436288328177152207138280423445888477744026934520864581172601870161932442560977169761266774219815806092320600353912575954718287451387753576299252133205657496681139598314669928518923401259081110082654343030537035631541882053635916385481188652616746058816486106511710327737773137962511742794541893754158139704121686169779998903276581420937829505681691288040622464741867695041503248148912031784929419866458160,
    29870694817262927993451228958745694489139898452139158985191954611773714843702085552702858989979986344870575003961098521573220975752568860551501059400555622010446926060284178655883096148645811857351156918632437044692847660189202702763107752681716402370500320414036078193361217629864756078504480584902918165896127886793178659474801257833154912593771856777355678640557341371638403322397589451235133844801503699092774984610523976782294518086412902492715018089567368007309603359862688346685674156976822361934837949920455144556503447026513439056486895140666040629722250012341026543699185035817362673066703666552260542657552684588918167569819071900510078973451682690304091262315519521039035757312690252557417578267532495489017163708650516794181065938258057157955596907547404111077077736795192049845699315866450058026492963925885954997144833036,
    15114989349489323686137941374642876447676459469523380716136900248573986215447222624002540559532355064065335518634593713175711025139938539312628435881840138131143872614200552511281209943782330715057580562476675984009541434567335528631061984449757796836509444761729025867093795863165516377582007648129921898428677746716918600727650858008549946552340621260627251780368779343576613602446078183565519317537176791558115154175714315038759867333133501185048867401913817161265407278615449684142785891064319951350758353755929212684844767310934598587737133931435338419619607996024471285587675899854127622671136434677946796229262642587002485568897444373766231755083518263527434307840626978212012897412874432895739627184037622734754705377551300549254925041166674025687605961216738265574903890092572812283742684821092101075745395149667368838902075928,
    6747713367698674958231293231677607187383697986880222137211653389520429074238285728719513040698626271092737284647972214631398859560265030719216029294996890255432448984131225450253784822325253107644300887194980347801165926362152974487708259653352842402660804882457728116322738031360717029745472884628652705525468627534608440805217807928824886279493269346555650276766313655883428375381622580983369514983127240104576046107978503728863707244176237992725302414523509973934695508328039552901894333947735530957152184915049583624222590882704951859836785035538785870781713190316519851071258248390639066033852948327362519661304990186912840599251067555187658412969284337031702380705785326702331280793194421734179836026328313282280321997944715862812033950558252755088662872098943284881520631842915169090136731710866542567637702218240213140084115127,
    14450035653671025299850101718600144683294164549940900601747108742301588334321843417470459013189132992575977394090177684867784215112065334435708690393860317226550502140929805260848034047009643049999834651106932552187352828244407268319644175462157278860064768438466248010818706841636375511613899239612958543657517900428676826317065586880675690774306121271758932036365083138784577556090587582660361091251909614133580261441816042959698974862962005267088372672095082867518697484713833328062023298553751072563507461479510011514397612055059323096689332574719776529883056000003430462654413350270348618041510078272009763519578783983071921331640437919172919458796259114598943179454865495401745535091776059215635427681442280364533635378289428996276044171879411744934917118840503912453575763640451971205616421632281415464677450187328116725423038431,
    24326860967946777107105517790300109932324677986326036381535377640568339226102095449141060865964689422557446964239471695200348860620587088759662140200039993801983699586322896648766230968372671201902928540111633194411487246099409411021287393461938509707394235401846190188263816367240552016150827887821944148173962327711604662078273812660690331997504138141023175296085289690474779040047760158769637896203841505890767800427442594406464575276739603550499160175819916667154883902597683787458443146037734270782678406752999812137513341869319420903561551015629129300177014135079098955702402065639502376721605842639892835398213313029199588831911507804356416364070247967221816871503137477036888326364191611774319814723544896226167388820254047927235069212828946746048297726231906607604692515292045195853253535167124949763032543301869716644489617832,
    5146254204996912364282874868275398095977511422676348908965634671421249713474508484737572223557428225577798011456105798161616066431973710504246224078555377865702248978760019659297936686457903151936412947890435848961906819441071330197790858810597059767874609372748570552165930435865932271223545174794264013173528093460823234852671923282580140499245424623375251561549346817243376307735337031889790856010232082592000031319683474037518224824077841246208848753364595096835279877604452203399540935990550550786323857297442675343626421462677613907470448253385207856973234665733819207950434827608584121238397008772822378074965033262657991491856381805003318890481228409005154099496674850577715116287268125743302676904293953902732241737072018748389179537578298704952979464040815838768154234655407205475469753457158411840325631846397926167457833456,
    9115087782111287660478777861192309918509972824825206735530565900745750664839612653674023953931571569828037710673960275696336243437627107495010244587032583823552356353923106046358093033147050708251593579079758604370312224932131482163101250742124701540842875555810890725023755666570111356669169134672973730630532656978627306660840709665116256478462033023934634097970299015935047173396809861237507633404261835525393390960909839189310710237330222250020841314757395876246416019701611877212928582899830323209542185076001184535352560620695581968843410873372910200041829305339024978444914879643883709566206981885698179318460118927927875471600840921921191765190871105119673472517319304202667100716882780674714203406411815267748402358057124951837953595509358142982237979278751090242823816061165982289029120847839993044959946642221816881533164204,
    20697815247956428660541931339978455637583753304913966109994057763650967749289688467613132188791162761588857812015558306712626432807751303829206950907844292123205546847927786135381406029174507364133184776439986485819714105306416877783049171315547391350904123181816837003221108321792600956897749426725336988739514262866263892488109867968384955993485451453927198358103335976536667794036501965492953025932175360621970264849378792542862785993090512528162402433256014741496060726395042901091952615705865359116577989363229561229624176365360077199663077620957842675992425228761044541621577866626662938622592030266436316478646487482613966365470031938113046345928376294593247586066135388191695873660753157399943359290887460168546130070516358453499590371698094819948090436121510131286784107126559054994761222562930957414617760277540923237212367625,
    21137868374414874474709681205600829492023549349626442850106579941921069818932144329271987447184158849920456129328608360956113613828705483442075699214168999254513201475059280952093844124505188385503462675717801665073820465675419611895964669063296529425812483217358609978984350990570545571838048340679280703047901164221671153248219342179291881851271144959539753821244170064127201640787591121448502202604088842816311810865254170488312731671125886408586721885559952898500756995380302638784102020123230962685905195741196195316798081819484208015600143477420275916186644342646677630439608336930040998304649461332493494156266383403179407019398742829777226815609948387994634169600126707676735729694776729032498530204955831031350369327554717726011167209903282901758617124921937377180444561305055667155244906657553863264722772135705992259971359803,
    300099521360524468321379437258537375935795714472802024179314310592598937478383361800521823565993113013692339636083262934437565537356891105992144620395445035954970293499943439302667102536755608157681390081375130837461699407854774988574580107083642444306205584489355392587847458575351649794697404705782334336915638968560279008254475702520530611426698287711086038423508321432643598902444051810695577505184794225002274051571037194933544004074873500769045049063699170507256112115598127765438846960755337443485354699533559200001833788377512508064213318112829382298681294280881484993896320061962599025780816220731425794146689008759435660789236286036738405399148837108554318446518698861594206593837202333372262299862955839417250156620281159219502255676326847127607527972875378268765042898014840152054096458893059609741361550119928997840160757,
    23052656503719562460601667027763917573785261019992111791915512145484879194778484472405197793698268893667685813351693052731928815952882844205338569555351685906560190287402956954235267303626690525437877866888034273882638259375539762707267092560524382819498769507092872566031714339606880160068505512468887133070686753440897655659975384594337693966501658792795135761176338748965109167367224985173137806012933032997638575336634424029452274369085718585914705176618895334835422993724370205439424245415426410842349032685749430781320431245429641456496072051325693699295470603976647362039906683980345160141757716913855367016409618207824712743960208377438955052339179453996078252950393710201781978454450609231718241626467603121252995312523911496814477644276913005082476047576070384220865202588988863431008884167641451584807445883390524750926211236,
    12054113488958057458506144518157054445103636353163101295273133701108288035916597838517118982875154262959318356485289156552950128553051080612753119654886949006083593875049244646791514456976884178950462916764668810062150182451041951240014341410469743630322102372024309115449777899558750966820610788834201567995120055129999019712563661473293772165066603601646330949481273613949985563208644275483754479692720897967049805462124668020743006069071730403854993564966038437874786113318874169674797057310453607082657534281313631835249927278874076409875361694750919104460282141382720000887764545586466713111523972061701100089803699814204497381589543672211015379853367064205458146574027939175995038710633346655278123263839197255070082014735675320065054474252513937296118577296933564651329732969843549396207601294978122225807084294762139042332036048,
    12336805845506103816366957464991323695939067950673419785708965796070165721448106647113896734246150410524266565919704096216356596549761821768288032543563962379646800546864037530120575612597747933139675598705316947747905914165978709382964027525390165353252616288425576405941159337810805156512857676091658922379058925654951412261445264123290409907701595972588762369375073320397766977286658145339474690700255369782204075008280728652436809597766491239267404211716514836502836881628430969523315812667964399261924681628052026288677634469923594750379210443486482490304233823799308013376133417700070196182110357742926969631728549205558087826605306359001941361560673576999770143476503442012396483444877240773919126408692741879667761325687537748894430003714593578445170052910558834536369242748988208449252408795161874345436777974759845432257426283,
    24315024095878371130714913693960007034741596205957118661964296826464219361645748737950351477782930890858485021326076450239192539219581978634033336595720031517373601326888249769559980583922201340571378099726199110964854352062174126799355293446886414429687950026176690133778484589325797892098555308480497014928323130948556688434813544044098400236346521877609191826884260962969188027907585186761740427716793872492269644662633797299199546013579605863996324760868828080179070726532495256651697946528406377981686346561461395909537002336514330726162111680642483942285338247805865818684468690008872214641817861637618934881084182413911140230218036319366533322815824052268386259559399930832142010924772476827303041832352172489694730110245424621644390638354535549991191325962757671312131659224989564175357264790611696235109174894141735765909984742,
    25110879671087068137085173551959374976262762513899575466492077623199901833858026559763998748762855269945244881552472564145358836501262381028427052915706294694484597243245422545909517998234913143253551855649531810125417962793451164907188058438599054763845996823485486221939526888556708095948773700080157575233697224441079457148148337766362555783309658587406356409001291190549770312191241535796061000379016664877403899701599178269967669250509926802652113552549399087850873604375694183025482135105195212044456938621700540443259286132154289917104999904056253065652458128694444045738415040015348094964321974732417862369313958833256580698181837445841019855710238476382851825216883974345568896174004926222585148610289771336377635365144572720754615463535334952612541759845443272926005040854744384341559496399113087797468958187073195929002613998,
    2102785509281979588581342558516216899891278731603573607771727177963723904641849104597047769850006528679939121496565456917588553567875040832409906314762343443330541384940749786472977280887325762115118860467683439354034464248598829534884917684201284821980258074818006249142745784785209185741942501964545358918252465310414743990893362076307763221274914421216448469849425930820774434740449476093683572580847509262466393382358449231961605609984758317838277754498533931542865152514071839978181872048701682209440478271383411011985608480146120462415449627401076175957691952783608501533565923352440820960991473777070724347033381352989115724488032212347930436899135500723296168129200226389151840663060811862894615323400249675620635441920013038734794119537741561658164548690932466588003394867466414326201384035658338383979928335435609561754507280,
    16995659435767660428251062384458946654519506218610078015686201028930926027433749297841838315813620776759554243042998817259703955841831476620052233730739454377929415168066780874135173682429742759760809735792760933007017351613803169452319837093016209240928533369642263249220788100379406406443830291906745317841284059477487308397328432218504476832930777678108963070556651326327803145331692178965865503291392060108725743393835640645329914184275206586879690086552884214326454348125999163273193164014697591653574632893230498958193615866062144574498232212013642440632300113700999244390059621853128786249657568675611915654043657274561663300953002431385460558421127970643241473747491144635520404288255885938121303797610573916019421110650107094802015931564154806513128160596735758716554684266740503408687862990057231279355708638112490657876564609,
    12111905276129434786834221689498565821555346770645093398407812288873880420228764429376652355352790502106904260505843150943184810904676906030505888001495099319394589583556503654842611103863906982519187016306015296716289919143898619093243550571098171404992459870115388982393672886575794085137414914192977201732619397207591894896780434124212102391630413489441479595668815922403251147759278496067636887223788255398992734987387923113956948502853872903757442278413371326986582400118355799366377254043146165371472187863813138793355812420319949826455138931471803396036967363385677787566056866116968722449086529988947207683536559998901752334053570695497578883352077452488740663640266314414443060316124462015880364609113759389535188093548753311338061803968514794528593421212818860549866953940301098697030103228632777731047178664425915043668830994,
    486704328145982570254130746090384884362884001694800291854511224343156762895042893501308591707429137232560519491131331236189546952848992192507060013940013720946990326116093430602467622793165131293378034329283725825322444470480418737461431296652740423844871424404996703902181868938230303341621900782749931104431077636981716612379784999000041599249989895585807897435712478170343766228210023672489016261195184231607585618394944554633506367555198205786307426277221543919064976038760983727905645332450284700213048158989001374047317331923440399184310787172313074972038695530769710989284576860506070200261720710623785670768682693156930500965665628276958570333515978190740128365425871451248710037490322887725727962352704185849909119829746164684155056502161421384509724884058569282393642548659432258692634116624499756970034422313635788827394814,
    4947812526140505711057918510971513515421852969578422673373829579661047400957476992452913246566023914086322369534710582127992522341904845660070893164432113516387057048121946921223178809302770829736014795417680813443307626584677842233307480087292733608438792301060764609099726282871641674304207938784480600755081699873502171301628143021734972760319006559513500036415816280889705303744545793434114869537425965154346155068229021405553909761119745896723832853241884119140998398999712059971827963576391989019559880542120837422139648816052271586650832813787531030745335598417496549396923294981759811119074375106953161478023785211845854784745308856190471691537644231923512420217056246245951439201579209878346198840966111245510965690531761171237133216561410693463072868143680704168788101835820463228699926397278829608941945731791204414849556717,
    2395922164710605114828932235656201874150517668295212821923187281686475087568198720843630284687590129419297817985500352537383874381611611080492571815983811744186365870513533173534998481225659052279714367459547292546586954074620870993050693982613940352894343325353910261623293535328765140518860577886148548941847815779312789034317635647301497393165164687017257439562181671681283532007469888729698547246816695254072724408595559117850259947524926252581739318578318818220026274294636328375817980433209466652169025288957665439102352992525551259740972771419909144479660971122601226567842043964361033414164705409441583236382496680384145050534865921639406106859696055061983683673456398505414254265401293308979548417725456935670471745016984309371249892293506751788580836159521177198281813637143649882576638276229918031139311191452298378735517697,
    15793172490554923864581817096750425324172797843729791257373790884071872310822383955255801571835706674533814814491237354858208872756994259789607366824192007067515504743684841055554738637352834293018727661179901367939135351095746127729219991222085212468199918043767667089419368403190652957331982572168405044162669167442926257238435521343152067066096928520521626988423134538113801235549355362626742288059670113296468011424044436587050521185433281870478550892613636762652083933360351171845085403038432101213539377608585463257144160097042691876970163177331349974085120914128525689217742097312165192294431064025852200870682351237647555118800619439266812709219253938004152252297476147803646391179292015444152276013104342317712650114230885335344679662024936521934317670941922838234469422047598886761542815862882199775859858924782216462148318058,
    16122516048806403296132950701352915378861551508000608524184189319233427801536630430427819283915419311676390493739204712509862972619192409641870383915235280275750800583579761040519579867969977072393773674258068866928894945076512472121274854983301520156747558724235900650981382403837202103945357034614607324604522442844321500980922799200753459755459685349835344923944936751903890288076443387655188633908170951985702917151168519137720546247794768275456239395605165347637662423715105369950280100210250924180024597853758083008106993522602752558437784450111152149240194042989981095855692763195095664313975378760407582973799776446073537525355829472294563656978566198663309302810063698454851424700655433051497758444826912472035719091454338129639658200011061126905892363212510421746747182434615848201000520729330124799389176151348240511645286061,
    20942908128523739061458217026942348455341777960958365934890849449121281245878416031060920085500674259846541554560948865573582730570817862714920776307233278462535668950144180118646073471358334394488331659144096417826193232352517721006378871125639695796686264476848064281521496744211975350917255196172316235121365995220894822048618759381782578034213783488873247098724104070997938045025492403803018801045365644645685578644970287951602603283228613059261862473777028069975607877662195710780394948683560553187827136681519165617905361551888335828047264819214898609146126990338655909864530563422000947839984659135279495400058588427474142159170794553531066908501510451167982231684778864086780243455429747044899288588449507451251883111857857730438192447302144293019366527324046129972587049965941319737765039274610775241592333744914252750949245589,
    3546187615482998109483154246303663296901912327497505643583285085226588978084632638874498035616063175830816516640493597907947105499298473024930045452571462151835350544110184941693998121322292174697273353437765044755709803864967287157502079342844751177030220338211158291235185398990826791922160112762912704022759984831567896428714224798720176783446758660491980990731750607685899426435864836800175560692953050642839452310693778592028459221802265793334818358629535944718376994426375729832523503746327777375848509366706330193184806903975795132686484278531710107986530983870127189464352323357153793583776146575837068298770658841231287135250802920851200856231159884846630651061802025854404082220721842613276020475287051514724224488921361459538535671827522111444779806157838082260166928580283771335143532804027836056352794480044562220717180460,
    6740054215175372573705396634453624782270838131473364855194931560775088900980274250242108511250528930085150176813803279815177164397181809306350058513909362972259904889178437978078718813406559902891151466812601775210198241372218522854758161135008916162346529391489744663740072614141788401742370053582718420124259805910521911656046175182306811113935569821878945328932048087725218162974772361139534386373778175431746081817513737080185936764099931299344902844662920009429612795307613229081634603173869835443244572148605006968966522939619691823046779964252802248039358953335169635741036197522943446600385530150335969642681902606947874286354657939393461616826746213033992796250011734578623240769014488884584184717720432039788493437289104030708669648714380676855295328232621733553513145694772112697353632645331735485123041689793629065712773042,
    13693868414241600971870325335717332442257197315240368001638385240437416079771335793038839041343818380521550749599734271572881613648649977186357601549051792162718097962980711069964127732089257015789329236547335129848897042496266276683113248330827801897993147360741993443569397334742858517149923221302030681831288657885582027213158977411461345589131806577669923479510885967617456609922769751694098339389128226452621822780644045049130839606331313328456792362972386350114031326738158839408112408220735766287252394585361276809276455030445760700815217874958204693968858153424328799846244153468746748658290059424587528295642708175911999311025004215801739907199712330281642051045280497992127273610209812808661979633539733255841730307870037670573525629771640218851967033765094986439745529715751253745398431123965057440818036422457116467337901445,
    17219863718538451386558159287832751715592651864141016297750814029996265223417433829284094052452487760847126115588066017913647872110342743191404772110698162549607791711491147196940723801799378730249021879612982935057250692986037726873392171435359385157261828947795208051516579356236763046284453445573835285481714288608468697139278169894837360157757146392106419452581066222207358727675131307813656858863206718890813676355427194512565800409943041329394923542629016219350398316827646909560747124089995802572839415567801087828811590669177517583855479128120772965840490772948760329935189829976870590291296756730953692264864421615272945877898505963452991650307177490080334212187713743829513523979619761384552629801928083863170048645579853121576201118139077432599091439312059324093437624737040486077417730922795289098380232512018547882487468069,
    1392573184953666701583628052416178952625696689125118446387437298346836686534189543626440915335640470093079210532379140506745394836033991074085888920474793674068108484706004799695789173816774272194904793335149466890417484567345732928748731795303539664403770068689917158749267153733656982850953386581214423609399844947254252144034028566263814335950865965292542578717316144998485481669175113709099314205549624444311147683910660598744452792667641985720148969343127314768598545363419078369993993397734507021814542550803363574459477242599092964295109466265866938042476615316408627475422047621343778584023829365804339042404482942206907669001248255196379923360897807991581426152599050087485961129022611052727332720879314190986313965939429201929693498525281079332195675164080319863629981258228013661336945918480288357605717358741139996278786,
    3545491328890520642863395659647443165288339845991511389685144266325221025292192486979798848770357889382030033547194393541007339222317731210530314678985139123351255724695735180865424302383468165917627676629219970827762423365150111917519828664483294117632155483989184475013631246342901364265086374598736498422457704643037759529841619722501212089878895930452508871933563268365162146074722932919502799610490666974289781317925302389907478357428779617666976618932503634359565414732579726112158907761073957691245464600708271210318045972683330076744557795547283788929762808597452876160369165490833308724496977791043021431980579860247160982999741274551165020161224489608052002860370840024441456358286461546370029913871128691748885532068468040298803491353751275469344684418343593217844731879890518308723173454061716574915062419012126193659938347,
    6796453429167524786405325439242391002703149603517396330240949544438214910240337791993291996576305551150808468597835252453056320892249982382757951524446109517302293233036064564893968608317612143685646189715113489236404769445905148291487223270885921134231274621821098593634789854570434944323851411786778364485879721992602968244815153522387582967212003436861021020639872934556617282206004738035654560375592991249388001832336628688522065629828959445156763813067654399233722153271406068713376859023057448462105677329447498709652019202920471029239659758188813488046798674273139084909083826202306046827924899706360468968121799724845730234201508103064805365924213716320765072887276013453730386668612504642610781466779496948843751437481181512634245607785304773598923253025002248711210881236345179577884714293517272069903209473374741606879473999,
    5584218471674795530088593453990707450754244433558793652141430528406222007375388471885522866950233521254084480834389240583713298359441022686185494782142867123962320682665559295319310419942022545691290728547550983274803457304961248472907723151402171708309173703628237554484818588173941485203306614971126826116383728930214635898364713038262198675851712050786239242498986066822036598414587074713777435871952859651054276624571005725145380934354964366841971685599641001572143259875518275460831100589546762234751148043312518152806720116660674440326719627032206842340546110298605299015808612051109140994035008726839842390999284757738770249643307930996174933775399339531633484602756314688179541307108898545854561160303795553962576394127558410479558010057245929041312433713831573244558199525954624396374758343089470474677483489876553030959116854,
    7767076939085102848839467063970825582847507773607496110448738977729324248151518453256446968251019563696974064860480222090619956231778484452162591998350533392532733396222110550651539863065402141099506066876177575537888306695953250357005506861212728289646410054852801080793237954880830204641786475083603627011899113323666630112152199296355755075754910626799220850534377903517543163306688468845756806449212074038691838695160647863354303305156334555569562226675242836391133772619730361742911533928575853048185630200073586237432377255800294362840509828706693827611618688601085499384807413069081896093480623441814005085342546087642014413902852010657721438282317670894474412494620874451441140302511751085235083804615619259110064886109664332837012870567180928353106922120122756080375930869106803515342148917322674677432699314592798035213834496,
    7831831592174953183876771107126294748342849094710017770395338836705419811489323270146292249842381438318874651173965326394958432169281931875693944300782576489657619928022872302842226522131202068609136393345940642643765422572815567689589445808442021762986718024751699331385626013859687117940929488773321718644883434642364860365842320989692114699349793233225019053779245523575413707387174224549396998625325015085807796816618052482066443914705624632863451387085427223442192223154970760977894461709950399003787413740511451224657261164654199711933659215792774142923878517908478078370075013940354041133640455231422610420421694837451598711305881057028725931924757115271693495270235832853335721258497568150825889454541471462099942015359922810299517502746661664859362226125319100637917032707312949945744813392748056660620544034909821324715099011,
    7393867325516734286027289224964304625565847550405577289424795707488971663503794015585354635552389196211145968941763041108780578155697710857729734087011697334302359200074299385042211504041474924458189302107684520512424157790540257730817094059021757203478619256590549991704170822512709870640377127990524158095866970628496084631560460001088814170023328072902631293705215491574093728452554840821731724962095775287227360134610819875068350465823990887290095907793217479767554696191398318833859528863054876446048462097181228826529270621638738894544615963191430909673880110782442348096688404396583253660760054466663958904017459039322044607985450998456353087773298396651513726442632096609394305233828131727921593305139300665034672934717778430537029184690355152051586791651534606037817276912705969972361509117669280572947646380435381018620351037,
    0,
    696286592476833350791814026208089476312848344562797432503476183085212700860956222675212990947531371073454325197306546689006990032722540998133202598901702604025349203413420052409725685149373786061554856435439161525111810298654717561037519009306096851385510201264589032313765751381011749019424560898111205025668484925703987737258296702845449940514546531849040646175711915996538204498192096223834111979941481963652397551160223109743556333199341423747177604079170082896822983383888980708869431211105324312495470545099968270822492336981159946349692827757841063734771833396130354351717091514535817635415551138517041182837306053702906604651064048971120240253374076735305669936905467783841377994434179240379322822607684226581496279498065157781179254899874648663779427410942729148318385087401506415446568241740424612148638413207327333154817,
    16416348990830010867763894255233694383790325248678430122328352641133661206742874248588523221206285125848795152656634880220106618754891097887917802403734299236996149454933979547257318461098779548836768547552702104844483108393594910370595813097500380784537724607909573423248458304829336703693117603459018175707906128163277767116018474771033269773952136309729659083095093219928128148792680273317683025006804802575123939864771529505326819261171621762673395363143911622627984389514253965487729084097281385644937192022215677828215133846557735998094991025170708172201334611727389832192566751471948482203977080562719635463628486450417640741738697337284246716141408759404114152316103679349180353788602595085510223182904566843482856362694783056987486943039611358804991381728566567478589564099235589766299977197842128431040836977958562704234938438,
    5448442586128914604368955421162656132701107077012428296406310102047382856858148395586968231545218179440007239624417605636019260945458177875075022528875914770694154303564620330741458776877249590693984790270310290030277218848843420457178987335070779926671715937031865991815742337546928333486389040166326113581166944556229665555742884628782264201125459580874576545231175831758616824750087471191397077286783908351583447805812809769878805854709567915144374759277890767311441618698511253350819927063488467461899955994098445034267336717097806081270645825524977879656133225466741832422893045034511160738583919273303605051437979982783898953042264135977177182015100759350111324024130535369567458187635823622795280221766383926513308569406144674782716440858824306219841506440116231319343171066022550264018015826793178614175876874003805481585345402,
    11914159883871223385730017843183448730514346354956330341746900498638076577586638669717737707617661488812099378062255067144309467317417571686140141434184655785179802548169543019994188537989502207781740601082404833470281580142386786550150234962203432338477907720513615680198068558560562440059134697083833430263099461715687116141846354361911050206171574894810786295953667529283535568887777237051907447615204142276164578898656020708758473333297775603141246663409956546761090051293693526499125786306466477566939172442122362521839128060442206462347575734864229508011814934980761256554154443632549044950659822005608121183656757505594819594215384796997652660934139541768269260042836489642730131968514665998806571991173542908529806238487972359583426782369285595284031266616880371533500624970173987210357802327774063590171573545376444444716320770,
    17333358433115644270137203912150722573088666073598710510397971600071455932120232806482998437152653433280618802023950116042502121221204488836521917430659590219603832407087294945161686936840704451192383968538326625104852682960641859201794747564993645209226732863638737901273023507444390048417547967261255706997566353703769195937289126089948017000119231275629018357664707322289949099470534015794349261972076129400646182437323803424766747859523658515657729598766441253767737773077670277809532163000670873793415821583583412960532531071719894707251404304576816258540527978915489317434232160327792797669796226116629861951685692759962101184284304041012270101072861943634119070368756645383983467449261104842231853916944457648855207116635366323081975699167702683237637565517799949445612487036642038237856994057267728848055737088693253791339786969,
    19897085666619982729665314998942471857208193283875425961521968906571032483214189351692961529798327428049856597844961282381158977540070822571285732207010235309653080630428795311933236055036485585699854297333489264432396769665017394882244800781035780467884968147050172773052731758521051864885357200631298720680988204418267930077988052897933183599494712993642235919545892901982851772284236561266370419379363728613215986966428889742566406608026055052276073435971917473811752794532302327576180587479332710174542450043964252074438086338827345122362334783360745740619961815024864518130389787047069251106831182291217244182448279983533024184729101486209934092474181725804242943512839599352785858748179917084247392678140509677590142597477549903500220722447112801304310617741699954426874837170949662001852252401277536200858050727348923208856263759,
    7996155228003954200493190812320719242354938717938480907952146686055923308483204240586286467556328175155654342738348693939269016005340445452329083586659074909816841320144157672562554005980365949817270537067583521650036975247627566726421424163480415703892578832029862610763747789598561374878397827142408234324538113852216655010161315930003527578470221589915576400756959844024596269843647582011732927557045502764731306356770418311943542023218895876856609837988952929549923534117042558273167553224297941757665132736588143483944818365384782056473017039280709211500970836283428568254708584659503866480497383727341398784761323607969436078525220937695685292108148751257070028597247564328284770358304108021634339266588757379868745691623616187177696616053220553804008269618625079501748842535620336478044448208184537341546827526441752046050747488]

set_option maxHeartbeats 1800000 in
private theorem pFullInv :
    (pFullMinor.minor (z511JacobianZ pFull)).map (Int.cast : ℤ → ZMod 10007) *
      pFullMinor.inverse = 1 := by
  apply inverse_sound
  · apply matchesJacobian_of_sparse _ _ pFullPivotLookup
    · decide +kernel
    · intro i
      unfold z511DerivSparse
      rw [pFullPackedPoint_correct]
      rfl
  · apply packed_inverse_sound _ pFullProductQuotients rfl
    · apply allIndices_sound
      decide +kernel
    · intro i
      exact restrictRow_length_bound pFullPivotLookup (packedPointValue pFullPackedPoint)
        pFullPivotRows[i.val]
    · apply allIndices_sound
      decide +kernel
    · apply allIndices_sound
      decide +kernel

private theorem pFull_quad_zero : ∀ i : Fin 75, z511QuadZ pFull i = 0 := by
  have hz : ∀ i : Fin 75, z511QuadZOn (packedPointValue pFullPackedPoint) i = 0 := by
    apply allIndices_sound
    decide +kernel
  intro i
  unfold z511QuadZ
  rw [pFullPackedPoint_correct]
  exact hz i

theorem z511_pFull_integer_point (q : QuadExc 5 6) :
    MvPolynomial.eval (z511Point pFull) (ccdQuad ℤ 5 6 q) = 0 := by
  obtain ⟨i, rfl⟩ := z511Row_surjective q
  rw [z511_eval_at, pFull_quad_zero]

theorem z511_pFull_jacobian_rank_lower :
    70 ≤ (ccdJacobian ℚ 5 6 (z511PointQ pFull)).rank :=
  z511_rank_of_certificate pFull pFullMinor pFullInv


theorem z511_pH4_tangent_dim_bound :
    Module.finrank ℚ (LinearMap.ker (ccdJacobian ℚ 5 6 (z511PointQ pH4)).mulVecLin) ≤ 79 := by
  have h := (ccdJacobian ℚ 5 6 (z511PointQ pH4)).mulVecLin.finrank_range_add_finrank_ker
  change (ccdJacobian ℚ 5 6 (z511PointQ pH4)).rank + _ = _ at h
  rw [Module.finrank_pi, card_doubleExc] at h
  have hr := z511_pH4_jacobian_rank_lower
  change _ + _ = 150 at h
  omega

theorem z511_pH4_coordinate_data :
    (pH4.toArray.toList.filter (· != 0)).length = 49 ∧
    (pH4.toArray.toList.map Int.natAbs).foldl max 0 = 9 := by decide +kernel

theorem z511_pFull_max_coordinate :
    (pFull.toArray.toList.map Int.natAbs).foldl max 0 = 28 := by decide +kernel

theorem z511_pH4_hole_four_zero (e : DoubleExc 5 6) (h : e.1.val.2 = 4) :
    z511Point pH4 e = 0 := by
  have hinj : Function.Injective z511Col := fun i j hij =>
    Fin.ext ((z511Col_index i).symm.trans ((congrArg excIndex hij).trans (z511Col_index j)))
  have hsurj : Function.Surjective z511Col := by
    refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩).2
    rw [Fintype.card_fin, card_doubleExc]
    decide
  obtain ⟨i, rfl⟩ := hsurj e
  exact (show ∀ i : Fin 150, (z511Col i).1.val.2 = 4 → z511Point pH4 (z511Col i) = 0 by
    decide +kernel) i h

private def edge {n : ℕ} (a b : Fin n) (h : b ≠ a) : Pair n :=
  if h' : a < b then ⟨(a, b), h'⟩ else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt h') h⟩

private def contraction {n : ℕ} {R : Type*} [Neg R] [Zero R]
    (t : Pair n → R) (a b : Fin n) : R :=
  if h : b = a then 0 else if decide (b < a) then -t (edge a b h) else t (edge a b h)

private theorem contraction_cast {n : ℕ} (t : Pair n → ℤ) (a b : Fin n) :
    ((contraction t a b : ℤ) : ℚ) = contraction (fun e => (t e : ℚ)) a b := by
  by_cases h : b = a
  · simp [contraction, h]
  · by_cases hlt : b < a <;> simp [contraction, h, hlt]

private def holeProbe : Fin 5 → Fin 5 × Pair 6 :=
  ![(1, pair6 6), (0, pair6 6), (0, pair6 3), (0, pair6 5), (0, pair6 4)]

private def particleProbe : Fin 6 → Fin 6 × Pair 5 :=
  ![(1, pair5 2), (0, pair5 2), (0, pair5 3), (0, pair5 6), (0, pair5 1), (1, pair5 0)]

private def pFullHoleMinor : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    contraction (fun p => z511Point pFull (p, (holeProbe i).2)) j (holeProbe i).1

private def pFullParticleMinor : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    contraction (fun p => z511Point pFull ((particleProbe i).2, p)) j (particleProbe i).1

private def pFullHoleCertificate : MinorCertificate 5 5 5 where
  rows := #v[0, 1, 2, 3, 4]
  cols := #v[0, 1, 2, 3, 4]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 5 from #v[
    [(0, -1), (4, 5)],
    [(1, 1), (3, 1), (4, -1)],
    [(2, 1), (3, 1), (4, 1)],
    [(2, -1), (4, 1)],
    [(4, -1)]])[i.val]
  inverseRows := #v[
    720720055567355225878,
    720908180294786367488,
    721052292796897034240,
    144119586390802432,
    721008285943506927616]

private theorem pFullHole_det : (pFullHoleMinor.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  have hi : ∀ i : Fin 5, pFullHoleCertificate.rows[i.val] = i := by decide +kernel
  have hj : ∀ j : Fin 5, pFullHoleCertificate.cols[j.val] = j := by decide +kernel
  have hEq : pFullHoleCertificate.minor pFullHoleMinor = pFullHoleMinor := by
    ext i j
    rw [MinorCertificate.minor, Matrix.submatrix_apply, hi, hj]
  rw [← hEq]
  apply matrix_det_ne_zero_of_zmod_right_inv _ pFullHoleCertificate.inverse
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel

private def pFullParticleCertificate : MinorCertificate 6 6 6 where
  rows := #v[0, 1, 2, 3, 4, 5]
  cols := #v[0, 1, 2, 3, 4, 5]
  sparse := fun i => (show Vector (List (ℕ × ℤ)) 6 from #v[
    [(0, 1), (3, 1), (4, 1)],
    [(1, -1), (4, 1)],
    [(1, -1), (2, -1), (3, 1), (4, 1), (5, -1)],
    [(1, -4), (2, 4), (4, 12), (5, 4)],
    [(4, 1)],
    [(3, 1), (4, -1), (5, 1)]])[i.val]
  inverseRows := #v[
    105067619068968961,
    72057594201866240,
    11813720498961810031181824,
    720947232262272139264,
    72057594037927936,
    1180840803524556128256]

private theorem pFullParticle_det : (pFullParticleMinor.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  have hi : ∀ i : Fin 6, pFullParticleCertificate.rows[i.val] = i := by decide +kernel
  have hj : ∀ j : Fin 6, pFullParticleCertificate.cols[j.val] = j := by decide +kernel
  have hEq : pFullParticleCertificate.minor pFullParticleMinor = pFullParticleMinor := by
    ext i j
    rw [MinorCertificate.minor, Matrix.submatrix_apply, hi, hj]
  rw [← hEq]
  apply matrix_det_ne_zero_of_zmod_right_inv _ pFullParticleCertificate.inverse
  apply inverse_sound
  · apply allEntries_sound
    decide +kernel
  · apply allEntries_sound
    decide +kernel

theorem z511_pFull_hole_rank :
    Function.Injective (holeFlattening (z511PointQ pFull)) := by
  intro x y h
  apply Matrix.mulVec_injective_of_det_ne_zero pFullHole_det
  funext i
  have hi := congrFun h (holeProbe i)
  change (∑ j, contraction (fun p => z511PointQ pFull (p, (holeProbe i).2))
    j (holeProbe i).1 * x j) = _ at hi
  change (∑ j, (pFullHoleMinor i j : ℚ) * x j) = ∑ j, (pFullHoleMinor i j : ℚ) * y j
  have hc (j : Fin 5) :
      (pFullHoleMinor i j : ℚ) = contraction (fun p => z511PointQ pFull (p, (holeProbe i).2))
        j (holeProbe i).1 := by
    exact contraction_cast (fun p => z511Point pFull (p, (holeProbe i).2)) j (holeProbe i).1
  simp_rw [hc]
  exact hi

def particleFlattening (t : DoubleExc 5 6 → ℚ) :
    Matrix (Fin 6 × Pair 5) (Fin 6) ℚ :=
  Matrix.of fun (v, h) j => contraction (fun p => t (h, p)) j v

theorem z511_pFull_particle_rank :
    (particleFlattening (z511PointQ pFull)).rank = 6 := by
  apply le_antisymm (by simpa using Matrix.rank_le_card_width (particleFlattening (z511PointQ pFull)))
  have hr := Matrix.rank_of_det_ne_zero pFullParticle_det
  rw [Fintype.card_fin] at hr
  have h := Matrix.rank_submatrix_le (particleFlattening (z511PointQ pFull)) particleProbe id
  have hm : (pFullParticleMinor.map (Int.cast : ℤ → ℚ)) =
      (particleFlattening (z511PointQ pFull)).submatrix particleProbe id := by
    ext i j
    exact contraction_cast (fun p => z511Point pFull ((particleProbe i).2, p)) j (particleProbe i).1
  rw [← hm, hr] at h
  exact h

private def omitParticlePair (p : Pair 6) : Fin 4 ↪o Fin 6 :=
  let j : Fin 5 := ⟨p.val.2.val - 1, by have := p.val.2.isLt; omega⟩
  (Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb p.val.1)

private def syzColumn (h : Fin 5) (p : Pair 6) : QuadExc 5 6 :=
  (quadOf (Fin.succAboveOrderEmb h), quadOf (omitParticlePair p))

private def particleSign (p : Pair 6) : Bool := (p.val.1.val + p.val.2.val - 1) % 2 == 1

private def signValue (b : Bool) : ℚ := if b then -1 else 1

private noncomputable def signedCoordinate (ξ : Fin 5) (z : Fin 4 × Pair 6) :
    MvPolynomial (DoubleExc 5 6) ℚ :=
  let h := ξ.succAbove z.1
  let x := MvPolynomial.X (edge ξ h (ξ.succAbove_ne z.1), z.2)
  if (decide (h < ξ) ^^ (h.val % 2 == 1)) ^^ particleSign z.2 then -x else x

noncomputable def z511Syzygies (t : DoubleExc 5 6 → ℚ) :
    Matrix (Fin 5) (QuadExc 5 6) ℚ :=
  Matrix.of fun ξ q => MvPolynomial.eval t (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) q)

private theorem syzColumn_inj {h h' : Fin 5} {p p' : Pair 6}
    (H : syzColumn h p = syzColumn h' p') : h = h' ∧ p = p' := by
  have hh : ∀ a b : Fin 5, quadOf (Fin.succAboveOrderEmb a) =
      quadOf (Fin.succAboveOrderEmb b) → a = b := by decide +kernel
  have hp : ∀ a b : Pair 6, quadOf (omitParticlePair a) =
      quadOf (omitParticlePair b) → a = b := by decide +kernel
  exact ⟨hh _ _ (congrArg Prod.fst H), hp _ _ (congrArg Prod.snd H)⟩

set_option maxHeartbeats 700000 in
private theorem z511_syz_coordinate (t : DoubleExc 5 6 → ℚ) (ξ h : Fin 5) (p : Pair 6) :
    z511Syzygies t ξ (syzColumn h p) =
      signValue ((h.val % 2 == 1) ^^ particleSign p) * contraction (fun e => t (e,p)) ξ h := by
  have he : syzCoeff ℚ 6 ξ (RelEmbedding.refl _) (syzColumn h p) =
      ∑ z : Fin 4 × Pair 6,
        if syzColumn (ξ.succAbove z.1) z.2 = syzColumn h p then signedCoordinate ξ z else 0 := by
    unfold syzCoeff syzCoeffGen
    apply Finset.sum_congr rfl
    intro z _
    rfl
  change MvPolynomial.eval t (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) (syzColumn h p)) = _
  rw [he, map_sum]
  by_cases hn : h = ξ
  · subst h
    rw [show contraction (fun e => t (e,p)) ξ ξ = 0 by simp [contraction], mul_zero]
    apply Finset.sum_eq_zero
    intro z _
    have hf : syzColumn (ξ.succAbove z.1) z.2 ≠ syzColumn ξ p :=
      fun H => Fin.succAbove_ne _ _ (syzColumn_inj H).1
    simp [hf]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hn
    rw [Finset.sum_eq_single (a,p)]
    · simp only [ite_true, signedCoordinate, contraction, dite_eq_right hn]
      generalize hd : decide (ξ.succAbove a < ξ) = d
      generalize hh : ((ξ.succAbove a).val % 2 == 1) = b
      generalize hp : particleSign p = c
      cases d <;> cases b <;> cases c <;> simp [signValue]
    · intro z _ hz
      have hf : syzColumn (ξ.succAbove z.1) z.2 ≠ syzColumn (ξ.succAbove a) p := by
        intro H
        obtain ⟨h₁,h₂⟩ := syzColumn_inj H
        exact hz (Prod.ext (Fin.succAbove_right_injective h₁) h₂)
      simp [hf]
    · simp

def pFullSyzColumns (i : Fin 5) : QuadExc 5 6 :=
  syzColumn (holeProbe i).1 (holeProbe i).2

set_option maxHeartbeats 700000 in
theorem z511_pFull_syzygy_minor :
    ((z511Syzygies (z511PointQ pFull)).submatrix id pFullSyzColumns).det ≠ 0 := by
  let s (i : Fin 5) := signValue (((holeProbe i).1.val % 2 == 1) ^^ particleSign (holeProbe i).2)
  have h : (z511Syzygies (z511PointQ pFull)).submatrix id pFullSyzColumns =
      (pFullHoleMinor.map (Int.cast : ℤ → ℚ))ᵀ * Matrix.diagonal s := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, pFullSyzColumns, z511_syz_coordinate,
      Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, pFullHoleMinor,
      Matrix.of_apply, contraction_cast]
    exact mul_comm _ _
  rw [h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero pFullHole_det (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  unfold s signValue
  split <;> norm_num

theorem z511_pFull_syzygy_annihilates :
    z511Syzygies (z511PointQ pFull) * ccdJacobian ℚ 5 6 (z511PointQ pFull) = 0 := by
  ext ξ j
  change ∑ q, MvPolynomial.eval (z511PointQ pFull) (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) q) *
    ccdJacobian ℚ 5 6 (z511PointQ pFull) q j = 0
  apply syzygy_in_jacobian_left_kernel
  intro q
  obtain ⟨i, rfl⟩ := z511Row_surjective q
  rw [z511_eval_at_rat, pFull_quad_zero, Int.cast_zero]

theorem z511_pFull_jacobian_rank :
    (ccdJacobian ℚ 5 6 (z511PointQ pFull)).rank = 70 := by
  apply le_antisymm _ z511_pFull_jacobian_rank_lower
  have hl := Matrix.rank_submatrix_le (z511Syzygies (z511PointQ pFull)) id pFullSyzColumns
  rw [Matrix.rank_of_det_ne_zero z511_pFull_syzygy_minor, Fintype.card_fin] at hl
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero z511_pFull_syzygy_annihilates
  rw [card_quadExc] at h
  change _ + _ ≤ 75 at h
  omega

theorem z511_pFull_tangent_dim :
    Module.finrank ℚ (LinearMap.ker (ccdJacobian ℚ 5 6 (z511PointQ pFull)).mulVecLin) = 80 := by
  have h := (ccdJacobian ℚ 5 6 (z511PointQ pFull)).mulVecLin.finrank_range_add_finrank_ker
  change (ccdJacobian ℚ 5 6 (z511PointQ pFull)).rank + _ = _ at h
  rw [z511_pFull_jacobian_rank, Module.finrank_pi, card_doubleExc] at h
  change 70 + _ = 150 at h
  omega

private def z511H4Rows (i : Fin 71) : QuadExc 5 6 := z511Row pH4Minor.rows[i.val]
private def z511H4Cols (j : Fin 71) : DoubleExc 5 6 := z511Col pH4Minor.cols[j.val]

noncomputable def z511SyzygyDetK (K : Type*) [CommRing K] : MvPolynomial (DoubleExc 5 6) K :=
  (Matrix.of (fun (i j : Fin 5) => syzCoeff K 6 i (RelEmbedding.refl _) (pFullSyzColumns j))).det

noncomputable def z511JacobianDetK (K : Type*) [CommRing K] : MvPolynomial (DoubleExc 5 6) K :=
  (Matrix.of fun (i j : Fin 71) => MvPolynomial.pderiv (z511H4Cols j)
    (ccdQuad K 5 6 (z511H4Rows i))).det

noncomputable def z511SyzygyDet : MvPolynomial (DoubleExc 5 6) ℚ := z511SyzygyDetK ℚ

noncomputable def z511JacobianDet : MvPolynomial (DoubleExc 5 6) ℚ := z511JacobianDetK ℚ

def z511PointK (K : Type*) [CommRing K] (t : Vector ℤ 150) (e : DoubleExc 5 6) : K :=
  (z511Point t e : K)

noncomputable def z511ZeroSet (K : Type*) [CommRing K] : Set (DoubleExc 5 6 → K) :=
  {t | ∀ q : QuadExc 5 6, MvPolynomial.eval t (ccdQuad K 5 6 q) = 0}

noncomputable def z511RationalZeroSet : Set (DoubleExc 5 6 → ℚ) := z511ZeroSet ℚ

noncomputable def z511SyzygiesK (K : Type*) [CommRing K] (t : DoubleExc 5 6 → K) :
    Matrix (Fin 5) (QuadExc 5 6) K :=
  Matrix.of fun ξ q => MvPolynomial.eval t (syzCoeff K 6 ξ (RelEmbedding.refl _) q)

private theorem z511_eval_syz_detK {K : Type*} [CommRing K] (t : DoubleExc 5 6 → K) :
    MvPolynomial.eval t (z511SyzygyDetK K) = ((z511SyzygiesK K t).submatrix id pFullSyzColumns).det := by
  rw [z511SyzygyDetK, (MvPolynomial.eval t).map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    z511SyzygiesK, id_eq]

private theorem z511_eval_jac_detK {K : Type*} [CommRing K] (t : DoubleExc 5 6 → K) :
    MvPolynomial.eval t (z511JacobianDetK K) =
      ((ccdJacobian K 5 6 t).submatrix z511H4Rows z511H4Cols).det := by
  rw [z511JacobianDetK, (MvPolynomial.eval t).map_det]
  apply congrArg Matrix.det
  ext i j
  rfl

private theorem z511_eval_ccdQuad_K (K : Type*) [CommRing K] (t : Vector ℤ 150) (q : QuadExc 5 6) :
    MvPolynomial.eval (z511PointK K t) (ccdQuad K 5 6 q) =
      ((MvPolynomial.eval (z511Point t) (ccdQuad ℤ 5 6 q) : ℤ) : K) := by
  rw [eval_ccdQuad, eval_ccdQuad]
  change _ = (Int.castRingHom K).toAddMonoidHom (quadSum q (fun u w => z511Point t u * z511Point t w))
  rw [map_quadSum]
  congr 1
  ext u w
  simp [z511PointK]

private theorem z511_syz_eval_cast (K : Type*) [Field K] [CharZero K]
    (t : Vector ℤ 150) (ξ : Fin 5) (q : QuadExc 5 6) :
    MvPolynomial.eval (z511PointK K t) (syzCoeff K 6 ξ (RelEmbedding.refl _) q) =
      ((MvPolynomial.eval (z511PointQ t) (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) q) : ℚ) : K) := by
  have hcast : ∀ b : Bool, ∀ e : DoubleExc 5 6,
      MvPolynomial.eval (z511PointK K t) (if b then -(MvPolynomial.X e : MvPolynomial (DoubleExc 5 6) K) else MvPolynomial.X e) =
      ((MvPolynomial.eval (z511PointQ t) (if b then -(MvPolynomial.X e : MvPolynomial (DoubleExc 5 6) ℚ) else MvPolynomial.X e) : ℚ) : K) := by
    intro b e
    cases b <;> simp [z511PointK, z511PointQ]
  unfold syzCoeff syzCoeffGen
  rw [map_sum, map_sum, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h
  · exact hcast _ _
  · simp

private theorem z511_pderiv_eval_cast (K : Type*) [Field K] [CharZero K]
    (t : Vector ℤ 150) (q : QuadExc 5 6) (e : DoubleExc 5 6) :
    ccdJacobian K 5 6 (z511PointK K t) q e = ((ccdJacobian ℚ 5 6 (z511PointQ t) q e : ℚ) : K) := by
  let pK : MvPolynomial (DoubleExc 5 6) K →+ K :=
    (MvPolynomial.eval (z511PointK K t)).toAddMonoidHom.comp (MvPolynomial.pderiv e).toAddMonoidHom
  let pQ : MvPolynomial (DoubleExc 5 6) ℚ →+ K :=
    (Rat.castHom K).toAddMonoidHom.comp
      ((MvPolynomial.eval (z511PointQ t)).toAddMonoidHom.comp (MvPolynomial.pderiv e).toAddMonoidHom)
  change pK (ccdQuad K 5 6 q) = pQ (ccdQuad ℚ 5 6 q)
  rw [ccdQuad_eq_quadSum, ccdQuad_eq_quadSum, map_quadSum pK, map_quadSum pQ]
  congr 1
  ext u w
  change MvPolynomial.eval (z511PointK K t) (MvPolynomial.pderiv e (MvPolynomial.X u * MvPolynomial.X w)) =
    ((MvPolynomial.eval (z511PointQ t) (MvPolynomial.pderiv e (MvPolynomial.X u * MvPolynomial.X w)) : ℚ) : K)
  by_cases hu : u = e <;> by_cases hw : w = e <;>
    simp [z511PointK, z511PointQ, hu, hw]

private theorem det_map_ratCast {n : ℕ} (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin n) (Fin n) ℚ) :
    (M.map (Rat.cast : ℚ → K)).det = (M.det : K) := by
  exact ((Rat.castHom K).map_det M).symm

/-- Over any field `K` of characteristic zero (including `ℚ`, `ℝ`, and `ℂ`), the affine
zero locus `Z(5,11)(K) ⊆ K¹⁵⁰` is Zariski-reducible: it is covered by the two closed
hypersurface sections `V(z511SyzygyDetK K)` and `V(z511JacobianDetK K)`, and neither
section contains the whole zero locus (witnessed by `pFull` and `pH4`). -/
theorem z511_reducible_over_charZero_field (K : Type*) [Field K] [CharZero K] :
    (∀ t ∈ z511ZeroSet K, MvPolynomial.eval t (z511SyzygyDetK K) = 0 ∨
      MvPolynomial.eval t (z511JacobianDetK K) = 0) ∧
    (z511PointK K pFull ∈ z511ZeroSet K ∧
      MvPolynomial.eval (z511PointK K pFull) (z511SyzygyDetK K) ≠ 0) ∧
    (z511PointK K pH4 ∈ z511ZeroSet K ∧
      MvPolynomial.eval (z511PointK K pH4) (z511JacobianDetK K) ≠ 0) := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t ht
    rw [z511_eval_syz_detK, z511_eval_jac_detK]
    by_cases hs : ((z511SyzygiesK K t).submatrix id pFullSyzColumns).det = 0
    · exact Or.inl hs
    right
    by_contra hd
    have hm : z511SyzygiesK K t * ccdJacobian K 5 6 t = 0 := by
      ext i j
      exact syzygy_in_jacobian_left_kernel t ht i (RelEmbedding.refl _) j
    have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hm
    rw [card_quadExc] at h
    change _ + _ ≤ 75 at h
    have hl := Matrix.rank_submatrix_le (z511SyzygiesK K t) id pFullSyzColumns
    rw [Matrix.rank_of_det_ne_zero hs, Fintype.card_fin] at hl
    have hj := Matrix.rank_submatrix_le (ccdJacobian K 5 6 t) z511H4Rows z511H4Cols
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hj
    omega
  · intro q
    obtain ⟨i, rfl⟩ := z511Row_surjective q
    rw [z511_eval_ccdQuad_K, z511_eval_at, pFull_quad_zero, Int.cast_zero]
  · rw [z511_eval_syz_detK]
    have hmat : (z511SyzygiesK K (z511PointK K pFull)).submatrix id pFullSyzColumns =
        ((z511Syzygies (z511PointQ pFull)).submatrix id pFullSyzColumns).map (Rat.cast : ℚ → K) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.map_apply, z511SyzygiesK, z511Syzygies,
        Matrix.of_apply, id_eq]
      exact z511_syz_eval_cast K pFull i (pFullSyzColumns j)
    rw [hmat, det_map_ratCast]
    exact Rat.cast_ne_zero.mpr z511_pFull_syzygy_minor
  · intro q
    obtain ⟨i, rfl⟩ := z511Row_surjective q
    rw [z511_eval_ccdQuad_K, z511_eval_at, pH4_quad_zero, Int.cast_zero]
  · rw [z511_eval_jac_detK]
    have hmat : (ccdJacobian K 5 6 (z511PointK K pH4)).submatrix z511H4Rows z511H4Cols =
        ((ccdJacobian ℚ 5 6 (z511PointQ pH4)).submatrix z511H4Rows z511H4Cols).map (Rat.cast : ℚ → K) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.map_apply]
      exact z511_pderiv_eval_cast K pH4 (z511H4Rows i) (z511H4Cols j)
    rw [hmat, det_map_ratCast]
    apply Rat.cast_ne_zero.mpr
    have he : (ccdJacobian ℚ 5 6 (z511PointQ pH4)).submatrix z511H4Rows z511H4Cols =
        (pH4Minor.minor (z511JacobianZ pH4)).map (Int.cast : ℤ → ℚ) := by
      ext i j
      exact z511_jac_at pH4 pH4Minor.rows[i.val] pH4Minor.cols[j.val]
    rw [he]
    exact matrix_det_ne_zero_of_zmod_right_inv _ _ pH4Inv

/-- Rational-point specialization (`K = ℚ`) of `z511_reducible_over_charZero_field`. -/
theorem z511_reducible_over_rat :
    (∀ t ∈ z511RationalZeroSet, MvPolynomial.eval t z511SyzygyDet = 0 ∨
      MvPolynomial.eval t z511JacobianDet = 0) ∧
    (z511PointQ pFull ∈ z511RationalZeroSet ∧
      MvPolynomial.eval (z511PointQ pFull) z511SyzygyDet ≠ 0) ∧
    (z511PointQ pH4 ∈ z511RationalZeroSet ∧
      MvPolynomial.eval (z511PointQ pH4) z511JacobianDet ≠ 0) :=
  z511_reducible_over_charZero_field ℚ

end Witnesses

end Certificates

section Bilinear
variable {R : Type*} [CommRing R]

private def xEmbed (e : DoubleExc 4 5) : DoubleExc 5 5 :=
  (⟨(e.1.val.1.castSucc, e.1.val.2.castSucc), e.1.property⟩, e.2)

private def insertX (x : DoubleExc 4 5 → R) (e : DoubleExc 5 5) : R :=
  if h : e.1.val.2.val < 4 then
    x (⟨(⟨e.1.val.1.val, lt_trans e.1.property h⟩, ⟨e.1.val.2.val, h⟩),
      e.1.property⟩, e.2)
  else 0

private def insertY (y : Fin 4 × Pair 5 → R) (e : DoubleExc 5 5) : R :=
  if e.1.val.2.val < 4 then 0
  else y (⟨e.1.val.1.val, lt_of_lt_of_le e.1.property (Nat.le_of_lt_succ e.1.val.2.isLt)⟩, e.2)

def z510Split (x : DoubleExc 4 5 → R) (y : Fin 4 × Pair 5 → R) (e : DoubleExc 5 5) : R :=
  insertX x e + insertY y e

private def yEmbed (e : Fin 4 × Pair 5) : DoubleExc 5 5 :=
  (⟨(e.1.castSucc, ⟨4, by decide⟩), by exact e.1.isLt⟩, e.2)

theorem z510Split_restrict (x : DoubleExc 4 5 → R) (y : Fin 4 × Pair 5 → R) :
    (∀ e : DoubleExc 4 5, z510Split x y (xEmbed e) = x e) ∧
    (∀ e : Fin 4 × Pair 5, z510Split x y (yEmbed e) = y e) := by
  constructor
  · intro e
    have hlt : e.1.val.2.val < 4 := e.1.val.2.isLt
    simp [z510Split, insertX, insertY, xEmbed, hlt]
  · intro e
    simp [z510Split, insertX, insertY, yEmbed]

theorem z510Split_surjective (t : DoubleExc 5 5 → R) :
    ∃ x y, z510Split x y = t := by
  refine ⟨fun e => t (xEmbed e), fun e => t (yEmbed e), ?_⟩
  ext e
  by_cases h : e.1.val.2.val < 4
  · simp only [z510Split, insertX, insertY, h, dite_true, ite_true, add_zero]
    congr 1
  · have h4 : e.1.val.2 = ⟨4, by decide⟩ := by
      apply Fin.ext
      have hlt : e.1.val.2.val < 5 := e.1.val.2.isLt
      change e.1.val.2.val = 4
      omega
    simp only [z510Split, insertX, insertY, h, dite_false, ite_false, zero_add]
    congr 1
    exact Prod.ext (Subtype.ext (Prod.ext (Fin.ext rfl) h4.symm)) rfl

private def baseHole : Fin 4 ↪o Fin 5 := Fin.castLEOrderEmb (by decide)

theorem z510_base_quadrics (q : Quad4 5) :
    ccdQuad R 5 5 (quadOf baseHole, q) =
      MvPolynomial.rename xEmbed (ccdQuad R 4 5 (quadOf (RelEmbedding.refl _), q)) := by
  rw [ccdQuad_eq_quadSum, ccdQuad_eq_quadSum]
  let f := MvPolynomial.rename (R := R) xEmbed
  have he : f (quadSum (quadOf (RelEmbedding.refl _), q) (fun u w => MvPolynomial.X u * MvPolynomial.X w)) =
      quadSum (quadOf (RelEmbedding.refl _), q) (fun u w => f (MvPolynomial.X u * MvPolynomial.X w)) :=
    map_quadSum f.toRingHom.toAddMonoidHom _ _
  change _ = f _
  rw [he]
  simp only [f, map_mul, MvPolynomial.rename_X, quadSum, quadOrder_quadOf]
  rfl

private theorem z510_mixed_hole (i : Fin 4) (a : Fin 3) :
    let H := holeQuad5 i.succ
    let x := (embedPair H (firstPair a)).val.2.val
    let y := (embedPair H (secondPair a)).val.2.val
    (x < 4 ∧ ¬ y < 4) ∨ (¬ x < 4 ∧ y < 4) := by
  revert i a
  decide +kernel

private theorem z510_product {x : DoubleExc 4 5 → R} {y : Fin 4 × Pair 5 → R}
    (i : Fin 4) (q : Quad4 5) (a b : Fin 3) (c : Bool) :
    let e := quadFactors (holeQuad5 i.succ) (quadOrder q) a b c
    z510Split x y e.1 * z510Split x y e.2 =
      insertX x e.1 * insertY y e.2 + insertY y e.1 * insertX x e.2 := by
  have h := z510_mixed_hole i a
  change (_ < 4 ∧ ¬ _ < 4) ∨ (¬ _ < 4 ∧ _ < 4) at h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> cases c <;>
    simp [quadFactors, z510Split, insertX, insertY, h₁, h₂]

def z510Bilinear (i : Fin 4) (q : Quad4 5) (x : DoubleExc 4 5 → R)
    (y : Fin 4 × Pair 5 → R) : R :=
  quadSumOn (holeQuad5 i.succ) (quadOrder q) (fun u v =>
    insertX x u * insertY y v + insertY y u * insertX x v)

theorem z510_mixed_quadrics (i : Fin 4) (q : Quad4 5) (x : DoubleExc 4 5 → R)
    (y : Fin 4 × Pair 5 → R) :
    MvPolynomial.eval (z510Split x y) (ccdQuad R 5 5 (quadOf (holeQuad5 i.succ), q)) =
      z510Bilinear i q x y := by
  rw [eval_ccdQuad]
  simp only [quadSum, quadOrder_quadOf, z510Bilinear, quadSumOn, quadSumBy]
  simp_rw [z510_product (x := x) (y := y) i q]

private theorem quadSumOn_add {R : Type*} [CommRing R] {d v : ℕ}
    (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v)
    (f g : DoubleExc d v → DoubleExc d v → R) :
    quadSumOn H V (fun u v => f u v + g u v) = quadSumOn H V f + quadSumOn H V g := by
  simp [quadSumOn, quadSumBy, threeSum, signed]
  abel

private theorem quadSumOn_mul {R : Type*} [CommRing R] {d v : ℕ}
    (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v)
    (s : R) (f : DoubleExc d v → DoubleExc d v → R) :
    quadSumOn H V (fun u v => s * f u v) = s * quadSumOn H V f := by
  simp [quadSumOn, quadSumBy, threeSum, signed, mul_add]

theorem z510_mixed_bilinear (i : Fin 4) (q : Quad4 5) (s : R)
    (x x' : DoubleExc 4 5 → R) (y y' : Fin 4 × Pair 5 → R) :
    z510Bilinear i q (x + x') y = z510Bilinear i q x y + z510Bilinear i q x' y ∧
    z510Bilinear i q x (y + y') = z510Bilinear i q x y + z510Bilinear i q x y' ∧
    z510Bilinear i q (s • x) y = s * z510Bilinear i q x y ∧
    z510Bilinear i q x (s • y) = s * z510Bilinear i q x y := by
  have ax (e) : insertX (x + x') e = insertX x e + insertX x' e := by
    unfold insertX
    split <;> simp
  have ay (e) : insertY (y + y') e = insertY y e + insertY y' e := by
    unfold insertY
    split <;> simp
  have sx (e) : insertX (s • x) e = s * insertX x e := by
    unfold insertX
    split <;> simp
  have sy (e) : insertY (s • y) e = s * insertY y e := by
    unfold insertY
    split <;> simp
  unfold z510Bilinear
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [ax]
    rw [← quadSumOn_add]
    congr 1
    funext u v
    ring
  · simp_rw [ay]
    rw [← quadSumOn_add]
    congr 1
    funext u v
    ring
  · simp_rw [sx]
    rw [← quadSumOn_mul]
    congr 1
    funext u v
    ring
  · simp_rw [sy]
    rw [← quadSumOn_mul]
    congr 1
    funext u v
    ring

theorem z510_mixed_zero (i : Fin 4) (q : Quad4 5) (x : DoubleExc 4 5 → R) :
    MvPolynomial.eval (z510Split x 0) (ccdQuad R 5 5 (quadOf (holeQuad5 i.succ), q)) = 0 := by
  rw [z510_mixed_quadrics]
  simp [z510Bilinear, quadSumOn, quadSumBy, insertY, threeSum, signed]

theorem z510_split_coordinate_counts :
    Fintype.card (DoubleExc 4 5) = 60 ∧ Fintype.card (Fin 4 × Pair 5) = 40 := by
  constructor
  · rw [card_doubleExc]
    decide
  · rw [Fintype.card_prod, Fintype.card_fin, card_pair]
    decide

theorem z510_hole_quad_cases (h : Quad4 5) :
    h = quadOf baseHole ∨ ∃ i : Fin 4, h = quadOf (holeQuad5 i.succ) := by
  have hinj : ∀ i j : Fin 5, quadOf (holeQuad5 i) = quadOf (holeQuad5 j) → i = j := by
    decide +kernel
  have hsurj : Function.Surjective (quadOf ∘ holeQuad5) := by
    refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩).2
    rw [Fintype.card_fin, card_quad4]
    decide
  obtain ⟨i, rfl⟩ := hsurj h
  refine Fin.cases ?_ (fun j => Or.inr ⟨j, rfl⟩) i
  left
  change quadOf (holeQuad5 0) = _
  congr 1
  ext j
  fin_cases j <;> rfl

end Bilinear

section Segre
open scoped PowerSeries
open PowerSeries

def fultonDelta (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  (2 : ℤ)^k - ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) * 2^(k - j) * s j

private noncomputable def twoHyperplanes : ℤ⟦X⟧ := 1 + C 2 * X

private theorem twoHyperplanes_coeff (k j : ℕ) (hj : j ≤ k) :
    coeff (k-j) (twoHyperplanes^k) = (k.choose j : ℤ) * 2^(k-j) := by
  rw [twoHyperplanes, add_comm 1, add_pow, map_sum,
    Finset.sum_eq_single (k-j)]
  · simp only [one_pow, mul_one, mul_pow, coeff_mul_natCast, ← map_pow, coeff_C_mul_X_pow]
    simp [Nat.choose_symm hj, mul_comm]
  · intro a _ ha
    simp only [one_pow, mul_one, mul_pow, coeff_mul_natCast, ← map_pow, coeff_C_mul_X_pow]
    simp [Ne.symm ha]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

theorem fultonDelta_coeff (s : ℕ → ℤ) (k : ℕ) :
    fultonDelta s k = 2^k - coeff k (PowerSeries.mk s * twoHyperplanes^k) := by
  rw [fultonDelta, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (PowerSeries.mk s) * coeff j (twoHyperplanes^k))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_mk, twoHyperplanes_coeff k j (by simpa using hj)]
  ring

private def geometric : ℤ⟦X⟧ := PowerSeries.mk (fun j => (-1 : ℤ)^j)

private theorem geometric_mul : geometric * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp [geometric, coeff_mk]
  | succ n => simp [geometric, coeff_mk, PowerSeries.coeff_one, pow_succ]

private theorem twoHyperplanes_isUnit : IsUnit twoHyperplanes := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [twoHyperplanes]

private noncomputable def twoUnit : (ℤ⟦X⟧)ˣ := twoHyperplanes_isUnit.unit

private theorem twoUnit_val : (twoUnit : ℤ⟦X⟧) = twoHyperplanes :=
  IsUnit.unit_spec twoHyperplanes_isUnit

/-- Coefficients of 2^r X^(r+1) / ((1+X)(1+2X)^r) for the base scheme
cut out by one linear equation and r quadrics. -/
private noncomputable def completeIntersectionSegreSeries (r : ℕ) : ℤ⟦X⟧ :=
  (geometric * (↑(twoUnit⁻¹ ^ r : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * C ((2 : ℤ)^r)) * X^(r+1)

noncomputable def completeIntersectionSegre (r k : ℕ) : ℤ :=
  coeff k (completeIntersectionSegreSeries r)

private theorem pow_geometric_coeff (d : ℕ) :
    coeff d (geometric * twoHyperplanes^(d+1)) = 2^(d+1) - 1 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i geometric * coeff j (twoHyperplanes^(d+1)))]
  have hb := add_pow (-1 : ℤ) 2 (d+1)
  rw [show (-1 : ℤ) + 2 = 1 by decide, one_pow, Finset.sum_range_succ'] at hb
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hb
  have hsum : (∑ j ∈ Finset.range (d+1), (-1 : ℤ)^(j+1) * 2^(d+1-(j+1)) *
       ((d+1).choose (j+1) : ℤ)) =
        -(∑ j ∈ Finset.range (d+1), (-1 : ℤ)^j * ((d+1).choose (j+1) : ℤ) * 2^(d-j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  rw [hsum] at hb
  have hconv : (∑ j ∈ Finset.range (d + 1),
      coeff j geometric * coeff (d-j) (twoHyperplanes^(d+1))) =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ)^j * ((d+1).choose (j+1) : ℤ) * 2^(d-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j + 1 ≤ d + 1 := by have := Finset.mem_range.mp hj; omega
    rw [show d-j = d+1-(j+1) by omega, twoHyperplanes_coeff _ _ hj', Nat.add_sub_add_right]
    simp [geometric, coeff_mk, mul_assoc]
  rw [hconv]
  linarith

theorem fultonDelta_complete_intersection (r k : ℕ) :
    fultonDelta (completeIntersectionSegre r) k = 2^(min k r) := by
  rw [fultonDelta_coeff]
  have hs : PowerSeries.mk (completeIntersectionSegre r) = completeIntersectionSegreSeries r := by
    ext j
    simp [completeIntersectionSegre, coeff_mk]
  rw [hs, completeIntersectionSegreSeries, mul_right_comm, coeff_mul_X_pow']
  by_cases h : k ≤ r
  · rw [ite_eq_right (by omega), min_eq_left h, sub_zero]
  · have hkr : r ≤ k := by omega
    have hprod : (↑(twoUnit⁻¹ ^ r : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * twoHyperplanes^k =
        twoHyperplanes^(k-r) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkr, pow_add]
      rw [← mul_assoc, ← twoUnit_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_mul]
    rw [ite_eq_left (by omega), min_eq_right hkr]
    rw [show geometric * (↑(twoUnit⁻¹ ^ r : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * C (2^r) * twoHyperplanes^k =
        geometric * ((↑(twoUnit⁻¹ ^ r : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * twoHyperplanes^k) * C (2^r) by ring,
      hprod, coeff_mul_C, show k-r = k-(r+1)+1 by omega, pow_geometric_coeff]
    rw [sub_mul, one_mul, ← pow_add, show k-(r+1)+1+r = k by omega]
    ring

theorem fultonDelta_complete_intersection_sum (r m : ℕ) (hr : r ≤ m) :
    ∑ k ∈ Finset.range (m+1), fultonDelta (completeIntersectionSegre r) k =
      ((m-r+2 : ℕ) : ℤ) * 2^r - 1 := by
  simp_rw [fultonDelta_complete_intersection]
  have hgeom (r : ℕ) : ∑ k ∈ Finset.range r, (2 : ℤ)^k = 2^r - 1 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [show m+1 = r+(m-r+1) by omega, Finset.sum_range_add]
  have hleft : (∑ k ∈ Finset.range r, (2 : ℤ)^(min k r)) = 2^r - 1 := by
    rw [← hgeom]
    exact Finset.sum_congr rfl fun k hk => by rw [min_eq_left (by simpa using le_of_lt (Finset.mem_range.mp hk))]
  have hright : (∑ k ∈ Finset.range (m-r+1), (2 : ℤ)^(min (r+k) r)) =
      ((m-r+1 : ℕ) : ℤ) * 2^r := by
    simp
  rw [hleft, hright, Nat.cast_add, Nat.cast_add]
  push_cast
  ring

theorem z410_exact_ccdeg :
    ∑ k ∈ Finset.range (90 + 1), fultonDelta (completeIntersectionSegre 15) k = 2523135 := by
  rw [fultonDelta_complete_intersection_sum 15 90 (by decide)]
  norm_num

theorem z411_exact_ccdeg :
    ∑ k ∈ Finset.range (126 + 1), fultonDelta (completeIntersectionSegre 35) k = 3195455668223 := by
  rw [fultonDelta_complete_intersection_sum 35 126 (by decide)]
  norm_num

theorem z510_exact_ccdeg :
    ∑ k ∈ Finset.range (100 + 1), fultonDelta (completeIntersectionSegre 25) k = 2583691263 := by
  rw [fultonDelta_complete_intersection_sum 25 100 (by decide)]
  norm_num

private def twistedCubicSegre (j : ℕ) : ℤ := if j = 3 then 3 else if j = 4 then -13 else 0

theorem fultonDelta_twisted_cubic_three :
    ∑ k ∈ Finset.range 4, fultonDelta twistedCubicSegre k = 12 := by
  norm_num [fultonDelta, twistedCubicSegre, Finset.sum_range_succ, Nat.choose]

theorem fultonDelta_twisted_cubic_four :
    ∑ k ∈ Finset.range 5, fultonDelta twistedCubicSegre k = 17 := by
  norm_num [fultonDelta, twistedCubicSegre, Finset.sum_range_succ, Nat.choose]

end Segre

section Schubert
open Polynomial

theorem schubert_deg_Z_V5 :
    ((1 + 4*X + 7*X^2 + 6*X^3 + 3*X^4 : Polynomial ℤ)^10 *
      (32 - 64*X + 56*X^2 - 24*X^3 + 6*X^4)^5).coeff 5 = 5092002496512 := by
  ring_nf
  norm_num [coeff_X_pow, coeff_X, coeff_ofNat_succ, coeff_one]

theorem schubert_deg_Z_H4 :
    ((1 + 3*X + 4*X^2 + 2*X^3 + X^4 : Polynomial ℤ)^15 *
      (2 - X)^15).coeff 4 = 2467584000 := by
  ring_nf
  norm_num [coeff_X_pow, coeff_X, coeff_ofNat_succ, coeff_one]

theorem schubert_toy_linear :
    ((1 + X : Polynomial ℤ)^4 * (2 - X)).coeff 2 = 8 := by
  ring_nf
  norm_num [coeff_X_pow, coeff_X, coeff_ofNat_succ, coeff_one]

theorem schubert_toy_quadratic :
    ((1 + 2*X + 2*X^2 : Polynomial ℤ)^3).coeff 3 = 32 := by
  ring_nf
  norm_num [coeff_X_pow, coeff_X, coeff_ofNat_succ, coeff_one]

end Schubert

end W4_CoupledCluster.CCGlobalCIAndExcess
