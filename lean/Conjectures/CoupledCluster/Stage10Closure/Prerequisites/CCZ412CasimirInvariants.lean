import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412AGReduction
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Trace invariants of four-vectors in eight dimensions -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

open MvPolynomial Matrix
open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates
open W4_CoupledCluster.CCZ412CompleteIntersection W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412KrullTools W4_CoupledCluster.CCZ412AGReduction

namespace W4_CoupledCluster.CCZ412CasimirInvariants

noncomputable section

def dual4 {R : Type*} [CommRing R] (α : Fin 70 → R) : Fin 70 → R :=
  fun q => epsilon R q * α q.rev

def contractMatrix48 {R : Type*} [CommRing R] (α : Fin 70 → R) : Matrix (Fin 28) (Fin 28) R :=
  wedgeMatrix48 (dual4 α)

def z412CasimirDegrees : Fin 7 → ℕ := ![1, 3, 4, 5, 6, 7, 9]

def z412CasimirPoly (i : Fin 7) : Poly 70 :=
  Matrix.trace ((wedgeMatrix48 X * contractMatrix48 X) ^ z412CasimirDegrees i)

private theorem degrees_pos : ∀ i, 0 < z412CasimirDegrees i := by decide +kernel

theorem z412CasimirPoly_eval (α : Z412Alpha) (i : Fin 7) :
    aeval α (z412CasimirPoly i) =
      Matrix.trace ((wedgeMatrix48 α * contractMatrix48 α) ^ z412CasimirDegrees i) := by
  have hw (x : Fin 70 → Poly 70) :
      (wedgeMatrix48 x).map (eval α) = wedgeMatrix48 (eval α ∘ x) := by
    ext p q
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, coefficient]
    split_ifs <;> simp
  have hd : eval α ∘ dual4 (X : Fin 70 → Poly 70) = dual4 α := by
    funext q
    simp only [Function.comp_apply, dual4, map_mul, eval_X, epsilon]
    split <;> simp
  rw [aeval_eq_eval, z412CasimirPoly, AddMonoidHom.map_trace, Matrix.map_pow, Matrix.map_mul,
    contractMatrix48, hw, hw, hd, show eval α ∘ X = α from funext fun j => eval_X j]
  rfl

theorem z412CasimirPoly_homogeneous (t : ℂ) (α : Z412Alpha) (i : Fin 7) :
    aeval (t • α) (z412CasimirPoly i) =
      t ^ (2 * z412CasimirDegrees i) * aeval α (z412CasimirPoly i) := by
  have hd : dual4 (t • α) = t • dual4 α := by funext q; simp [dual4, mul_left_comm]
  have hw (x : Z412Alpha) : wedgeMatrix48 (t • x) = t • wedgeMatrix48 x :=
    wedgeLin.map_smul _ _
  rw [z412CasimirPoly_eval, z412CasimirPoly_eval, contractMatrix48, contractMatrix48,
    hd, hw, hw, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, Matrix.trace_smul,
    smul_eq_mul, pow_mul, sq]

theorem z412CasimirPoly_eval_zero (i : Fin 7) :
    aeval (0 : Z412Alpha) (z412CasimirPoly i) = 0 := by
  simpa only [zero_smul, zero_pow (Nat.mul_pos (by decide : 0 < 2) (degrees_pos i)).ne',
    zero_mul] using z412CasimirPoly_homogeneous 0 0 i

def z412CasimirSub (i : Fin 7) : {f : MvPolynomial (Fin 70) ℂ // aeval (0 : Z412Alpha) f = 0} :=
  ⟨z412CasimirPoly i, z412CasimirPoly_eval_zero i⟩

/-! ## Duality on diagonal matrices -/

private def first (p : Fin 28) := Fin.ofNat 8 (0xd6c91b6d2491249200000 >>> (3*p.val))
private def last (p : Fin 28) := Fin.ofNat 8 (0xff7d7eb3eb1fd635f58d1 >>> (3*p.val))

private theorem wedge2_entry (g : Mat8 ℂ) (p q : Fin 28) :
    wedge2 g p q = g (first p) (first q) * g (last p) (last q) -
      g (first p) (last q) * g (last p) (first q) := rfl

private theorem wedge2_transpose (g : Mat8 ℂ) : wedge2 gᵀ = (wedge2 g)ᵀ := by
  ext p q
  simp only [transpose_apply, wedge2_entry]
  ring

private theorem pull_entry (α : Z412Alpha) (q : Fin 70) :
    epsilon ℂ q.rev * wedgeMatrix48 α (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) = α q := by
  have h := congrFun (sl8Wedge4Action_one α) q
  simpa only [sl8Wedge4Action, det_one, one_smul, inv_one, pull4, wedge2_one,
    transpose_one, Matrix.one_mul, Matrix.mul_one] using h

private def quadProd (d : Fin 8 → ℂ) (q : Fin 70) : ℂ :=
  ∏ i, d (bridgeRowDigit q i)

private theorem pull_diagonal (d : Fin 8 → ℂ) (α : Z412Alpha) (q : Fin 70) :
    pull4 (diagonal d) α q = quadProd d q.rev * α q := by
  let D (p : Fin 28) := d (first p) * d (last p)
  have hw : wedge2 (diagonal d) = diagonal D := by
    have hd (a b : Fin 8) : diagonal d a b = (1 : Mat8 ℂ) a b * d b := by
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    ext p r
    calc
      _ = wedge2 (1 : Mat8 ℂ) p r * D r := by
        simp only [wedge2_entry, hd, D]
        ring
      _ = _ := by rw [wedge2_one]; by_cases h : p = r <;> simp [Matrix.one_apply, h]
  have hs : ∀ r, first (bridgeSlot r 0) = bridgeRowDigit r 0 ∧
      last (bridgeSlot r 0) = bridgeRowDigit r 1 ∧
      first (bridgeSlot r 5) = bridgeRowDigit r 2 ∧
      last (bridgeSlot r 5) = bridgeRowDigit r 3 := by decide +kernel
  have hp : D (bridgeSlot q.rev 0) * D (bridgeSlot q.rev 5) = quadProd d q.rev := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs q.rev
    simp only [D, h₁, h₂, h₃, h₄, quadProd, Fin.prod_univ_four, mul_assoc]
  rw [pull4, hw, diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, ← hp]
  conv_rhs => rhs; rw [← pull_entry α q]
  ring

private def pieces (q : Fin 70) : Fin 8 → Fin 8 :=
  Fin.append (bridgeRowDigit q) (bridgeRowDigit q.rev)

private theorem prod_complements (d : Fin 8 → ℂ) (q : Fin 70) :
    quadProd d q * quadProd d q.rev = (diagonal d).det := by
  have hinj : ∀ q, Function.Injective (pieces q) := by
    unfold Function.Injective
    decide +kernel
  let e := Equiv.ofBijective (pieces q) (Finite.injective_iff_bijective.mp (hinj q))
  rw [Matrix.det_diagonal, ← e.prod_comp d]
  change _ = ∏ i : Fin (4 + 4), d (pieces q i)
  simp only [Fin.prod_univ_add, pieces, Fin.append_left, Fin.append_right, quadProd]

private theorem action_diagonal (d : Fin 8 → ℂ) (hd : (diagonal d).det = 1) (α : Z412Alpha)
    (q : Fin 70) : sl8Wedge4Action (diagonal d) α q = quadProd d q * α q := by
  have h : pull4 (diagonal d) (sl8Wedge4Action (diagonal d) α) q = α q := by
    rw [pull4, wedge_action, hd, one_smul, pull_entry]
  rw [pull_diagonal] at h
  conv_rhs => rhs; rw [← h]
  rw [← mul_assoc, prod_complements, hd, one_mul]

private theorem dual_diagonal (d : Fin 8 → ℂ) (hd : (diagonal d).det = 1) (α : Z412Alpha) :
    dual4 (sl8Wedge4Action (diagonal d) α) = pull4 (diagonal d)ᵀ (dual4 α) := by
  funext q
  rw [diagonal_transpose, pull_diagonal, dual4, action_diagonal d hd]
  exact mul_left_comm _ _ _

/-! ## Duality on transvections

For a transvection adding column a to column b, at most one of the two
disjoint pairs in a four-tuple changes. Put that pair first. The other
column stays a basis vector, so there is no quadratic term. -/

private def containsIndex (p : Fin 28) (b : Fin 8) : Bool :=
  first p == b || last p == b

private def front (b : Fin 8) (q : Fin 70) :=
  if containsIndex (bridgeSlot q 5) b then bridgeSlot q 5 else bridgeSlot q 0

private def back (b : Fin 8) (q : Fin 70) :=
  if containsIndex (bridgeSlot q 5) b then bridgeSlot q 0 else bridgeSlot q 5

private theorem back_fixed : ∀ b q, containsIndex (back b q) b = false := by decide +kernel

private theorem front_back (M : Matrix (Fin 28) (Fin 28) ℂ) (h : Mᵀ = M)
    (b : Fin 8) (q : Fin 70) : M (front b q) (back b q) = M (bridgeSlot q 0) (bridgeSlot q 5) := by
  unfold front back
  split
  · exact Matrix.ext_iff.mpr h (bridgeSlot q 0) (bridgeSlot q 5)
  · rfl

private def shifted (a b : Fin 8) (p : Fin 28) : Fin 8 × Fin 8 :=
  if first p = b then (a, last p) else if last p = b then (first p, a) else (a, a)

private def pairIdx (v : Fin 8 × Fin 8) : Fin 28 :=
  let i := min v.1.val v.2.val
  let j := max v.1.val v.2.val
  Fin.ofNat 28 (i * (15-i) / 2 + (j-i-1))

private def pairSign (v : Fin 8 × Fin 8) : ℤ :=
  if v.1 = v.2 then 0 else if v.1 < v.2 then 1 else -1

private def minorColId (v : Fin 8 × Fin 8) (p : Fin 28) : ℂ :=
  let I : Mat8 ℂ := 1
  I (first p) v.1 * I (last p) v.2 - I (first p) v.2 * I (last p) v.1

private theorem minor_signed (v : Fin 8 × Fin 8) :
    minorColId v = Pi.single (pairIdx v) (pairSign v : ℂ) := by
  have hc : ∀ (v : Fin 8 × Fin 8) (p : Fin 28),
      let I : Mat8 ℤ := 1
      I (first p) v.1 * I (last p) v.2 - I (first p) v.2 * I (last p) v.1 =
        if p = pairIdx v then pairSign v else 0 := by decide +kernel
  funext p
  simpa only [minorColId, Matrix.one_apply, Pi.single_apply, Int.cast_sub, Int.cast_mul,
    apply_ite Int.cast, Int.cast_one, Int.cast_zero] using congrArg (Int.cast : ℤ → ℂ) (hc v p)

private theorem transvection_col (a b : Fin 8) (c : ℂ) (p : Fin 28) :
    (wedge2 (transvection a b c)).col p =
      Pi.single p 1 + c • minorColId (shifted a b p) := by
  have he (u v : Fin 8) : transvection a b c u v =
      (1 : Mat8 ℂ) u v + (if v = b then c else 0) * (1 : Mat8 ℂ) u a := by
    simp only [transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases h : v = b <;> by_cases k : u = a <;> simp [h,k,Ne.symm,eq_comm]
  have hlt : ∀ p, first p ≠ last p := by decide +kernel
  funext r
  have hI : (Pi.single p 1 : Fin 28 → ℂ) r = wedge2 (1 : Mat8 ℂ) r p := by
    rw [wedge2_one, Matrix.one_apply, Pi.single_apply]
  simp only [Matrix.col_apply, Pi.add_apply, hI, wedge2_entry, he, Pi.smul_apply, smul_eq_mul]
  by_cases h : first p = b
  · have k : last p ≠ b := by rw [← h]; exact (hlt p).symm
    rw [show shifted a b p = (a, last p) by rw [shifted, ite_eq_left h]]
    simp only [ite_eq_left h, ite_eq_right k, minorColId]
    ring
  · by_cases k : last p = b
    · rw [show shifted a b p = (first p, a) by rw [shifted, ite_eq_right h, ite_eq_left k]]
      simp only [ite_eq_right h, ite_eq_left k, minorColId]
      ring
    · rw [show shifted a b p = (a, a) by rw [shifted, ite_eq_right h, ite_eq_right k]]
      simp only [ite_eq_right h, ite_eq_right k, minorColId]
      ring

private theorem transvection_back (a b : Fin 8) (c : ℂ) (q : Fin 70) :
    (wedge2 (transvection a b c)).col (back b q) = Pi.single (back b q) 1 := by
  have h := back_fixed b q
  simp [containsIndex] at h
  rw [transvection_col, minor_signed]
  simp [shifted, h.1, h.2, pairSign]

private def moveCode (a b : Fin 8) (q : Fin 70) : ℕ :=
  wedgeCode (pairIdx (shifted a b (front b q.rev))) (back b q.rev)

private def moveIdx (a b : Fin 8) (q : Fin 70) : Fin 70 :=
  Fin.ofNat 70 (moveCode a b q % 128 - 1)

private def byteSign (w : ℕ) : ℤ := if w = 0 then 0 else if w < 128 then 1 else -1

private def moveSign (a b : Fin 8) (q : Fin 70) : ℤ :=
  epsilon ℤ q.rev * pairSign (shifted a b (front b q.rev)) * byteSign (moveCode a b q)

private theorem cast_epsilon (q : Fin 70) : (epsilon ℤ q : ℂ) = epsilon ℂ q := by
  unfold epsilon
  split <;> simp

private theorem pull_transvection (a b : Fin 8) (c : ℂ) (α : Z412Alpha) (q : Fin 70) :
    pull4 (transvection a b c) α q = α q + c * (moveSign a b q : ℂ) * α (moveIdx a b q) := by
  let B := wedge2 (transvection a b c)
  let W := wedgeMatrix48 α
  have hs : (Bᵀ * W * B)ᵀ = Bᵀ * W * B := by
    simp only [transpose_mul, transpose_transpose, W, wedge_symm, Matrix.mul_assoc]
  have he (p r : Fin 28) : (Bᵀ * W * B) p r = B.col p ⬝ᵥ (W *ᵥ B.col r) := by
    rw [Matrix.mul_assoc]
    rfl
  have hc (w : ℕ) : coefficient α w =
      (byteSign w : ℂ) * α (Fin.ofNat 70 (w % 128 - 1)) := by
    simp only [coefficient, byteSign]
    split_ifs <;> simp
  change epsilon ℂ q.rev * (Bᵀ * W * B) _ _ = _
  rw [← front_back _ hs b q.rev, he, transvection_back, transvection_col,
    minor_signed, mulVec_single_one, add_dotProduct, smul_dotProduct, single_dotProduct,
    single_dotProduct, Matrix.col_apply, Matrix.col_apply, front_back W (wedge_symm α),
    one_mul, mul_add, pull_entry]
  unfold W moveSign moveIdx moveCode
  rw [wedgeMatrix48_eq_bridgeWedge, bridgeWedge, of_apply, hc, Int.cast_mul, Int.cast_mul,
    cast_epsilon, smul_eq_mul]
  ring

/-- The two complementary replacements have opposite oriented coefficients.
When a coefficient is zero its coordinate is immaterial. -/
private theorem complementary_moves : ∀ a b : Fin 8, a ≠ b → ∀ q : Fin 70,
    epsilon ℤ q * moveSign a b q.rev = -(moveSign b a q * epsilon ℤ (moveIdx b a q)) ∧
      (moveSign b a q = 0 ∨ moveIdx a b q.rev = (moveIdx b a q).rev) := by
  decide +kernel

private theorem dual_transvection (a b : Fin 8) (hab : a ≠ b) (c : ℂ) (α : Z412Alpha) :
    dual4 (sl8Wedge4Action (transvection a b c) α) =
      pull4 (transvection a b c)ᵀ (dual4 α) := by
  have hi : (transvection a b c)⁻¹ = transvection a b (-c) :=
    Matrix.inv_eq_right_inv (by rw [transvection_mul_transvection_same _ _ hab, add_neg_cancel,
      transvection_zero])
  have ht : (transvection a b c)ᵀ = transvection b a c := by
    rw [transvection, transpose_add, transpose_one, transpose_single, transvection]
  funext q
  obtain ⟨hs,hidx⟩ := complementary_moves a b hab q
  have he := congrArg (Int.cast : ℤ → ℂ) hs
  simp only [Int.cast_neg, Int.cast_mul, cast_epsilon] at he
  rw [sl8Wedge4Action, det_transvection_of_ne _ _ hab, one_smul, hi, ht,
    pull_transvection, dual4, pull_transvection, dual4, dual4]
  calc
    _ = epsilon ℂ q * α q.rev -
          c * (epsilon ℂ q * (moveSign a b q.rev : ℂ)) * α (moveIdx a b q.rev) := by ring
    _ = _ := by
      rw [he]
      rcases hidx with hz | heq
      · simp [hz]
      · rw [heq]; ring

private theorem contract_of_dual (g : Mat8 ℂ) (α : Z412Alpha)
    (h : dual4 (sl8Wedge4Action g α) = pull4 gᵀ (dual4 α)) :
    contractMatrix48 (sl8Wedge4Action g α) =
      wedge2 g * contractMatrix48 α * (wedge2 g)ᵀ := by
  rw [contractMatrix48, h, wedge_pull4, wedge2_transpose, transpose_transpose]
  rfl

theorem contract_action (g : Mat8 ℂ) (hg : g.det = 1) (α : Z412Alpha) :
    contractMatrix48 (sl8Wedge4Action g α) =
      wedge2 g * contractMatrix48 α * (wedge2 g)ᵀ := by
  let P (A : SpecialLinearGroup (Fin 8) ℂ) := ∀ x : Z412Alpha,
    contractMatrix48 (sl8Wedge4Action A.val x) =
      wedge2 A.val * contractMatrix48 x * (wedge2 A.val)ᵀ
  have hmul (A B) (ha : P A) (hb : P B) : P (A * B) := by
    intro x
    change contractMatrix48 (sl8Wedge4Action (A.val * B.val) x) =
      wedge2 (A.val * B.val) * _ * (wedge2 (A.val * B.val))ᵀ
    rw [sl8Wedge4Action_mul, ha, hb, wedge2_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hlist (L : List (TransvectionStruct (Fin 8) ℂ)) :
      P (L.map TransvectionStruct.toSpecialLinearGroup).prod := by
    induction L with
    | nil =>
      intro x
      change contractMatrix48 (sl8Wedge4Action 1 x) = wedge2 1 * _ * (wedge2 1)ᵀ
      simp [sl8Wedge4Action_one, wedge2_one]
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons]
      exact hmul _ _ (fun x => contract_of_dual _ _ (dual_transvection t.i t.j t.hij t.c x)) ih
  suffices P ⟨g,hg⟩ from this α
  obtain ⟨L,L',d,hd,h⟩ := SpecialLinearGroup.exists_list_transvec_mul_diagonal_mul_list_transvec
    (⟨g,hg⟩ : SpecialLinearGroup (Fin 8) ℂ)
  rw [h]
  exact hmul _ _ (hmul _ _ (hlist L) (fun x => contract_of_dual _ _ (dual_diagonal d hd x)))
    (hlist L')

private theorem trace_powers {A B U : Matrix (Fin 28) (Fin 28) ℂ}
    (hu : IsUnit U.det) (h : U * A = B * U) (n : ℕ) :
    Matrix.trace (A ^ n) = Matrix.trace (B ^ n) := by
  have hp : U * A ^ n = B ^ n * U := SemiconjBy.pow_right h n
  calc
    _ = Matrix.trace (U⁻¹ * (U * A ^ n)) := by rw [Matrix.nonsing_inv_mul_cancel_left U _ hu]
    _ = _ := by rw [hp, Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_right U _ hu]

theorem z412CasimirPoly_sl8_invariant (g : Mat8 ℂ) (hg : g.det = 1) (α : Z412Alpha) (i : Fin 7) :
    aeval (sl8Wedge4Action g α) (z412CasimirPoly i) = aeval α (z412CasimirPoly i) := by
  have hinv : wedge2 g⁻¹ * wedge2 g = 1 := by
    rw [← wedge2_mul, Matrix.nonsing_inv_mul g (by rw [hg]; exact isUnit_one), wedge2_one]
  rw [z412CasimirPoly_eval, z412CasimirPoly_eval, contract_action g hg]
  apply trace_powers (Matrix.isUnit_det_transpose _ (Matrix.isUnit_det_of_left_inverse hinv))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wedge_action, hg, one_smul]

/-! ## Cartan restriction -/

theorem dual4_cartanEmbed {K : Type*} [CommRing K] (c : Fin 7 → K) :
    dual4 (cartanEmbed c) = cartanEmbed c := by
  have h : ∀ j q, cartanBasis j q.rev = cartanBasis j q ∧
      (complementNegative q = false ∨ cartanBasis j q = 0) := by decide +kernel
  funext q
  simp only [dual4, cartanEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨he,hq⟩ := h j q
  rw [he]
  rcases hq with hq | hq <;> simp [epsilon, hq]

theorem z412CasimirPoly_cartan (c : Fin 7 → ℂ) (i : Fin 7) :
    aeval (cartanEmbed c) (z412CasimirPoly i) =
      ∑ j : Fin 28, (cartanForms c j) ^ (2 * z412CasimirDegrees i) := by
  rw [z412CasimirPoly_eval, contractMatrix48, dual4_cartanEmbed, ← sq, ← pow_mul]
  have he := trace_powers (isUnit_iff_ne_zero.mpr (cartanChange_det_ne_zero ℂ))
    (cartan_wedge_diagonalization c).symm (2 * z412CasimirDegrees i)
  rw [← he, diagonal_pow]
  simp [Matrix.trace]

/-! ## The Jacobian of the restricted polynomials -/

def cartanWitness : Fin 7 → ℂ := ![1, 3, 10, 31, 107, 353, 1181]

def z412CasimirCartanJacobian (c : Fin 7 → ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  .of fun i j => aeval c (pderiv j (aeval (cartanEmbed (X : Fin 7 → Poly 7)) (z412CasimirPoly i)))

private def formPoly (r : Fin 28) : Poly 7 :=
  ∑ j, C (cartanCoefficients r j : ℂ) * X j

private theorem eval_form (c : Fin 7 → ℂ) (r : Fin 28) :
    aeval c (formPoly r) = cartanForms c r := by
  simp [formPoly, cartanForms, Matrix.mulVec, dotProduct, aeval_eq_eval]

private theorem restricted_poly (i : Fin 7) :
    aeval (cartanEmbed (X : Fin 7 → Poly 7)) (z412CasimirPoly i) =
      ∑ r, (formPoly r) ^ (2 * z412CasimirDegrees i) := by
  apply MvPolynomial.funext
  intro c
  have hc : polyMap (cartanEmbed (X : Fin 7 → Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  rw [← aeval_eq_eval, eval_comp, hc, z412CasimirPoly_cartan]
  simp only [map_sum, map_pow, eval_form]

private theorem jacobian_entry (c : Fin 7 → ℂ) (i j : Fin 7) :
    z412CasimirCartanJacobian c i j = ∑ r : Fin 28,
      ((2 * z412CasimirDegrees i : ℕ) : ℂ) * cartanForms c r ^ (2 * z412CasimirDegrees i - 1) *
        (cartanCoefficients r j : ℂ) := by
  have hd (r : Fin 28) : pderiv j (formPoly r) = C (cartanCoefficients r j : ℂ) := by
    simp [formPoly, map_sum, pderiv_X, Pi.single_apply]
  simp only [z412CasimirCartanJacobian, of_apply, restricted_poly, map_sum, pderiv_pow, hd,
    map_mul, map_pow, map_natCast, eval_form, aeval_C, Algebra.algebraMap_self_apply]

private def witnessZ : Fin 7 → ℤ := ![1, 3, 10, 31, 107, 353, 1181]

private def formZ (r : Fin 28) : ℤ :=
  (List.ofFn fun j => cartanCoefficients r j * witnessZ j).sum

private def jacobianZ : Matrix (Fin 7) (Fin 7) ℤ :=
  .of fun i j => (List.ofFn fun r =>
    ((2 * z412CasimirDegrees i : ℕ) : ℤ) * formZ r ^ (2 * z412CasimirDegrees i - 1) *
      cartanCoefficients r j).sum

private theorem jacobian_cast :
    jacobianZ.map (Int.castRingHom ℂ) = z412CasimirCartanJacobian cartanWitness := by
  have hw (j : Fin 7) : (witnessZ j : ℂ) = cartanWitness j := by
    fin_cases j <;> norm_num [witnessZ, cartanWitness, Matrix.cons_val]
  have he (r : Fin 28) : (formZ r : ℂ) = cartanForms cartanWitness r := by
    simp only [formZ, List.sum_ofFn, Int.cast_sum, Int.cast_mul, hw, cartanForms,
      Matrix.mulVec, dotProduct, Matrix.map_apply]
  ext i j
  simp only [Matrix.map_apply, Int.coe_castRingHom, jacobianZ, of_apply, List.sum_ofFn,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, he, jacobian_entry]

/- Rows of the inverse modulo 10007 and the corresponding unreduced products,
with one forty-bit field for each column. -/
private def jacobianInverse : ℕ → ℕ :=
  lookupTable%[0xf7d000000180400000011cb000000073a0000000f0400000020ab00000024ce,
    0x1c690000001e1a0000000dfa0000000f940000000a73000000021c0000000a9a,
    0xee400000018ee0000001d2b00000019490000000cf000000019c00000000f24,
    0xb36000000110f000000168b00000007d70000001cc100000007cc00000011f2,
    0x245b00000004f700000022030000000a2100000019110000000bcd000000230c,
    0xd3f00000021e9000000215300000023030000001dc1000000012f00000012a1,
    0x95200000018d60000000eb3000000037a0000000cdb00000017a4000000066c]

private def jacobianProducts : ℕ → ℕ :=
  lookupTable%[0x48a4fe400080fd2540007e4c2fe000590f26c0006da764e0003d13f000004e1ce60,
    0x70250c1000b78c6f7000a3b2c170005c998c10009d3cc440006f8b21900082a63f6,
    0xde7021400120780b50014a2c753000cc50a7700106ce81f000ddc2ab3001163a94e,
    0x577c099000639acb3000710ab330002b6e9e200063abe540005dd2441000653c910,
    0x6bc136d000a44557b000a7bc3190005a1702000096825ed00074b269c000794bfea,
    0xa0b12ca000e732e8f000eac4a28000a4d099a000be977450008305877000a91c008,
    0x42c8ebb0008143fef0007647f860005ad320b00061ef3fa00040502750004983511]

private def jacobianIntEntry (i j : ℕ) : ℤ := jacobianZ (Fin.ofNat 7 i) (Fin.ofNat 7 j)

private theorem jacobian_inverse_check :
    packedOK 7 jacobianIntEntry jacobianInverse jacobianProducts = true := by decide +kernel

theorem z412CasimirPoly_cartan_jacobian_rank :
    (z412CasimirCartanJacobian cartanWitness).rank = 7 := by
  rw [← jacobian_cast]
  exact le_antisymm (by simpa only [Fintype.card_fin] using
    (jacobianZ.map (Int.castRingHom ℂ)).rank_le_card_width)
    (rank_lower_of_packed jacobianZ id id jacobianIntEntry
      (by intro i j; simp [jacobianIntEntry]) (by decide) _ _ jacobian_inverse_check)

/-! ## Positive diagonal gradings of the 94 representatives -/

/-- Each row lists eight weights and the common degree of the nonzero
coordinates. Rows are in the same order as the integer representatives. -/
private def grading : ℕ → (Fin 8 → ℤ) × ℕ :=
  lookupTable%[(![1, 0, 0, 0, -1, 0, 0, 0], 1),
    (![2, 0, -1, 0, -1, 0, 0, 0], 1),
    (![3, 0, -1, 0, -1, 0, -1, 0], 2),
    (![1, 0, 1, 0, 1, 0, -3, 0], 2),
    (![3, -1, -1, -1, 0, 0, 0, 0], 1),
    (![1, 1, 1, -1, -2, 0, 0, 0], 1),
    (![5, -2, -1, -1, -1, 0, 0, 0], 2),
    (![3, 1, 1, -2, 0, 0, -3, 0], 2),
    (![2, -1, 0, 0, -1, 0, 0, 0], 1),
    (![2, 0, -1, -1, 0, 0, 0, 0], 1),
    (![2, 2, 0, -1, 0, -3, 0, 0], 1),
    (![2, 1, 2, -1, -1, 0, -3, 0], 2),
    (![2, 0, -1, -1, 0, 0, 0, 0], 1),
    (![5, 2, -1, -3, -3, 0, 0, 0], 1),
    (![2, 0, -1, 2, 0, -3, 0, 0], 1),
    (![7, 1, -3, -2, 0, -2, 0, -1], 4),
    (![-1, 2, 2, 1, 3, 0, 0, -7], 4),
    (![5, 3, -1, 2, 0, -6, 0, -3], 4),
    (![5, 3, 1, -2, -2, 0, 0, -5], 4),
    (![2, 2, -1, 0, -3, 0, 0, 0], 1),
    (![4, 2, -3, 0, 2, -5, 0, 0], 1),
    (![4, 4, -5, 2, 2, -7, 0, 0], 1),
    (![8, -1, 3, 0, 4, -5, -9, 0], 2),
    (![8, 1, -3, 4, -3, 0, -7, 0], 2),
    (![6, -7, 4, 15, -9, 2, -11, 0], 1),
    (![7, 5, 3, 1, -1, -3, -5, -7], 2),
    (![2, 2, 2, 0, -3, -3, 0, 0], 1),
    (![1, 4, 4, -3, -3, -3, 0, 0], 2),
    (![-3, 2, 7, -3, 2, -5, 0, 0], 1),
    (![7, 7, 7, -1, -1, -1, -9, -9], 4),
    (![9, 9, 1, 1, 1, -7, -7, -7], 4),
    (![4, 11, -5, -14, 2, -7, 9, 0], 1),
    (![3, 0, -1, 2, 1, -2, -3, 0], 1),
    (![4, -1, 3, 0, -1, 0, -5, 0], 2),
    (![4, 1, 1, 0, -3, 0, -3, 0], 2),
    (![2, 2, 2, -3, -3, 0, 0, 0], 1),
    (![4, 2, -5, 2, 2, -5, 0, 0], 1),
    (![4, 2, 4, -5, -7, 2, 0, 0], 1),
    (![5, 4, -7, 3, 2, -8, 1, 0], 1),
    (![1, 8, -3, 4, 11, -14, -7, 0], 2),
    (![-1, 8, 17, -14, -5, 4, -9, 0], 2),
    (![4, 4, -5, 2, 2, -7, 0, 0], 1),
    (![2, 2, 2, -3, 0, -3, 0, 0], 1),
    (![2, 2, 2, -3, -3, 0, 0, 0], 1),
    (![7, 8, -2, 9, -11, -1, -10, 0], 4),
    (![2, 8, 7, -5, 1, -6, 0, -7], 4),
    (![5, 8, 2, 3, -9, -3, -6, 0], 4),
    (![3, 8, -2, 13, -7, -5, -10, 0], 4),
    (![7, 5, 3, 1, -1, -3, -5, -7], 4),
    (![4, 2, 2, -3, -5, 0, 0, 0], 1),
    (![6, 4, -7, 4, 2, -9, 0, 0], 1),
    (![16, -3, 12, -7, 8, -11, -15, 0], 2),
    (![16, -1, -5, 8, -9, 4, -13, 0], 2),
    (![7, 7, 8, -2, -1, -10, 0, -9], 4),
    (![9, 8, 2, 1, -6, 0, -7, -7], 4),
    (![5, 5, 8, 2, -3, -6, 0, -11], 4),
    (![11, 8, 3, -2, -10, -5, -5, 0], 4),
    (![8, 4, 1, -3, -3, 0, -7, 0], 2),
    (![8, -1, 4, -1, -5, -5, 0, 0], 2),
    (![8, -1, 6, -3, -5, 2, -7, 0], 2),
    (![4, 4, 2, -5, 2, -7, 0, 0], 1),
    (![4, 2, -3, 2, -5, 0, 0, 0], 1),
    (![13, 16, 5, -6, -3, -14, 0, -11], 4),
    (![11, 16, -2, 3, -10, -5, 0, -13], 4),
    (![13, 13, 5, 5, -3, -3, -11, -19], 4),
    (![19, 11, 3, 3, -5, -5, -13, -13], 4),
    (![17, 13, 5, 1, -3, -7, -11, -15], 4),
    (![15, 11, 7, 3, -1, -5, -13, -17], 4),
    (![10, 8, -13, 6, 4, -17, 2, 0], 1),
    (![12, -3, -3, 8, -7, 4, -11, 0], 2),
    (![12, -1, 8, -5, 4, -9, -9, 0], 2),
    (![6, -1, 4, -3, -3, 2, -5, 0], 2),
    (![4, 4, -1, -1, -1, 0, -5, 0], 2),
    (![4, 1, 4, -3, -3, -3, 0, 0], 2),
    (![11, 7, 7, 3, -1, -5, -9, -13], 4),
    (![13, 9, 5, 1, -3, -7, -7, -11], 4),
    (![13, 5, 5, 5, -3, -3, -11, -11], 4),
    (![11, 11, 3, 3, -5, -5, -5, -13], 4),
    (![8, 6, -11, 4, 4, -13, 2, 0], 1),
    (![-1, 8, 8, -5, -5, 4, -9, 0], 2),
    (![1, 8, -3, 4, 4, -7, -7, 0], 2),
    (![9, 5, 5, 1, 1, -3, -7, -11], 4),
    (![25, 17, 9, 1, -7, -7, -15, -23], 4),
    (![23, 15, 7, 7, -1, -9, -17, -25], 4),
    (![11, 7, 3, -1, -1, -5, -5, -9], 4),
    (![21, 13, 5, 5, -3, -11, -11, -19], 4),
    (![19, 11, 11, 3, -5, -5, -13, -21], 4),
    (![29, 21, 13, 5, -3, -11, -19, -35], 4),
    (![35, 19, 11, 3, -5, -13, -21, -29], 4),
    (![-1, 9, 4, -6, -1, 0, -5, 0], 2),
    (![1, 4, 7, -6, -3, -3, 0, 0], 2),
    (![3, 2, 1, -3, -4, 0, 1, 0], 1),
    (![7, 3, 4, -2, -1, -6, 0, -5], 4),
    (![5, 4, 2, 1, -2, 0, -3, -7], 4)]

private def weight (i : Fin 94) : Fin 8 → ℤ := (grading i.val).1
private def degree (i : Fin 94) : ℕ := (grading i.val).2

private theorem grading_check : ∀ i : Fin 94,
    (List.ofFn (weight i)).sum = 0 ∧ 0 < degree i ∧
      ∀ q : Fin 70, z412NilpotentRep i q ≠ 0 →
        (List.ofFn fun k => weight i (bridgeRowDigit q k)).sum = (degree i : ℤ) := by
  decide +kernel

private theorem prod_two {n : ℕ} (w : Fin n → ℤ) :
    (∏ k, (2 : ℂ) ^ w k) = (2 : ℂ) ^ (List.ofFn w).sum := by
  rw [List.sum_ofFn]
  suffices ∀ s : Finset (Fin n), (∏ k ∈ s, (2 : ℂ) ^ w k) = (2 : ℂ) ^ (∑ k ∈ s, w k)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]

private def scale (i : Fin 94) (a : Fin 8) : ℂ := 2 ^ weight i a

private theorem scale_det (i : Fin 94) : (diagonal (scale i)).det = 1 := by
  rw [Matrix.det_diagonal]
  unfold scale
  rw [prod_two, (grading_check i).1, zpow_zero]

private theorem scale_rep (i : Fin 94) :
    sl8Wedge4Action (diagonal (scale i)) (z412Rep i) = (2 : ℂ) ^ degree i • z412Rep i := by
  funext q
  rw [action_diagonal _ (scale_det i), Pi.smul_apply, smul_eq_mul]
  by_cases h : z412NilpotentRep i q = 0
  · simp [z412Rep, h]
  have he : quadProd (scale i) q = (2 : ℂ) ^ degree i := by
    unfold quadProd scale
    rw [prod_two (fun k => weight i (bridgeRowDigit q k)), (grading_check i).2.2 q h,
      zpow_natCast]
  rw [he]

private theorem vanish_rep (i : Fin 94) (j : Fin 7) :
    aeval (z412Rep i) (z412CasimirPoly j) = 0 := by
  have h := z412CasimirPoly_sl8_invariant _ (scale_det i) (z412Rep i) j
  rw [scale_rep, z412CasimirPoly_homogeneous, ← pow_mul] at h
  have hn : 0 < degree i * (2 * z412CasimirDegrees j) :=
    Nat.mul_pos (grading_check i).2.1 (Nat.mul_pos (by decide) (degrees_pos j))
  have hne : (2 : ℂ) ^ (degree i * (2 * z412CasimirDegrees j)) ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne').ne'
  exact (mul_eq_zero.mp (show ((2 : ℂ) ^ (degree i * (2 * z412CasimirDegrees j)) - 1) *
    aeval (z412Rep i) (z412CasimirPoly j) = 0 by rw [sub_mul, h, one_mul, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)

theorem z412CasimirPoly_vanish_nilpotent (i : Fin 94) (x : Z412Alpha) (hx : x ∈ sl8Orbit i)
    (j : Fin 7) : aeval x (z412CasimirPoly j) = 0 := by
  obtain ⟨g,hg,rfl⟩ := hx
  rw [z412CasimirPoly_sl8_invariant g hg, vanish_rep]

theorem chevalley_image_superset (k : Fin 29) :
    polyMap z412CasimirPoly '' z412CartanSlice k ⊆ polyMap z412CasimirPoly '' z412RankLocus ℂ k := by
  apply Set.image_mono
  rintro _ ⟨c,hc,rfl⟩
  exact hc

end

end W4_CoupledCluster.CCZ412CasimirInvariants
