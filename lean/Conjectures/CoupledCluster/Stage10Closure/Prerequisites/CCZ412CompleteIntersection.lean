import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412NilpotentOrbits

/-! # The rank strata for Z(4,12)

The Cartan and tangent computations are over the integers and extend to every
field of characteristic zero. The geometric dimension arguments are conditional
on the component, quotient, tangent, and incidence statements specified below.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open scoped BigOperators Matrix
open Matrix W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates

namespace W4_CoupledCluster.CCZ412CompleteIntersection

/-- The equality case of the dual-cokernel estimate. The two projections
have fibers of dimensions c−1 and F+c on the corank-c stratum. -/
theorem dual_cokernel_ci_margin_le {B F I₁ c dim : ℕ} (hB : I₁ + 1 ≤ B)
    (hc : 1 ≤ c) (hd : dim + (c - 1) ≤ I₁) : dim + (F + c) ≤ B + F := by
  omega

private def wedgeLinear (K : Type*) [CommRing K] :
    (Fin 70 → K) →ₗ[K] Matrix (Fin 28) (Fin 28) K where
  toFun := wedgeMatrix48
  map_add' x y := by
    ext i j
    simp only [wedgeMatrix48, of_apply, coefficient, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' a x := by
    ext i j
    simp only [wedgeMatrix48, of_apply, coefficient, Pi.smul_apply, RingHom.id_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

private theorem wedge_cast (K : Type*) [CommRing K] (x : Fin 70 → ℤ) :
    (wedgeMatrix48 x).map (Int.castRingHom K) = wedgeMatrix48 (fun q => (x q : K)) := by
  ext i j
  simp only [wedgeMatrix48, of_apply, coefficient, Matrix.map_apply, Int.coe_castRingHom]
  split_ifs <;> simp

private def sparseSum (v : SignedColumn 28) (f : Fin 28 → ℤ) :=
  (v.pos.map f).sum - (v.neg.map f).sum

private theorem sparseSum_eq (v : SignedColumn 28) (f : Fin 28 → ℤ) :
    ∑ i, f i * columnEntry v i = sparseSum v f := by
  have h (xs : List (Fin 28)) :
      ∑ i, f i * Certificates.multiplicity i xs = (xs.map f).sum := by
    induction xs with
    | nil => simp [Certificates.multiplicity]
    | cons x xs ih =>
      simp only [Certificates.multiplicity, List.map_cons, List.sum_cons] at ih ⊢
      simp_rw [mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, ih]
      simp
  simp only [columnEntry, mul_sub, Finset.sum_sub_distrib, h, sparseSum]

/- The first terms are 1234, 1256, 1278, 1357, 1368, 1458, 1467.
Complementation reverses the lexicographic order of the 70 four-subsets. -/
private def firstQuad : Fin 7 → Fin 70 :=
  ![0, 9, 14, 20, 23, 27, 28]

private def eigenColumn : ℕ → SignedColumn 28 :=
  lookupTable%[⟨[0,13,22,27],[]⟩,
    ⟨[0,13],[22,27]⟩,
    ⟨[0,22],[13,27]⟩,
    ⟨[0,27],[13,22]⟩,
    ⟨[1,8,23,26],[]⟩,
    ⟨[1,8],[23,26]⟩,
    ⟨[1,23],[8,26]⟩,
    ⟨[1,26],[8,23]⟩,
    ⟨[2,7,24,25],[]⟩,
    ⟨[2,7],[24,25]⟩,
    ⟨[2,24],[7,25]⟩,
    ⟨[2,25],[7,24]⟩,
    ⟨[3,10,16,21],[]⟩,
    ⟨[3,10],[16,21]⟩,
    ⟨[3,16],[10,21]⟩,
    ⟨[3,21],[10,16]⟩,
    ⟨[4,9,17,20],[]⟩,
    ⟨[4,9],[17,20]⟩,
    ⟨[4,17],[9,20]⟩,
    ⟨[4,20],[9,17]⟩,
    ⟨[5,12,14,19],[]⟩,
    ⟨[5,12],[14,19]⟩,
    ⟨[5,14],[12,19]⟩,
    ⟨[5,19],[12,14]⟩,
    ⟨[6,11,15,18],[]⟩,
    ⟨[6,11],[15,18]⟩,
    ⟨[6,15],[11,18]⟩,
    ⟨[6,18],[11,15]⟩]

def cartanCoefficients : Matrix (Fin 28) (Fin 7) ℤ :=
  !![1, 1, 1, 0, 0, 0, 0;
    1, -1, -1, 0, 0, 0, 0;
    -1, 1, -1, 0, 0, 0, 0;
    -1, -1, 1, 0, 0, 0, 0;
    -1, 0, 0, 1, 1, 0, 0;
    -1, 0, 0, -1, -1, 0, 0;
    1, 0, 0, 1, -1, 0, 0;
    1, 0, 0, -1, 1, 0, 0;
    1, 0, 0, 0, 0, 1, 1;
    1, 0, 0, 0, 0, -1, -1;
    -1, 0, 0, 0, 0, 1, -1;
    -1, 0, 0, 0, 0, -1, 1;
    0, -1, 0, -1, 0, -1, 0;
    0, -1, 0, 1, 0, 1, 0;
    0, 1, 0, -1, 0, 1, 0;
    0, 1, 0, 1, 0, -1, 0;
    0, 1, 0, 0, -1, 0, -1;
    0, 1, 0, 0, 1, 0, 1;
    0, -1, 0, 0, -1, 0, 1;
    0, -1, 0, 0, 1, 0, -1;
    0, 0, -1, 1, 0, 0, 1;
    0, 0, -1, -1, 0, 0, -1;
    0, 0, 1, 1, 0, 0, -1;
    0, 0, 1, -1, 0, 0, 1;
    0, 0, 1, 0, 1, 1, 0;
    0, 0, 1, 0, -1, -1, 0;
    0, 0, -1, 0, 1, -1, 0;
    0, 0, -1, 0, -1, 1, 0]

def cartanBasis (j : Fin 7) (q : Fin 70) : ℤ :=
  if q = firstQuad j ∨ q.val + (firstQuad j).val = 69 then 1 else 0

def cartanEmbed {K : Type*} [CommRing K] (c : Fin 7 → K) : Fin 70 → K :=
  ∑ j, c j • (fun q => (cartanBasis j q : K))

def cartanLinear (K : Type*) [CommRing K] : (Fin 7 → K) →ₗ[K] (Fin 70 → K) where
  toFun := cartanEmbed
  map_add' x y := by simp [cartanEmbed, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [cartanEmbed, Finset.smul_sum, smul_smul]

private theorem cartanEmbed_firstQuad {K : Type*} [CommRing K] (c : Fin 7 → K) (j : Fin 7) :
    cartanEmbed c (firstQuad j) = c j := by
  have h : ∀ i j, cartanBasis i (firstQuad j) = if i = j then 1 else 0 := by decide +kernel
  simp [cartanEmbed, Finset.sum_apply, h]

theorem cartan_finrank (K : Type*) [Field K] :
    Module.finrank K (LinearMap.range (cartanLinear K)) = 7 := by
  have h : Function.Injective (cartanLinear K) := by
    intro x y he
    change cartanEmbed x = cartanEmbed y at he
    funext j
    rw [← cartanEmbed_firstQuad x j, he, cartanEmbed_firstQuad]
  rw [LinearMap.finrank_range_of_inj h, Module.finrank_pi, Fintype.card_fin]

def cartanChange : Matrix (Fin 28) (Fin 28) ℤ :=
  .of fun i j => columnEntry (eigenColumn j.val) i

private theorem orthogonal_check : ∀ i j : Fin 28,
    sparseSum (eigenColumn j.val) (fun k => cartanChange k i) = if i = j then 4 else 0 := by
  decide +kernel

private theorem eigen_check : ∀ (b : Fin 7) (i j : Fin 28),
    sparseSum (eigenColumn j.val) (fun k => wedgeMatrix48 (cartanBasis b) i k) =
      cartanChange i j * cartanCoefficients j b := by
  decide +kernel

private theorem gram_check : ∀ i j : Fin 28,
    let a := cartanCoefficients i
    let b := cartanCoefficients j
    let g := a 0 * b 0 + (a 1 * b 1 + (a 2 * b 2 + (a 3 * b 3 +
      (a 4 * b 4 + (a 5 * b 5 + a 6 * b 6)))))
    (i = j → g = 3) ∧ g * g = 1 + (if i = j then 8 else 0) := by
  decide +kernel

private theorem eigen_integer (b : Fin 7) :
    wedgeMatrix48 (cartanBasis b) * cartanChange =
      cartanChange * diagonal (fun i => cartanCoefficients i b) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  exact (sparseSum_eq (eigenColumn j.val) (fun k => wedgeMatrix48 (cartanBasis b) i k)).trans
    (eigen_check b i j)

theorem cartanChange_orthogonal :
    cartanChangeᵀ * cartanChange = diagonal (fun _ => (4 : ℤ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  exact (sparseSum_eq (eigenColumn j.val) (fun k => cartanChange k i)).trans
    (orthogonal_check i j)

theorem cartanChange_det_ne_zero (K : Type*) [Field K] [CharZero K] :
    (cartanChange.map (Int.cast : ℤ → K)).det ≠ 0 := by
  have h := congrArg Matrix.det cartanChange_orthogonal
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
  have hn : cartanChange.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ => (by decide : (4 : ℤ) ≠ 0)) h.symm
  rw [← Int.cast_det]
  exact_mod_cast hn

def cartanForms {K : Type*} [CommRing K] (c : Fin 7 → K) : Fin 28 → K :=
  (cartanCoefficients.map (Int.cast : ℤ → K)) *ᵥ c

/-- Simultaneous diagonalization by the same seven four-by-four Hadamard blocks. -/
theorem cartan_wedge_diagonalization {K : Type*} [CommRing K] (c : Fin 7 → K) :
    wedgeMatrix48 (cartanEmbed c) * cartanChange.map (Int.cast : ℤ → K) =
      cartanChange.map (Int.cast : ℤ → K) * diagonal (cartanForms c) := by
  let U := cartanChange.map (Int.castRingHom K)
  have he (b : Fin 7) :
      wedgeLinear K (fun q => (cartanBasis b q : K)) * U =
        U * diagonal (fun i => (cartanCoefficients i b : K)) := by
    have h := congrArg (fun A => Matrix.map A (Int.castRingHom K)) (eigen_integer b)
    simp only [Matrix.map_mul, Matrix.diagonal_map (map_zero _), wedge_cast] at h
    exact h
  change wedgeLinear K (cartanEmbed c) * U = U * _
  rw [cartanEmbed, map_sum, Matrix.sum_mul]
  ext i j
  simp only [map_smul, Matrix.smul_mul, he, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, smul_eq_mul, cartanForms, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem cartan_wedge_rank {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (c : Fin 7 → K) :
    (wedgeMatrix48 (cartanEmbed c)).rank = Fintype.card {i // cartanForms c i ≠ 0} := by
  have hd := cartanChange_det_ne_zero K
  rw [← Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hd, cartan_wedge_diagonalization,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hd, Matrix.rank_diagonal]

/-! ## Dimension estimates for all flats

For m vanishing forms the Gram matrix G has trace 3m and trace(G²) = m(m+8).
Cauchy–Schwarz on the nonzero eigenvalues gives 9m ≤ rank(G)(m+8).
The Gram matrix has integral entries, so we can compare ranks via ℚ. -/

open Matrix.TransvectionStruct in
private theorem rational_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [Field K] [CharZero K] (A : Matrix ι ι ℚ) :
    (A.map (Rat.castHom K)).rank = A.rank := by
  classical
  obtain ⟨L, R, d, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hd (l : List (TransvectionStruct ι ℚ)) :
      ((l.map toMatrix).prod.map (Rat.castHom K)).det ≠ 0 := by
    change ((l.map toMatrix).prod.map (Rat.cast : ℚ → K)).det ≠ 0
    rw [← Rat.cast_det, det_toMatrix_prod, Rat.cast_one]
    exact one_ne_zero
  have hu (l : List (TransvectionStruct ι ℚ)) : (l.map toMatrix).prod.det ≠ 0 :=
    (det_toMatrix_prod l).trans_ne one_ne_zero
  rw [h, Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (hd R),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (hd L),
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (hu R),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (hu L),
    Matrix.diagonal_map (map_zero _), Matrix.rank_diagonal, Matrix.rank_diagonal]
  simp [Fintype.card_subtype]

private theorem integer_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [Field K] [CharZero K] (G : Matrix ι ι ℤ) :
    (G.map (Int.castRingHom K)).rank = (G.map (Int.castRingHom ℚ)).rank := by
  have e : (G.map (Int.castRingHom ℚ)).map (Rat.castHom K) = G.map (Int.castRingHom K) := by
    ext i j
    simp
  rw [← e, rational_rank]

open Unitary in
private theorem trace_rank_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (h : G.IsHermitian) :
    G.trace ^ 2 ≤ (G.rank : ℝ) * (G * G).trace := by
  classical
  have hsq : (G * G).trace = ∑ i, (h.eigenvalues i)^2 := by
    conv_lhs =>
      rw [h.spectral_theorem, ← map_mul, conjStarAlgAut_apply, trace_mul_cycle,
        coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_mul_diagonal, trace_diagonal]
    simp [sq, RCLike.ofReal_real_eq_id]
  rw [hsq, h.trace_eq_sum_eigenvalues, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    RCLike.ofReal_real_eq_id]
  have hs := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ.filter (fun i => h.eigenvalues i ≠ 0)) (f := h.eigenvalues)
  rw [Finset.sum_filter_of_ne (by simp), Finset.sum_filter_of_ne (by simp)] at hs
  exact hs

private theorem gram_entries (i j : Fin 28) :
    let G := cartanCoefficients * cartanCoefficientsᵀ
    (i = j → G i j = 3) ∧ G i j * G i j = 1 + (if i = j then 8 else 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  exact gram_check i j

private def flatRows (S : Finset (Fin 28)) : Matrix S (Fin 7) ℤ :=
  cartanCoefficients.submatrix Subtype.val id

private theorem gram_estimate (S : Finset (Fin 28)) :
    9 * S.card ≤ ((flatRows S * (flatRows S)ᵀ).map (Int.castRingHom ℝ)).rank *
      (S.card + 8) := by
  let A := flatRows S
  let G := (A * Aᵀ).map (Int.castRingHom ℝ)
  have hs : Gᵀ = G := by
    rw [show G = (A * Aᵀ).map (Int.castRingHom ℝ) from rfl, ← Matrix.transpose_map,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hh : G.IsHermitian := by
    change Gᴴ = G
    simpa using hs
  have hd (i : S) : G i i = 3 := by
    change ((↑((cartanCoefficients * cartanCoefficientsᵀ) i.val i.val) : ℝ)) = 3
    rw [(gram_entries i.val i.val).1 rfl]
    norm_num
  have he (i j : S) : G i j * G j i = 1 + (if i = j then 8 else 0) := by
    rw [show G j i = G i j from congrArg (fun M => M i j) hs]
    change (↑((cartanCoefficients * cartanCoefficientsᵀ) i.val j.val) : ℝ) * _ = _
    change _ * (↑((cartanCoefficients * cartanCoefficientsᵀ) i.val j.val) : ℝ) = _
    rw [← Int.cast_mul, (gram_entries i.val j.val).2]
    simp
  have ht : G.trace = (S.card : ℝ) * 3 := by simp [Matrix.trace, hd]
  have ht₂ : (G * G).trace = (S.card : ℝ) * ((S.card : ℝ) + 8) := by
    simp [Matrix.trace, Matrix.mul_apply, he, Finset.sum_add_distrib, mul_add]
  have h := trace_rank_bound hh
  rw [ht, ht₂] at h
  change 9 * S.card ≤ G.rank * (S.card + 8)
  by_cases hz : S.card = 0
  · simp [hz]
  have hp : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h' : 9 * (S.card : ℝ) ≤ (G.rank : ℝ) * (S.card + (8 : ℝ)) := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  exact_mod_cast h'

def cartanDimBound (k : ℕ) : ℕ :=
  if k ≤ 11 then 0 else if k ≤ 15 then 1 else if k ≤ 19 then 2 else if k ≤ 23 then 3 else 7

/-- Sharp maximum dimension. The coarser four ranges in cartanDimBound suffice
for the incidence proof. The first ranks at dimensions two and three are 18 and 22. -/
def cartanSharpBound (k : ℕ) : ℕ :=
  if k < 12 then 0 else if k < 18 then 1 else if k < 22 then 2 else if k < 24 then 3
  else if k < 26 then 4 else if k < 27 then 5 else if k < 28 then 6 else 7

private theorem bound_arithmetic : ∀ (k m : Fin 29) (r : Fin 8),
    28 ≤ k.val + m.val → 9 * m.val ≤ r.val * (m.val + 8) →
      7 ≤ r.val + cartanSharpBound k.val := by
  decide +kernel

/-- The common kernel of the forms indexed by S. -/
def cartanFlat (K : Type*) [Field K] (S : Finset (Fin 28)) : Submodule K (Fin 7 → K) :=
  LinearMap.ker ((flatRows S).map (Int.castRingHom K)).mulVecLin

theorem mem_cartanFlat_iff {K : Type*} [Field K] (S : Finset (Fin 28)) (c : Fin 7 → K) :
    c ∈ cartanFlat K S ↔ ∀ i ∈ S, cartanForms c i = 0 := by
  rw [cartanFlat, LinearMap.mem_ker, funext_iff]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.property⟩

theorem cartanFlat_finrank_le_sharp (K : Type*) [Field K] [CharZero K]
    (k : Fin 29) (S : Finset (Fin 28)) (h : 28 - k.val ≤ S.card) :
    Module.finrank K (cartanFlat K S) ≤ cartanSharpBound k.val := by
  let M := (flatRows S).map (Int.castRingHom K)
  have hr : M.rank ≤ 7 := by simpa using Matrix.rank_le_card_width M
  have hg := gram_estimate S
  rw [integer_rank ℝ, ← integer_rank K, Matrix.map_mul] at hg
  have hl := hg.trans (Nat.mul_le_mul_right _ (Matrix.rank_mul_le_left _ _))
  have hm : S.card ≤ 28 := by simpa using S.card_le_univ
  have hc : 7 ≤ M.rank + cartanSharpBound k.val :=
    bound_arithmetic k ⟨S.card, by omega⟩ ⟨M.rank, by omega⟩ (by dsimp; omega) hl
  have hn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hn
  change M.rank + Module.finrank K (cartanFlat K S) = 7 at hn
  omega

theorem cartanFlat_finrank_le (K : Type*) [Field K] [CharZero K]
    (k : Fin 29) (S : Finset (Fin 28)) (h : 28 - k.val ≤ S.card) :
    Module.finrank K (cartanFlat K S) ≤ cartanDimBound k.val := by
  have he : ∀ j : Fin 29, cartanSharpBound j.val ≤ cartanDimBound j.val := by decide +kernel
  exact (cartanFlat_finrank_le_sharp K k S h).trans (he k)

/- The first d columns of flagBasis span an extremal d-plane. Row i of the
arrangement vanishes on its first flagDepth i columns. -/
private def flagBasis : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, -1, 1;
     0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, -1, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0]

private def flagInverse : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 1, 1, 0, 0;
     0, 0, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0;
     1, 1, 1, 0, 0, 0, 0]

private def flagDepth : Fin 28 → ℕ :=
  ![6,5,4,4,3,3,1,1,0,0,0,0,2,2,1,1,0,0,0,0,0,0,0,0,1,1,2,2]

private def flagZeros (d : ℕ) := Finset.univ.filter (fun i => d ≤ flagDepth i)

private theorem flag_count : ∀ k : Fin 29, cartanSharpBound k.val ≤ 7 ∧
    28 - k.val ≤ (flagZeros (cartanSharpBound k.val)).card := by decide +kernel

private theorem flag_identity : flagInverse * flagBasis = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  revert i j
  decide +kernel

private theorem flag_vanish : ∀ (i : Fin 28) (j : Fin 7), j.val < flagDepth i →
    (cartanCoefficients * flagBasis) i j = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

theorem cartanSharpBound_attained (K : Type*) [Field K] [CharZero K] (k : Fin 29) :
    ∃ S : Finset (Fin 28), 28 - k.val ≤ S.card ∧
      Module.finrank K (cartanFlat K S) = cartanSharpBound k.val := by
  let d := cartanSharpBound k.val
  let S := flagZeros d
  obtain ⟨hd, hs⟩ := flag_count k
  refine ⟨S, hs, le_antisymm (cartanFlat_finrank_le_sharp K k S hs) ?_⟩
  let e : Fin d → Fin 7 := Fin.castLE hd
  let B := flagBasis.submatrix id e
  let L := flagInverse.submatrix e id
  have hl : L * B = 1 := by
    rw [show L * B = (flagInverse * flagBasis).submatrix e e from rfl, flag_identity]
    exact Matrix.submatrix_one e fun _ _ h => Fin.ext (congrArg (@Fin.val 7) h)
  have hz : flatRows S * B = 0 := by
    ext i j
    exact flag_vanish i.val (e j) (j.isLt.trans_le (Finset.mem_filter.mp i.property).2)
  have hL : L.map (Int.castRingHom K) * B.map (Int.castRingHom K) = 1 := by
    rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero _) (map_one _)]
  have hB := Matrix.rank_mul_le_right (L.map (Int.castRingHom K)) (B.map (Int.castRingHom K))
  rw [hL, Matrix.rank_one, Fintype.card_fin] at hB
  have hm : (flatRows S).map (Int.castRingHom K) * B.map (Int.castRingHom K) = 0 := by
    rw [← Matrix.map_mul, hz, Matrix.map_zero _ (map_zero _)]
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hm
  rw [Fintype.card_fin] at hr
  have hn := ((flatRows S).map (Int.castRingHom K)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hn
  change ((flatRows S).map (Int.castRingHom K)).rank + Module.finrank K (cartanFlat K S) = 7 at hn
  change d ≤ Module.finrank K (cartanFlat K S)
  omega

theorem cartan_flat_dimension_le {K : Type*} [Field K] [CharZero K]
    (k : Fin 29) (V : Submodule K (Fin 7 → K)) (S : Finset (Fin 28))
    (hsize : 28 - k.val ≤ S.card) (hv : ∀ c ∈ V, ∀ i ∈ S, cartanForms c i = 0) :
    Module.finrank K V ≤ cartanDimBound k.val :=
  (Submodule.finrank_mono (show V ≤ cartanFlat K S from fun c hc =>
    (mem_cartanFlat_iff S c).2 (hv c hc))).trans (cartanFlat_finrank_le K k S hsize)

/-- A finite cover of the Cartan rank locus by linear subspaces. -/
theorem cartan_rank_locus_cover {K : Type*} [Field K] [CharZero K]
    (k : Fin 29) (c : Fin 7 → K) (h : (wedgeMatrix48 (cartanEmbed c)).rank ≤ k.val) :
    ∃ S : Finset (Fin 28), 28 - k.val ≤ S.card ∧ c ∈ cartanFlat K S := by
  classical
  let S := Finset.univ.filter (fun i => cartanForms c i = 0)
  refine ⟨S, ?_, (mem_cartanFlat_iff S c).2 (fun i hi => (Finset.mem_filter.mp hi).2)⟩
  rw [cartan_wedge_rank, Fintype.card_subtype] at h
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => cartanForms c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hn
  change S.card + (Finset.univ.filter fun i => cartanForms c i ≠ 0).card = 28 at hn
  omega

/-! ## Differential constraints at Table 10, orbit 17 -/

private def kernelColumn : ℕ → SignedColumn 28 :=
  lookupTable%[⟨[4],[]⟩,
    ⟨[5],[]⟩,
    ⟨[9],[]⟩,
    ⟨[10],[3]⟩,
    ⟨[11],[]⟩,
    ⟨[14],[]⟩,
    ⟨[15],[]⟩,
    ⟨[16],[3]⟩,
    ⟨[18],[7]⟩,
    ⟨[1,19],[]⟩,
    ⟨[20],[0]⟩,
    ⟨[22],[13]⟩,
    ⟨[8,23],[]⟩,
    ⟨[25],[2]⟩]

def orbit17TangentPairs (a : Fin 28) : Fin 14 × Fin 14 :=
  (lookupTable%[(0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (0, 10), (0, 11), (0, 12), (1, 2), (1, 5), (1, 8), (1, 11), (1, 12), (2, 6), (2, 7), (2, 9), (2, 10), (2, 11), (2, 13), (3, 7), (3, 10), (3, 11), (4, 11), (5, 9), (5, 10), (5, 13), (6, 10), (8, 13)]) a.val

private def tangentCol : ℕ → Fin 70 :=
  lookupTable%[4, 8, 11, 13, 14, 18, 21, 23, 24, 27, 29, 30, 32, 33, 34, 38, 41, 43, 44, 47, 49, 50, 52, 53, 57, 59, 60, 62]

private def tangentInverse : Array ℕ :=
  #[0x1000000000000000000000000000000000000000000000000000000000000000000000000000027160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001,
    0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001,
    0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x27160000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000000000000000000000000000000000,
    0x271600000000000000000000000000000000000000000000000000,
    0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000,
    0x1000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x271600000000000000000000,
    0x100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000,
    0x2716000000000000000000000000000000000000000000000000000000000000,
    0x27160000000000,
    0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def tangentProduct : Array ℕ :=
  #[0x1,
    0x5f7b5e40000000000,
    0x5f7b5e400000000000000000000,
    0x1000000000000000000000000000000,
    0x10000000000000000000000000000000000000000,
    0x5f7b5e400000000000000000000000000000000000000000000000000,
    0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100000000000000000000000000000000000027170000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717,
    0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7dcfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e40000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100000000000000000000000000000000000000000000000000000000000000000000000005f7dcfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717]

def orbit17TangentMap (K : Type*) [CommRing K] :
    (Fin 70 → K) →ₗ[K] Matrix (Fin 14) (Fin 14) K where
  toFun v := (z412Orbit17Kernel.map (Int.castRingHom K))ᵀ * wedgeLinear K v *
    z412Orbit17Kernel.map (Int.castRingHom K)
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem orbit17TangentMap_ker_iff {K : Type*} [Field K] (v : Fin 70 → K) :
    v ∈ LinearMap.ker (orbit17TangentMap K) ↔
      (z412Orbit17Kernel.map (Int.cast : ℤ → K))ᵀ * wedgeMatrix48 v *
        z412Orbit17Kernel.map (Int.cast : ℤ → K) = 0 :=
  LinearMap.mem_ker

private def basisVector (q : Fin 70) (i : Fin 70) : ℤ := if i = q then 1 else 0

def orbit17TangentMatrix : Matrix (Fin 28) (Fin 70) ℤ :=
  .of fun a q => (z412Orbit17Kernelᵀ * wedgeMatrix48 (basisVector q) * z412Orbit17Kernel)
    (orbit17TangentPairs a).1 (orbit17TangentPairs a).2

private theorem tangent_cast (K : Type*) [CommRing K] (q : Fin 70) :
    (z412Orbit17Kernelᵀ * wedgeMatrix48 (basisVector q) * z412Orbit17Kernel).map
      (Int.castRingHom K) = orbit17TangentMap K (fun i => (basisVector q i : K)) := by
  rw [Matrix.map_mul, Matrix.map_mul, wedge_cast]
  rfl

theorem orbit17TangentMatrix_mulVec {K : Type*} [CommRing K] (v : Fin 70 → K) :
    (orbit17TangentMatrix.map (Int.cast : ℤ → K)) *ᵥ v =
      fun a => orbit17TangentMap K v (orbit17TangentPairs a).1 (orbit17TangentPairs a).2 := by
  have hv : v = ∑ q, v q • (fun i => (basisVector q i : K)) := by
    funext i
    simp [Finset.sum_apply, basisVector]
  funext a
  conv_rhs => rw [hv, map_sum]
  rw [Matrix.sum_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, ← tangent_cast, mul_comm (v q)]
  rfl

theorem orbit17TangentMatrix_ker_of_entries {K : Type*} [Field K] (v : Fin 70 → K)
    (h : ∀ i j, ((z412Orbit17Kernel.map (Int.cast : ℤ → K))ᵀ * wedgeMatrix48 v *
      z412Orbit17Kernel.map (Int.cast : ℤ → K)) i j = 0) :
    v ∈ LinearMap.ker (orbit17TangentMatrix.map (Int.cast : ℤ → K)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, orbit17TangentMatrix_mulVec]
  exact funext fun _ => h _ _

private theorem kernelColumn_eq : ∀ (j : Fin 14) (i : Fin 28),
    z412Orbit17Kernel i j = columnEntry (kernelColumn j.val) i := by decide +kernel

private def tangentEntry (i j : ℕ) : ℤ :=
  let rc := orbit17TangentPairs (Fin.ofNat 28 i)
  sparseSum (kernelColumn rc.2.val) fun b =>
    sparseSum (kernelColumn rc.1.val) fun a => wedgeMatrix48 (basisVector (tangentCol j)) a b

private theorem tangentEntry_eq (i j : Fin 28) :
    tangentEntry i.val j.val = orbit17TangentMatrix i (tangentCol j.val) := by
  simp only [tangentEntry, Fin.ofNat, Nat.mod_eq_of_lt i.isLt, Fin.eta,
    orbit17TangentMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    kernelColumn_eq]
  rw [← sparseSum_eq]
  apply Finset.sum_congr rfl
  intro b _
  rw [← sparseSum_eq]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem tangentMinor : packedOK 28 tangentEntry (fun i => tangentInverse[i]!)
    (fun i => tangentProduct[i]!) = true := by
  decide +kernel

theorem orbit17TangentMatrix_rank_lower (K : Type*) [Field K] [CharZero K] :
    28 ≤ (orbit17TangentMatrix.map (Int.cast : ℤ → K)).rank :=
  rank_lower_of_packed (K := K) orbit17TangentMatrix id (fun j : Fin 28 => tangentCol j.val)
    tangentEntry tangentEntry_eq (by decide) _ _ tangentMinor

theorem orbit17TangentMatrix_rank (K : Type*) [Field K] [CharZero K] :
    (orbit17TangentMatrix.map (Int.cast : ℤ → K)).rank = 28 :=
  le_antisymm (Matrix.rank_le_height _) (orbit17TangentMatrix_rank_lower K)

theorem orbit17TangentMap_ker_finrank_le (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.ker (orbit17TangentMap K)) ≤ 42 := by
  let M := orbit17TangentMatrix.map (Int.cast : ℤ → K)
  have h : LinearMap.ker (orbit17TangentMap K) ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply orbit17TangentMatrix_ker_of_entries
    rw [(orbit17TangentMap_ker_iff v).mp hv]
    exact fun _ _ => rfl
  have hn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hn
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = 70 at hn
  have hr : M.rank = 28 := orbit17TangentMatrix_rank K
  exact (Submodule.finrank_mono h).trans (by omega)

/-! ## Affine rank loci and the two projections -/

def z412RankLocus (K : Type*) [Field K] (k : Fin 29) : Set (Fin 70 → K) :=
  {x | (wedgeMatrix48 x).rank ≤ k.val}

theorem z412_rank_locus_small (K : Type*) [Field K] (k : Fin 29) (hk : k.val ≤ 5) :
    z412RankLocus K k = {0} := by
  ext x
  change (wedgeMatrix48 x).rank ≤ k.val ↔ x = 0
  constructor
  · intro hx
    funext q
    by_contra hq
    have := rank_wedge_ge_six_of_ne_zero x ⟨q, hq⟩
    omega
  · rintro rfl
    change (wedgeLinear K 0).rank ≤ _
    rw [map_zero, Matrix.rank_zero]
    exact Nat.zero_le _

theorem z412_cartan_nullcone_table : ∀ k : Fin 18,
    6 + k.val ≠ 14 →
      cartanDimBound (6 + k.val) + z412NullconeMaxDim k ≤ 3 * (6 + k.val) := by
  decide +kernel

/-- Only positive ranks contribute. At rank zero the projective locus is empty. -/
def z412IncidenceBound (d : Fin 29 → ℕ) : ℕ :=
  Finset.univ.sup fun k => if k.val = 0 then 0 else d k - 1 + 3 * (28 - k.val)

theorem z412_projective_margin (d : Fin 29 → ℕ) (hd : ∀ k, d k ≤ 3 * k.val)
    (k : Fin 29) (hk : k.val ≠ 0) : d k - 1 + 3 * (28 - k.val) ≤ 83 := by
  have := hd k
  omega

theorem z412_incidence_le (d : Fin 29 → ℕ) (hd : ∀ k, d k ≤ 3 * k.val) :
    z412IncidenceBound d ≤ 83 := by
  apply Finset.sup_le
  intro k _
  split
  · decide
  · exact z412_projective_margin d hd k ‹_›

abbrev Z412Alpha := Fin 70 → ℂ
abbrev Z412Half := Fin 3 → Fin 28 → ℂ

/-- After pairing the six hole pairs into complementary pairs and absorbing
their signs, the equations pair the sum of three wedge products with every α. -/
def z412ZeroLocus : Set (Z412Half × Z412Half) :=
  {p | ∀ α : Z412Alpha, ∑ i, dotProduct (p.1 i) (wedgeMatrix48 α *ᵥ p.2 i) = 0}

def z412Rep (i : Fin 94) : Z412Alpha := fun q => (z412NilpotentRep i q : ℂ)

def z412CartanSlice (k : Fin 29) : Set Z412Alpha :=
  cartanEmbed '' {c : Fin 7 → ℂ | cartanEmbed c ∈ z412RankLocus ℂ k}

/-- Geometric inputs. The dimension functions refer to affine dimensions
(with zero as the bound for empty sets). The quotient map is the map to the
seven basic invariants. The nullcone is its zero fiber. The orbit fields
specify the finite classification, stability of the components and the
characteristic-zero tangent formula for orbit dimensions.

The last fields concern the incidence of a nonzero projective cokernel
vector with a point of the first 84-dimensional factor. At corank c the
fiber over that point has dimension c−1 and the second affine factor has
fiber dimension 14+c. -/
structure Z412GeometricPremises where
  dim : Set Z412Alpha → ℕ
  dimZero : dim {0} = 0
  ambient : ∀ X, dim X ≤ 70
  component : Fin 29 → Set Z412Alpha → Prop
  component_subset : ∀ k C, component k C → C ⊆ z412RankLocus ℂ k
  dimension_by_components : ∀ k n, (∀ C, component k C → dim C ≤ n) →
    dim (z412RankLocus ℂ k) ≤ n
  π : Z412Alpha → (Fin 7 → ℂ)
  imageDim : Set (Fin 7 → ℂ) → ℕ
  image_mono : Monotone imageDim
  chevalley_image : ∀ k, π '' z412RankLocus ℂ k = π '' z412CartanSlice k
  image_finite_cover : ∀ (X : Set Z412Alpha) (V : Finset (Fin 28) → Submodule ℂ (Fin 7 → ℂ))
    (n : ℕ), (∀ x ∈ X, ∃ S, ∃ c ∈ V S, cartanEmbed c = x) →
      (∀ S, Module.finrank ℂ (V S) ≤ n) → imageDim (π '' X) ≤ n
  git_slice : ∀ k C, component k C → dim C ≤ imageDim (π '' C) + dim (C ∩ π ⁻¹' {0})
  orbit : Fin 94 → Set Z412Alpha
  nullcone_classification : ∀ x, π x = 0 → x = 0 ∨ ∃ i, x ∈ orbit i
  orbit_dimension : ∀ i, dim (orbit i) =
    ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).rank
  component_invariant : ∀ k C i, component k C → (C ∩ orbit i).Nonempty → z412Rep i ∈ C
  dimension_finite_cover : ∀ (X : Set Z412Alpha) (U : Fin 94 → Set Z412Alpha) (n : ℕ),
    (∀ x ∈ X, x = 0 ∨ ∃ i, x ∈ U i) →
    (∀ i, (X ∩ U i).Nonempty → dim (U i) ≤ n) → dim X ≤ n
  bordered_minors : ∀ C, component 14 C → z412Rep orbit17Idx ∈ C →
    (wedgeMatrix48 (z412Rep orbit17Idx)).rank = 14 →
    wedgeMatrix48 (z412Rep orbit17Idx) * z412Orbit17Kernel.map (Int.cast : ℤ → ℂ) = 0 →
    14 ≤ (z412Orbit17Kernel.map (Int.cast : ℤ → ℂ)).rank →
    dim C ≤ Module.finrank ℂ (LinearMap.ker (orbit17TangentMap ℂ))
  incidenceDim : ℕ
  corankBaseDim : Fin 71 → ℕ
  incidence_over_alpha : incidenceDim ≤ z412IncidenceBound (fun k => dim (z412RankLocus ℂ k))
  incidence_over_base : ∀ c : Fin 71, 1 ≤ c.val → corankBaseDim c + (c.val - 1) ≤ incidenceDim
  zeroDim : Set (Z412Half × Z412Half) → ℕ
  projection : zeroDim z412ZeroLocus ≤ max 98
    (Finset.univ.sup fun c : Fin 71 => if c.val = 0 then 0 else corankBaseDim c + (14 + c.val))
  equations_lower : 168 - 70 ≤ zeroDim z412ZeroLocus

namespace Z412GeometricPremises

theorem quotient_bound (P : Z412GeometricPremises) (k : Fin 29) :
    P.imageDim (P.π '' z412RankLocus ℂ k) ≤ cartanDimBound k.val := by
  rw [P.chevalley_image]
  let V := fun S : Finset (Fin 28) =>
    if 28 - k.val ≤ S.card then cartanFlat ℂ S else (⊥ : Submodule ℂ (Fin 7 → ℂ))
  apply P.image_finite_cover _ V
  · rintro x ⟨c, hc, rfl⟩
    obtain ⟨S, hs, hv⟩ := cartan_rank_locus_cover k c hc
    exact ⟨S, c, by simpa only [V, ite_eq_left hs] using hv, rfl⟩
  · intro S
    let small (W : Submodule ℂ (Fin 7 → ℂ)) := Module.finrank ℂ W ≤ cartanDimBound k.val
    change small (V S)
    by_cases hs : 28 - k.val ≤ S.card
    · rw [show V S = cartanFlat ℂ S from ite_eq_left hs]
      exact cartanFlat_finrank_le ℂ k S hs
    · rw [show V S = ⊥ from ite_eq_right hs]
      simp [small]

private theorem orbit_bound (P : Z412GeometricPremises) (k : Fin 29)
    (C : Set Z412Alpha) (hc : P.component k C) (n : ℕ)
    (h : ∀ i, z412Rep i ∈ C → z412NilpWedgeRank i ≤ k.val → z412NilpAffineDim i ≤ n) :
    P.dim (C ∩ P.π ⁻¹' {0}) ≤ n := by
  apply P.dimension_finite_cover _ P.orbit
  · exact fun x hx => P.nullcone_classification x hx.2
  · rintro i ⟨x, hx, hi⟩
    have hm := P.component_invariant k C i hc ⟨x, hx.1, hi⟩
    have hr : (wedgeMatrix48 (z412Rep i)).rank ≤ k.val := P.component_subset k C hc hm
    unfold z412Rep at hr
    rw [← wedge_cast] at hr
    obtain ⟨hw, ha⟩ := z412_all_94_rank_bounds ℂ i
    rw [P.orbit_dimension]
    exact ha.trans (h i hm (hw.trans hr))

private theorem slice_bound (P : Z412GeometricPremises) (k : Fin 29)
    (C : Set Z412Alpha) (hc : P.component k C) :
    P.dim C ≤ cartanDimBound k.val + P.dim (C ∩ P.π ⁻¹' {0}) := by
  have hm := P.image_mono (Set.image_mono (P.component_subset k C hc) (f := P.π))
  exact (P.git_slice k C hc).trans (Nat.add_le_add_right (hm.trans (P.quotient_bound k)) _)

theorem component_fourteen (P : Z412GeometricPremises) (C : Set Z412Alpha)
    (hc : P.component 14 C) : P.dim C ≤ 42 := by
  by_cases hm : z412Rep orbit17Idx ∈ C
  · refine (P.bordered_minors C hc hm ?_ ?_ (z412_orbit17_kernel_rank_lower ℂ)).trans
      (orbit17TangentMap_ker_finrank_le ℂ)
    · unfold z412Rep
      rw [← wedge_cast]
      exact (z412_orbit17_exact_ranks ℂ).1
    · unfold z412Rep
      rw [← wedge_cast]
      change (z412WedgeMatrix orbit17Idx).map (Int.castRingHom ℂ) *
        z412Orbit17Kernel.map (Int.castRingHom ℂ) = 0
      rw [← Matrix.map_mul, z412_orbit17_wedge_mul_kernel, Matrix.map_zero _ (map_zero _)]
  · have hn : P.dim (C ∩ P.π ⁻¹' {0}) ≤ 41 := by
      apply P.orbit_bound 14 C hc
      intro i hi hw
      by_contra! he
      have hu := z412_orbit17_unique_42_in_R14 i hw he
      exact hm (hu ▸ hi)
    exact (P.slice_bound 14 C hc).trans (Nat.add_le_add_left hn 1)

theorem rank_locus_bound (P : Z412GeometricPremises) (k : Fin 29) :
    P.dim (z412RankLocus ℂ k) ≤ 3 * k.val := by
  by_cases hs : k.val ≤ 5
  · rw [z412_rank_locus_small ℂ k hs, P.dimZero]
    omega
  by_cases hl : 24 ≤ k.val
  · exact (P.ambient _).trans (by omega)
  apply P.dimension_by_components
  intro C hc
  by_cases he : k.val = 14
  · have hk : k = 14 := Fin.ext he
    subst k
    exact P.component_fourteen C hc
  let j : Fin 18 := ⟨k.val - 6, by omega⟩
  have hj : 6 + j.val = k.val := by dsimp [j]; omega
  have hn : P.dim (C ∩ P.π ⁻¹' {0}) ≤ z412NullconeMaxDim j := by
    apply P.orbit_bound k C hc
    intro i _ hw
    exact z412_nullcone_max_dim_table j i (hj.symm ▸ hw)
  have ht := z412_cartan_nullcone_table j (by omega)
  rw [hj] at ht
  exact (P.slice_bound k C hc).trans ((Nat.add_le_add_left hn _).trans ht)

theorem incidence_bound (P : Z412GeometricPremises) : P.incidenceDim ≤ 83 :=
  P.incidence_over_alpha.trans (z412_incidence_le _ P.rank_locus_bound)

theorem projection_bound (P : Z412GeometricPremises) :
    P.zeroDim z412ZeroLocus ≤ max 98 (15 + P.incidenceDim) := by
  apply P.projection.trans
  apply max_le_max_left
  apply Finset.sup_le
  intro c _
  split
  · omega
  · have := P.incidence_over_base c (by omega)
    omega

end Z412GeometricPremises

theorem z412_complete_intersection_of_git_premises (P : Z412GeometricPremises) :
    (∀ k : Fin 29, P.dim (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
      P.incidenceDim ≤ 83 ∧ P.zeroDim z412ZeroLocus = 98 := by
  refine ⟨P.rank_locus_bound, P.incidence_bound, le_antisymm ?_ P.equations_lower⟩
  apply P.projection.trans
  refine max_le le_rfl (Finset.sup_le ?_)
  intro c _
  split
  · decide
  · have hc : 1 ≤ c.val := by omega
    exact dual_cokernel_ci_margin_le (B := 84) (F := 14)
      (by have := P.incidence_bound; omega) hc (P.incidence_over_base c hc)

/-! ## Specialization of the complete-intersection degree formula -/

theorem z412_fulton_ccdeg :
    ∑ k ∈ Finset.range 169, fultonDelta (completeIntersectionSegre 70) k =
      (100 : ℤ) * 2 ^ 70 - 1 :=
  fultonDelta_complete_intersection_sum 70 168 (by decide)

theorem z412_exact_ccdeg_sum :
    (∑ k ∈ Finset.range 169, (2 : ℕ) ^ min k 70) = 100 * 2 ^ 70 - 1 := by
  have h := z412_fulton_ccdeg
  simp_rw [fultonDelta_complete_intersection] at h
  apply Int.ofNat_inj.mp
  rw [Int.natCast_sub (by decide)]
  push_cast
  exact h

theorem z412_exact_ccdeg_value :
    (∑ k ∈ Finset.range 169, (2 : ℕ) ^ min k 70) = 118059162071741130342399 := by
  rw [z412_exact_ccdeg_sum]
  decide +kernel

end W4_CoupledCluster.CCZ412CompleteIntersection
