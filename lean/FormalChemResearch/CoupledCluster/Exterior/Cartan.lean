module

public import FormalChemResearch.CoupledCluster.Exterior.Nilpotent

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
noncomputable section
namespace FormalChemResearch.CoupledCluster.Exterior.Cartan
open FormalChemResearch.CoupledCluster.Exterior.Certificates

/-- The equality case of the dual-cokernel estimate. The two projections
have fibers of dimensions c−1 and F+c on the corank-c stratum. -/
theorem dual_cokernel_ci_margin_le {B F I₁ c dim : ℕ} (hB : I₁ + 1 ≤ B)
    (hc : 1 ≤ c) (hd : dim + (c - 1) ≤ I₁) : dim + (F + c) ≤ B + F := by
  omega

def wedgeLinear (K : Type*) [CommRing K] :
    (Fin 70 → K) →ₗ[K] Matrix (Fin 28) (Fin 28) K where
  toFun := fun α => wedgeMatrix48 α
  map_add' x y := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Certificates.coefficient, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' a x := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Certificates.coefficient, Pi.smul_apply, RingHom.id_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

theorem wedge_cast (K : Type*) [CommRing K] (x : Fin 70 → ℤ) :
    (wedgeMatrix48 x).map (Int.castRingHom K) = wedgeMatrix48 (fun q => (x q : K)) := by
  ext i j
  simp only [wedgeMatrix48, of_apply, Certificates.coefficient, Matrix.map_apply, Int.coe_castRingHom]
  split_ifs <;> simp

def sparseSum (v : SignedColumn 28) (f : Fin 28 → ℤ) :=
  (List.map f v.pos).sum - (List.map f v.neg).sum

theorem sparseSum_eq (v : SignedColumn 28) (f : Fin 28 → ℤ) :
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
def firstQuad : Fin 7 → Fin 70 :=
  #v[0, 9, 14, 20, 23, 27, 28].get

def eigenColumn : ℕ → SignedColumn 28 :=
  (fun t : ℕ => (#[⟨[0,13,22,27],[]⟩,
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
    ⟨[6,18],[11,15]⟩])[t]!)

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
  toFun := fun c => cartanEmbed c
  map_add' x y := by simp [cartanEmbed, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [cartanEmbed, Finset.smul_sum, smul_smul]

theorem cartanEmbed_firstQuad {K : Type*} [CommRing K] (c : Fin 7 → K) (j : Fin 7) :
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

theorem orthogonal_check : ∀ i j : Fin 28,
    sparseSum (eigenColumn j.val) (fun k => cartanChange k i) = if i = j then 4 else 0 := by
  decide +kernel

theorem eigen_check : ∀ (b : Fin 7) (i j : Fin 28),
    sparseSum (eigenColumn j.val) (fun k => wedgeMatrix48 (cartanBasis b) i k) =
      cartanChange i j * cartanCoefficients j b := by
  decide +kernel

theorem gram_check : ∀ i j : Fin 28,
    let a := cartanCoefficients i
    let b := cartanCoefficients j
    let g := a 0 * b 0 + (a 1 * b 1 + (a 2 * b 2 + (a 3 * b 3 +
      (a 4 * b 4 + (a 5 * b 5 + a 6 * b 6)))))
    (i = j → g = 3) ∧ g * g = 1 + (if i = j then 8 else 0) := by
  decide +kernel

theorem eigen_integer (b : Fin 7) :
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
theorem rational_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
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

theorem integer_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [Field K] [CharZero K] (G : Matrix ι ι ℤ) :
    (G.map (Int.castRingHom K)).rank = (G.map (Int.castRingHom ℚ)).rank := by
  have e : (G.map (Int.castRingHom ℚ)).map (Rat.castHom K) = G.map (Int.castRingHom K) := by
    ext i j
    simp
  rw [← e, rational_rank]

open Unitary in
theorem trace_rank_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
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

theorem gram_entries (i j : Fin 28) :
    let G := cartanCoefficients * cartanCoefficientsᵀ
    (i = j → G i j = 3) ∧ G i j * G i j = 1 + (if i = j then 8 else 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  exact gram_check i j

def flatRows (S : Finset (Fin 28)) : Matrix S (Fin 7) ℤ :=
  cartanCoefficients.submatrix Subtype.val id

theorem gram_estimate (S : Finset (Fin 28)) :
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
  if k < 12 then 0 else if k < 16 then 1 else if k < 20 then 2 else if k < 24 then 3 else 7

/-- Sharp maximum dimension. The coarser four ranges in cartanDimBound suffice
for the incidence proof. The first ranks at dimensions two and three are 18 and 22. -/
def cartanSharpBound (k : ℕ) : ℕ :=
  if k < 12 then 0 else if k < 18 then 1 else if k < 22 then 2 else if k < 24 then 3
  else if k < 26 then 4 else if k < 27 then 5 else if k < 28 then 6 else 7

theorem bound_arithmetic : ∀ (k m : Fin 29) (r : Fin 8),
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
def flagBasis : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, -1, 1;
     0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, -1, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0]

def flagInverse : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 1, 1, 0, 0;
     0, 0, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0;
     1, 1, 1, 0, 0, 0, 0]

def flagDepth : Fin 28 → ℕ :=
  ![6,5,4,4,3,3,1,1,0,0,0,0,2,2,1,1,0,0,0,0,0,0,0,0,1,1,2,2]

def flagZeros (d : ℕ) := Finset.univ.filter (fun i => d ≤ flagDepth i)

theorem flag_count : ∀ k : Fin 29, cartanSharpBound k.val ≤ 7 ∧
    28 - k.val ≤ (flagZeros (cartanSharpBound k.val)).card := by decide +kernel

theorem flag_identity : flagInverse * flagBasis = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  revert i j
  decide +kernel

theorem flag_vanish : ∀ (i : Fin 28) (j : Fin 7), j.val < flagDepth i →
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

end FormalChemResearch.CoupledCluster.Exterior.Cartan
