module

public import FormalChemResearch.CoupledCluster.Exterior.Cartan

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
noncomputable section
namespace FormalChemResearch.CoupledCluster.Exterior.Cartan
open FormalChemResearch.CoupledCluster.Exterior.Certificates

/-! ## Differential constraints at Table 10, orbit 17 -/

def kernelColumn : ℕ → SignedColumn 28 :=
  (fun t : ℕ => (#[⟨[4],[]⟩,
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
    ⟨[25],[2]⟩])[t]!)

def orbit17TangentPairs (a : Fin 28) : Fin 14 × Fin 14 :=
  ((fun t : ℕ => (#[(0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (0, 10), (0, 11), (0, 12), (1, 2), (1, 5), (1, 8), (1, 11), (1, 12), (2, 6), (2, 7), (2, 9), (2, 10), (2, 11), (2, 13), (3, 7), (3, 10), (3, 11), (4, 11), (5, 9), (5, 10), (5, 13), (6, 10), (8, 13)])[t]!)) a.val

def tangentCol : ℕ → Fin 70 :=
  (fun t : ℕ => (#[4, 8, 11, 13, 14, 18, 21, 23, 24, 27, 29, 30, 32, 33, 34, 38, 41, 43, 44, 47, 49, 50, 52, 53, 57, 59, 60, 62])[t]!)

def tangentInverse : Array ℕ :=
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

def tangentProduct : Array ℕ :=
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

def basisVector (q : Fin 70) (i : Fin 70) : ℤ := if i = q then 1 else 0

def orbit17TangentMatrix : Matrix (Fin 28) (Fin 70) ℤ :=
  .of fun a q => (z412Orbit17Kernelᵀ * wedgeMatrix48 (basisVector q) * z412Orbit17Kernel)
    (orbit17TangentPairs a).1 (orbit17TangentPairs a).2

theorem tangent_cast (K : Type*) [CommRing K] (q : Fin 70) :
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

theorem kernelColumn_eq : ∀ (j : Fin 14) (i : Fin 28),
    z412Orbit17Kernel i j = columnEntry (kernelColumn j.val) i := by decide +kernel

def tangentEntry (i j : ℕ) : ℤ :=
  let rc := orbit17TangentPairs (Fin.ofNat 28 i)
  sparseSum (kernelColumn rc.2.val) fun b =>
    sparseSum (kernelColumn rc.1.val) fun a => wedgeMatrix48 (basisVector (tangentCol j)) a b

theorem tangentEntry_eq (i j : Fin 28) :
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

theorem tangentMinor : packedOK 28 tangentEntry (fun i => tangentInverse[i]!)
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
  {p : Z412Half × Z412Half | ∀ α : Z412Alpha, ∑ i, dotProduct (p.1 i) (wedgeMatrix48 α *ᵥ p.2 i) = 0}

def z412Rep (i : Fin 94) : Z412Alpha := fun q => Int.cast (z412NilpotentRep i q)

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

theorem orbit_bound (P : Z412GeometricPremises) (k : Fin 29)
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

theorem slice_bound (P : Z412GeometricPremises) (k : Fin 29)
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

end FormalChemResearch.CoupledCluster.Exterior.Cartan
