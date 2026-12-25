module

public import FormalChemResearch.CoupledCluster.Exterior.Quotient
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Reflection
open Cartan Chart Certificates Reduction Orbit Invariants FormalChemResearch.CoupledCluster.Exterior.Quotient
noncomputable section
/-! ## Section 1: The 63 positive reflection roots of W(E7) on the Cartan slice -/

def root63Packed : ℕ → ℕ :=
  (fun t : ℕ => (#[0x92494, 0x924a2, 0x92512, 0x92892, 0x94492, 0xa2492, 0x112492, 0xdb692, 0x5b692, 0xcb692, 0x4b692, 0xd9692, 0x59692, 0xc9692, 0x49692, 0xda4da, 0x5a4da, 0xca4da, 0x4a4da, 0xda45a, 0x5a45a, 0xca45a, 0x4a45a, 0x936da, 0x916da, 0x932da, 0x912da, 0x9365a, 0x9165a, 0x9325a, 0x9125a, 0xd34d3, 0x534d3, 0xd14d3, 0x514d3, 0xd3453, 0x53453, 0xd1453, 0x51453, 0x9a6d3, 0x8a6d3, 0x9a2d3, 0x8a2d3, 0x9a653, 0x8a653, 0x9a253, 0x8a253, 0x9b49b, 0x8b49b, 0x9949b, 0x8949b, 0x9b48b, 0x8b48b, 0x9948b, 0x8948b, 0xd269b, 0x5269b, 0xd229b, 0x5229b, 0xd268b, 0x5268b, 0xd228b, 0x5228b])[t]!)

def cartanPacked : ℕ → ℕ :=
  (fun t : ℕ => (#[0x156a, 0x1542, 0x1548, 0x1560, 0x1694, 0x1414, 0x1496, 0x1616, 0x2956, 0x156, 0x954, 0x2154, 0x1111, 0x1991, 0x1919, 0x1199, 0x459, 0x2659, 0x2451, 0x651, 0x2585, 0x505, 0x5a5, 0x2525, 0x1a65, 0x1065, 0x1245, 0x1845])[t]!)

def root63Nat (k j : ℕ) : ℤ :=
  (((root63Packed k >>> (3 * j)) % 8 : ℕ) : ℤ) - 2

def cartanNat (r j : ℕ) : ℤ :=
  (((cartanPacked r >>> (2 * j)) % 4 : ℕ) : ℤ) - 1

def root63 (k : Fin 63) (j : Fin 7) : ℤ := root63Nat k.val j.val

theorem cartanNat_eq_ok :
    allBelow (fun r => allBelow (fun j =>
      cartanNat r j == cartanCoefficients (Fin.ofNat 28 r) (Fin.ofNat 7 j)) 7) 28 = true := by
  decide +kernel

theorem cartanNat_eq (r : Fin 28) (j : Fin 7) :
    cartanNat r.val j.val = cartanCoefficients r j := by
  have h := beq_iff_eq.mp (allBelow_iff.mp (allBelow_iff.mp cartanNat_eq_ok r.val r.isLt) j.val j.isLt)
  simpa only [Fin.ofNat, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt j.isLt, Fin.eta] using h

def dotZ7 (u v : Fin 7 → ℤ) : ℤ :=
  (List.ofFn fun j => u j * v j).sum

def dotNat7 (u v : ℕ → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6

theorem dotZ7_eq_dotNat7 (u v : Fin 7 → ℤ) (uf vf : ℕ → ℤ)
    (hu : ∀ j : Fin 7, u j = uf j.val) (hv : ∀ j : Fin 7, v j = vf j.val) :
    dotZ7 u v = dotNat7 uf vf := by
  simp only [dotZ7, dotNat7, List.sum_ofFn, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    hu, hv, Fin.val_zero, Fin.val_succ]
  ring

theorem dotZ7_cast (u v : Fin 7 → ℤ) :
    ((dotZ7 u v : ℤ) : ℂ) = dotProduct (fun j => (u j : ℂ)) (fun j => (v j : ℂ)) := by
  simp only [dotZ7, List.sum_ofFn, Int.cast_sum, Int.cast_mul, dotProduct]

theorem root63_norm_sq_ok :
    allBelow (fun k => dotNat7 (root63Nat k) (root63Nat k) == 4) 63 = true := by
  decide +kernel

theorem root63_norm_sq (k : Fin 63) : dotZ7 (root63 k) (root63 k) = 4 := by
  rw [dotZ7_eq_dotNat7 (root63 k) (root63 k) (root63Nat k.val) (root63Nat k.val)
    (fun _ => rfl) (fun _ => rfl)]
  exact beq_iff_eq.mp (allBelow_iff.mp root63_norm_sq_ok k.val k.isLt)

def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => anyBelow p n || p n

theorem anyBelow_iff {p : ℕ → Bool} {n : ℕ} :
    anyBelow p n = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    rw [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hp⟩
      · exact Or.inr hp

theorem root63_nonzero_ok :
    allBelow (fun k => anyBelow (fun j => root63Nat k j != 0) 7) 63 = true := by
  decide +kernel

theorem root63_nonzero (k : Fin 63) : ∃ j : Fin 7, root63 k j ≠ 0 := by
  obtain ⟨j, hj, hne⟩ := anyBelow_iff.mp (allBelow_iff.mp root63_nonzero_ok k.val k.isLt)
  exact ⟨⟨j, hj⟩, by simpa [root63] using hne⟩

theorem root63_nonprop_ok :
    allBelow (fun k₁ => allBelow (fun k₂ =>
      k₁ == k₂ || anyBelow (fun i => anyBelow (fun j =>
        root63Nat k₁ i * root63Nat k₂ j != root63Nat k₁ j * root63Nat k₂ i) 7) 7) 63) 63 = true := by
  decide +kernel

theorem root63_nonprop (k₁ k₂ : Fin 63) (hne : k₁ ≠ k₂) :
    ∃ i j : Fin 7, root63 k₁ i * root63 k₂ j ≠ root63 k₁ j * root63 k₂ i := by
  have h1 := allBelow_iff.mp (allBelow_iff.mp root63_nonprop_ok k₁.val k₁.isLt) k₂.val k₂.isLt
  rw [Bool.or_eq_true] at h1
  have h2 := h1.resolve_left (by intro heq; exact hne (Fin.ext (beq_iff_eq.mp heq)))
  obtain ⟨i, hi, h3⟩ := anyBelow_iff.mp h2
  obtain ⟨j, hj, h4⟩ := anyBelow_iff.mp h3
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, by simpa [root63] using h4⟩

theorem cartanCoefficients_gram_Z : ∀ a b : Fin 7,
    (List.ofFn fun r : Fin 28 => cartanCoefficients r a * cartanCoefficients r b).sum =
      if a = b then 12 else 0 := by
  decide +kernel

theorem cartanCoefficients_distinct_ok :
    allBelow (fun r₁ => allBelow (fun r₂ =>
      (r₁ == r₂ || anyBelow (fun j => cartanNat r₁ j != cartanNat r₂ j) 7) &&
      anyBelow (fun j => cartanNat r₁ j != -cartanNat r₂ j) 7) 28) 28 = true := by
  decide +kernel

theorem cartanCoefficients_distinct :
    (∀ r₁ r₂ : Fin 28, (∀ j : Fin 7, cartanCoefficients r₁ j = cartanCoefficients r₂ j) → r₁ = r₂) ∧
    (∀ r₁ r₂ : Fin 28, ¬(∀ j : Fin 7, cartanCoefficients r₁ j = -cartanCoefficients r₂ j)) := by
  constructor
  · intro r₁ r₂ h
    by_contra hne
    have h1 := (Bool.and_eq_true_iff.mp
      (allBelow_iff.mp (allBelow_iff.mp cartanCoefficients_distinct_ok r₁.val r₁.isLt)
        r₂.val r₂.isLt)).1
    rw [Bool.or_eq_true] at h1
    have h2 := h1.resolve_left (by intro heq; exact hne (Fin.ext (beq_iff_eq.mp heq)))
    obtain ⟨j, hj, h3⟩ := anyBelow_iff.mp h2
    have h4 : cartanNat r₁.val j ≠ cartanNat r₂.val j := by simpa using h3
    rw [cartanNat_eq r₁ ⟨j, hj⟩, cartanNat_eq r₂ ⟨j, hj⟩] at h4
    exact h4 (h ⟨j, hj⟩)
  · intro r₁ r₂ h
    have h1 := (Bool.and_eq_true_iff.mp
      (allBelow_iff.mp (allBelow_iff.mp cartanCoefficients_distinct_ok r₁.val r₁.isLt)
        r₂.val r₂.isLt)).2
    obtain ⟨j, hj, h3⟩ := anyBelow_iff.mp h1
    have h4 : cartanNat r₁.val j ≠ -cartanNat r₂.val j := by simpa using h3
    rw [cartanNat_eq r₁ ⟨j, hj⟩, cartanNat_eq r₂ ⟨j, hj⟩] at h4
    exact h4 (h ⟨j, hj⟩)

def root63ReflectTable : ℕ → ℕ :=
  (fun t : ℕ => (#[
    0xdb4cb0bacaa89a48a079c69855745334f24b147043,
    0xdb4cb0bacaa896786375f65b59449038c2880c11c5,
    0xd77c73b6fa6b9a48a079c69859449038c288043147,
    0xdb4cb0ae9bed9a48a06d97dd5944902c93cd184080,
    0xcf1df5bacaa88e19e579c69859449024b34f184080,
    0xc73d77bacaa89a48a065b75f4d15d538c288184080,
    0xdb4cb0a6bb6f86396779c69845355738c288184080,
    0xdb4ae9baccf19a46d979c8e15942c938c4d1184080,
    0xdb4b2ec32aa861a8a079c92620a49038c516184080,
    0xa2acb0bacd369a471e82269828849038c594184080,
    0xbedcb0df5aa87dd8a09e569859424b38c453184080,
    0xaa8cb0bacdb46988a079c9a459430e412288184080,
    0xb6fcb0d77aa89a465b79c8633cd4905d5288184080,
    0xdb4a6bbacc7375f8a096769834f490557288184080,
    0xdb4baccb0aa89a479c8a069859438c490288184080,
    0xda2ca662c728c24d207aa6ae59400238c288184412,
    0xda5ca1b9da999b58b17ad6a90c149038c2881845d5,
    0x9f48f07ec6e8de4ce0bdcad804349038c288184557,
    0x834930b9aa9e9b28b6a1cb1859408038c288184490,
    0x8f49f0b99a9dce4de07a96ad5941c538c2884d1080,
    0x93483072c6289b68b27ae6aa10649038c288516080,
    0xda6ca2b9ea9ad24c20b1ca1818449038c288594080,
    0xda1ca56ec7e89b18b5adcbd859414738c288453080,
    0x674c9fba39689abb60c5c6b759449038c0c11842c9,
    0xd9e630ba6828b248aad1c6b259449000228818430e,
    0x734c9a92caa29aea207b6c1859449008028818438c,
    0xd9b77086caa7a648af7b3d5859449038c04318424b,
    0xd987b08acaa49a8ba0c9c6b459449038c10620a080,
    0x7f4c999ecaa1be48a9ddc6b15944901c52883cd080,
    0xd9d6f0ba58e89adae07b5cd859449014728834f080,
    0x6b4c9cba09a8aa48ac7b0d9859449038c184288080,
    0x434c942ac3a89a410079c6985b04b6a8cb881a20a0,
    0x5f4c93b8fa8b0458a079c698dd4c50b4ca481a50a7,
    0xd9547036c2681418a079c6985b54b33af2ab1a70a5,
    0xd925b0b88a8c9a400479c698c94d103a82ac1a00a2,
    0xd91570b8ba8f9a40c779c6985b34b5a4cb488448c0,
    0xd964b03ac2a81828a079c698d14c90b8ca88984900,
    0x534c90b8ca880868a079c6985b64b03ac2a8904980,
    0x4f4c9726c3689a41c379c698c54dd03ab2af8c4840,
    0xd8bc8db915e89a48a079c045ad44ad3b1d4819909b,
    0x3342b0b944a89a48a01006985aca903b6c8819e09c,
    0xd8ec885aca909a48a0004698b944a8d0c2b019c09e,
    0x2743f04eca959a48a079c1415a9bd0ccc2b719b099,
    0x2b433042ca969a48a079c182a144ae3b2d88684600,
    0xd8dc8b56ca939a48a00c76985afa503b5c487447c0,
    0x3f4270b974689a48a01c3698b544abdcc2b37c4740,
    0xd88c8eb925289a48a079c0865aab10c0c2b4604680,
    0xdb4006bacaa89905a078a68e8944a460c708c040b2,
    0x1c1cb0bacaa89954e03dc2d85a58d07cc6c8dc40b5,
    0x47cb0bacaa85e489178d6899d44a139d299d440b7,
    0xdb4180bacaa84a489421c3185a099039a29ec840b0,
    0xdb4143bacaa84648972dc3d88544a76cc7c81b3c40,
    0x84cb0bacaa852489278e68a5a681070c6081b4d80,
    0x102cb0bacaa899642031c2189144a239e29a1b6d00,
    0xdb40c5bacaa899356078968d5a395039929d1b1cc0,
    0xdb4cb0bac1c12e436045c69559949f3a39c8ac40a9,
    0xdb4cb0006aa898c88a59c6927946103a4808b040ae,
    0xdb4cb0180aa83a422079441859c49a98c2a2b840ac,
    0xdb4cb0bac04798988f7935d86d475084c2a5a440ab,
    0xdb4cb0bac08498a88c79051859a49c3a09081a8a80,
    0xdb4cb0143aa83642e07974d87546d03a78c81afb40,
    0xdb4cb00c5aa898f88955c69159f49994c2a11adbc0,
    0xdb4cb0bac1022243a049c69661479088c2a61aaa00])[t]!)

def reflImgIdxNat (k r : ℕ) : ℕ :=
  ((root63ReflectTable k >>> (6 * r)) % 64) >>> 1

def reflImgSignNat (k r : ℕ) : Bool :=
  ((root63ReflectTable k >>> (6 * r)) % 2) == 1

theorem root63_reflect_cartan_ok :
    allBelow (fun k => allBelow (fun r =>
      let ip := dotNat7 (cartanNat r) (root63Nat k)
      let r' := reflImgIdxNat k r
      let s := reflImgSignNat k r
      (ip % 2 == 0) && (r' < 28) &&
      allBelow (fun j =>
        cartanNat r j - (ip / 2) * root63Nat k j ==
          if s then -cartanNat r' j else cartanNat r' j) 7) 28) 63 = true := by
  decide +kernel

theorem root63_reflect_cartan_Z (k : Fin 63) (r : Fin 28) :
    dotZ7 (cartanCoefficients r) (root63 k) % 2 = 0 ∧
    ∃ (r' : Fin 28) (s : Bool), ∀ j : Fin 7,
      cartanCoefficients r j - (dotZ7 (cartanCoefficients r) (root63 k) / 2) * root63 k j =
        if s then -cartanCoefficients r' j else cartanCoefficients r' j := by
  have h0 := allBelow_iff.mp (allBelow_iff.mp root63_reflect_cartan_ok k.val k.isLt) r.val r.isLt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
  obtain ⟨⟨heven, hlt⟩, hcoords⟩ := h0
  have hip : dotZ7 (cartanCoefficients r) (root63 k) = dotNat7 (cartanNat r.val) (root63Nat k.val) :=
    dotZ7_eq_dotNat7 _ _ _ _ (fun j => (cartanNat_eq r j).symm) (fun _ => rfl)
  rw [hip]
  refine ⟨heven, ⟨reflImgIdxNat k.val r.val, hlt⟩, reflImgSignNat k.val r.val, fun j => ?_⟩
  have hj := beq_iff_eq.mp (allBelow_iff.mp hcoords j.val j.isLt)
  rw [← cartanNat_eq r j, ← cartanNat_eq ⟨reflImgIdxNat k.val r.val, hlt⟩ j]
  exact hj

def reflMat (k : Fin 63) : Matrix (Fin 7) (Fin 7) ℂ :=
  1 - (1 / 2 : ℂ) • Matrix.of fun i j => (root63 k i : ℂ) * (root63 k j : ℂ)

theorem reflMat_transpose (k : Fin 63) : (reflMat k)ᵀ = reflMat k := by
  ext i j
  simp only [reflMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]
  ring

theorem reflMat_mulVec (k : Fin 63) (x : Fin 7 → ℂ) :
    reflMat k *ᵥ x = x - ((1 / 2 : ℂ) * dotProduct (fun j => (root63 k j : ℂ)) x) •
      (fun j => (root63 k j : ℂ)) := by
  rw [reflMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem reflMat_mul_self (k : Fin 63) : reflMat k * reflMat k = 1 := by
  have hnorm : dotProduct (fun j => (root63 k j : ℂ)) (fun j => (root63 k j : ℂ)) = 4 := by
    rw [← dotZ7_cast, root63_norm_sq k]; norm_num
  ext i j
  have hcol : (reflMat k * reflMat k) *ᵥ Pi.single j 1 =
      (1 : Matrix (Fin 7) (Fin 7) ℂ) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hnorm, Matrix.one_mulVec]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hcol i

theorem reflMat_det (k : Fin 63) : (reflMat k).det = -1 := by
  let v : Fin 7 → ℂ := fun j => (root63 k j : ℂ)
  have hv : dotProduct v v = 4 := by
    rw [← dotZ7_cast, root63_norm_sq k]; norm_num
  let L : (Fin 7 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => dotProduct v x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hLv : L v = 4 := hv
  have hsurj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c / 4) • v, ?_⟩
    simp only [map_smul, hLv, smul_eq_mul]
    ring
  have hker6 : Module.finrank ℂ (LinearMap.ker L) = 6 := by
    have h := L.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
    omega
  let bK := Module.finBasisOfFinrankEq ℂ (LinearMap.ker L) hker6
  let bVec : Fin 7 → (Fin 7 → ℂ) := Fin.snoc (fun i : Fin 6 => (bK i).1) v
  have hli : LinearIndependent ℂ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h6 : c (Fin.last 6) = 0 := by
      have hL := congrArg L hc
      rw [map_sum, map_zero, Fin.sum_univ_castSucc] at hL
      have hzero : ∀ i : Fin 6, L (c i.castSucc • bVec i.castSucc) = 0 := by
        intro i
        rw [map_smul, show bVec i.castSucc = (bK i).1 from Fin.snoc_castSucc _ _ _,
          LinearMap.mem_ker.mp (bK i).2, smul_zero]
      simp only [hzero, Finset.sum_const_zero, zero_add,
        show bVec (Fin.last 6) = v from Fin.snoc_last _ _, map_smul, hLv, smul_eq_mul] at hL
      exact (mul_eq_zero.mp hL).resolve_right (by norm_num)
    rw [Fin.sum_univ_castSucc, h6, zero_smul, add_zero] at hc
    have hK : ∑ i : Fin 6, c i.castSucc • bK i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simpa only [Submodule.coe_smul, bVec, Fin.snoc_castSucc] using hc
    have hci := Fintype.linearIndependent_iff.mp bK.linearIndependent (fun i => c i.castSucc) hK
    intro j
    cases j using Fin.lastCases with
    | last => exact h6
    | cast i => exact hci i
  let b : Module.Basis (Fin 7) ℂ (Fin 7 → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_eq (j : Fin 7) : b j = bVec j := by
    simp [b]
  have hT : LinearMap.toMatrix b b (reflMat k).mulVecLin =
      Matrix.diagonal (Fin.snoc (fun _ : Fin 6 => (1 : ℂ)) (-1)) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    cases j using Fin.lastCases with
    | last =>
      have hbj : b (Fin.last 6) = v := by
        rw [hb_eq]; exact Fin.snoc_last _ _
      have hTv : (reflMat k).mulVecLin (b (Fin.last 6)) = (-1 : ℂ) • b (Fin.last 6) := by
        rw [hbj, Matrix.mulVecLin_apply, reflMat_mulVec, hv]
        funext l
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hTv, map_smul, Finsupp.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hij : i = Fin.last 6
      · subst hij
        rw [Module.Basis.repr_self, Finsupp.single_eq_same, ite_eq_left rfl, mul_one,
          Fin.snoc_last]
      · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hij, ite_eq_right hij,
          mul_zero]
    | cast j' =>
      have hbj : b j'.castSucc = (bK j').1 := by
        rw [hb_eq]; exact Fin.snoc_castSucc _ _ _
      have hTj : (reflMat k).mulVecLin (b j'.castSucc) = b j'.castSucc := by
        rw [hbj, Matrix.mulVecLin_apply, reflMat_mulVec]
        have hker : dotProduct v (bK j').1 = 0 := LinearMap.mem_ker.mp (bK j').2
        rw [hker, mul_zero, zero_smul, sub_zero]
      rw [hTj, Matrix.diagonal_apply]
      by_cases hij : i = j'.castSucc
      · subst hij
        rw [Module.Basis.repr_self, Finsupp.single_eq_same, ite_eq_left rfl, Fin.snoc_castSucc]
      · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hij, ite_eq_right hij]
  have hdet : (reflMat k).det = LinearMap.det (reflMat k).mulVecLin := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin 7))]
    congr 1
    ext i j
    simp [Matrix.mulVec_single]
  rw [hdet, ← LinearMap.det_toMatrix b, hT, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Finset.prod_const_one, one_mul]
  exact Fin.snoc_last (α := fun _ : Fin 7 => ℂ) (-1 : ℂ) (fun _ : Fin 6 => (1 : ℂ))

def W56 (a : Fin 28 × Bool) : Fin 7 → ℂ :=
  (if a.2 then (-1 : ℂ) else 1) • (fun j => (cartanCoefficients a.1 j : ℂ))

theorem W56_injective : Function.Injective W56 := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  have hZ (j : Fin 7) :
      ((if s₁ then -cartanCoefficients r₁ j else cartanCoefficients r₁ j : ℤ) : ℂ) =
      ((if s₂ then -cartanCoefficients r₂ j else cartanCoefficients r₂ j : ℤ) : ℂ) := by
    have hj := congrFun h j
    cases s₁ <;> cases s₂ <;> simpa [W56] using hj
  have hZ' (j : Fin 7) :
      (if s₁ then -cartanCoefficients r₁ j else cartanCoefficients r₁ j) =
      (if s₂ then -cartanCoefficients r₂ j else cartanCoefficients r₂ j) :=
    Int.cast_injective (hZ j)
  cases s₁ <;> cases s₂
  · simp only [Bool.false_eq_true, ite_false] at hZ'
    exact Prod.ext (cartanCoefficients_distinct.1 r₁ r₂ hZ') rfl
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hZ'
    exact False.elim (cartanCoefficients_distinct.2 r₁ r₂ hZ')
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hZ'
    exact False.elim (cartanCoefficients_distinct.2 r₂ r₁ fun j => (hZ' j).symm)
  · simp only [ite_true, neg_inj] at hZ'
    exact Prod.ext (cartanCoefficients_distinct.1 r₁ r₂ hZ') rfl

theorem reflMat_perm_cartan (k : Fin 63) :
    ∃ (σ : Equiv.Perm (Fin 28)) (sgn : Fin 28 → Bool), ∀ r : Fin 28,
      reflMat k *ᵥ (fun j => (cartanCoefficients r j : ℂ)) =
        (if sgn r then (-1 : ℂ) else 1) • (fun j => (cartanCoefficients (σ r) j : ℂ)) := by
  choose r' s' hr' using fun r => (root63_reflect_cartan_Z k r).2
  have hact (r : Fin 28) :
      reflMat k *ᵥ (fun j => (cartanCoefficients r j : ℂ)) =
        (if s' r then (-1 : ℂ) else 1) • (fun j => (cartanCoefficients (r' r) j : ℂ)) := by
    have heven := (root63_reflect_cartan_Z k r).1
    have hdiv : (dotZ7 (cartanCoefficients r) (root63 k) : ℂ) =
        2 * ((dotZ7 (cartanCoefficients r) (root63 k) / 2 : ℤ) : ℂ) := by
      have h2 : dotZ7 (cartanCoefficients r) (root63 k) =
          2 * (dotZ7 (cartanCoefficients r) (root63 k) / 2) := by omega
      exact_mod_cast h2
    funext j
    rw [reflMat_mulVec, dotProduct_comm, ← dotZ7_cast, hdiv]
    have hZ := congrArg (Int.cast : ℤ → ℂ) (hr' r j)
    simp only [Int.cast_sub, Int.cast_mul, apply_ite Int.cast, Int.cast_neg] at hZ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (1 / 2 : ℂ) * (2 * ((dotZ7 (cartanCoefficients r) (root63 k) / 2 : ℤ) : ℂ)) *
        (root63 k j : ℂ) = ((dotZ7 (cartanCoefficients r) (root63 k) / 2 : ℤ) : ℂ) *
        (root63 k j : ℂ) by ring, hZ]
    cases s' r <;> simp
  have hinj : Function.Injective r' := by
    intro r₁ r₂ h
    have h1 := hact r₁
    have h2 := hact r₂
    rw [h] at h1
    by_cases hs : s' r₁ = s' r₂
    · rw [hs] at h1
      have heq := h1.trans h2.symm
      have hmul := congrArg (reflMat k *ᵥ ·) heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, reflMat_mul_self, Matrix.one_mulVec,
        Matrix.one_mulVec] at hmul
      exact cartanCoefficients_distinct.1 r₁ r₂ fun j => Int.cast_injective (congrFun hmul j)
    · have hneg : reflMat k *ᵥ (fun j => (cartanCoefficients r₁ j : ℂ)) =
          -(reflMat k *ᵥ (fun j => (cartanCoefficients r₂ j : ℂ))) := by
        rw [h1, h2]
        cases h1s : s' r₁ <;> cases h2s : s' r₂ <;> simp_all
      have hmul := congrArg (reflMat k *ᵥ ·) hneg
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, reflMat_mul_self,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact False.elim (cartanCoefficients_distinct.2 r₁ r₂ fun j =>
        Int.cast_injective (by simpa using congrFun hmul j))
  exact ⟨Equiv.ofBijective r' (Finite.injective_iff_bijective.mp hinj), s', hact⟩

theorem reflMat_perm_W56 (k : Fin 63) :
    ∃ τ : Equiv.Perm (Fin 28 × Bool), ∀ a : Fin 28 × Bool,
      reflMat k *ᵥ W56 a = W56 (τ a) := by
  obtain ⟨σ, sgn, hσ⟩ := reflMat_perm_cartan k
  let f : Fin 28 × Bool → Fin 28 × Bool := fun a => (σ a.1, xor a.2 (sgn a.1))
  have hf : ∀ a, reflMat k *ᵥ W56 a = W56 (f a) := by
    rintro ⟨r, b⟩
    simp only [W56, f, Matrix.mulVec_smul, hσ r, smul_smul]
    rcases Bool.eq_false_or_eq_true (sgn r) with hs | hs <;> cases b <;> simp [hs]
  have hinj : Function.Injective f := by
    intro a₁ a₂ h
    apply W56_injective
    have heq : reflMat k *ᵥ W56 a₁ = reflMat k *ᵥ W56 a₂ := by rw [hf, hf, h]
    have hmul := congrArg (reflMat k *ᵥ ·) heq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, reflMat_mul_self, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

theorem cartanCoefficients_gram_C :
    (cartanCoefficients.map (Int.cast : ℤ → ℂ))ᵀ * (cartanCoefficients.map (Int.cast : ℤ → ℂ)) =
      (12 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hZ := congrArg (Int.cast : ℤ → ℂ) (cartanCoefficients_gram_Z a b)
  simp only [List.sum_ofFn, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_ofNat,
    Int.cast_zero] at hZ
  simpa only [Matrix.transpose_apply, Matrix.map_apply, mul_ite, mul_one, mul_zero] using hZ

def reflUnit (k : Fin 63) : Matrix.GeneralLinearGroup (Fin 7) ℂ :=
  ⟨reflMat k, reflMat k, reflMat_mul_self k, reflMat_mul_self k⟩

def reflGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 7) ℂ) :=
  Subgroup.closure (Set.range reflUnit)

theorem reflGroup_perm_W56 (g : reflGroup) :
    ∃ τ : Equiv.Perm (Fin 28 × Bool), ∀ a : Fin 28 × Bool,
      g.1.1 *ᵥ W56 a = W56 (τ a) := by
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact reflMat_perm_W56 k
  | one =>
    exact ⟨1, fun a => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨τ₁, h₁⟩ := hx
    obtain ⟨τ₂, h₂⟩ := hy
    exact ⟨τ₁ * τ₂, fun a => by
      change (x.1 * y.1) *ᵥ W56 a = _
      rw [← Matrix.mulVec_mulVec, h₂, h₁]
      rfl⟩
  | inv x _ hx =>
    obtain ⟨τ, hτ⟩ := hx
    refine ⟨τ⁻¹, fun a => ?_⟩
    have h1 := hτ (τ⁻¹ a)
    rw [show τ (τ⁻¹ a) = a from τ.apply_symm_apply a] at h1
    have h2 := congrArg (x.inv *ᵥ ·) h1.symm
    change x.inv *ᵥ W56 a = x.inv *ᵥ (x.1 *ᵥ W56 (τ⁻¹ a)) at h2
    rw [Matrix.mulVec_mulVec, x.inv_val, Matrix.one_mulVec] at h2
    exact h2

theorem reflGroup_finite : Finite reflGroup := by
  choose τ hτ using reflGroup_perm_W56
  refine Finite.of_injective τ ?_
  intro g₁ g₂ h
  apply Subtype.ext
  apply Units.ext
  have hC : (cartanCoefficients.map (Int.cast : ℤ → ℂ)) * g₁.1.1ᵀ =
      (cartanCoefficients.map (Int.cast : ℤ → ℂ)) * g₂.1.1ᵀ := by
    ext r j
    have heq : g₁.1.1 *ᵥ W56 (r, false) = g₂.1.1 *ᵥ W56 (r, false) := by
      rw [hτ g₁, hτ g₂, h]
    have hj := congrFun heq j
    simpa only [W56, Bool.false_eq_true, ite_false, one_smul, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, mul_comm] using hj
  have hmul := congrArg ((cartanCoefficients.map (Int.cast : ℤ → ℂ))ᵀ * ·) hC
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cartanCoefficients_gram_C, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at hmul
  have hT : g₁.1.1ᵀ = g₂.1.1ᵀ := smul_right_injective _ (by norm_num : (12 : ℂ) ≠ 0) hmul
  exact Matrix.transpose_injective hT


end
end FormalChemResearch.CoupledCluster.Exterior.Reflection
