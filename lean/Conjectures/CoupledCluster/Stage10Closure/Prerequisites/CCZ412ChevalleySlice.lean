import Mathlib.LinearAlgebra.Eigenspace.Zero
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412TwoPremiseReduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # W(E7) Chevalley slice, Jacobian-divisibility invariant ring, and Zariski density -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open MvPolynomial Matrix
open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates
open W4_CoupledCluster.CCZ412CompleteIntersection W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412KrullTools W4_CoupledCluster.CCZ412AGReduction
open W4_CoupledCluster.CCZ412OrbitDimension W4_CoupledCluster.CCZ412CasimirInvariants
open W4_CoupledCluster.CCZ412TwoPremiseReduction

namespace W4_CoupledCluster.CCZ412ChevalleySlice

noncomputable section

/-! ## Section 1: The 63 positive reflection roots of W(E7) on the Cartan slice -/

private def root63Packed : ℕ → ℕ :=
  lookupTable%[0x92494, 0x924a2, 0x92512, 0x92892, 0x94492, 0xa2492, 0x112492, 0xdb692, 0x5b692, 0xcb692, 0x4b692, 0xd9692, 0x59692, 0xc9692, 0x49692, 0xda4da, 0x5a4da, 0xca4da, 0x4a4da, 0xda45a, 0x5a45a, 0xca45a, 0x4a45a, 0x936da, 0x916da, 0x932da, 0x912da, 0x9365a, 0x9165a, 0x9325a, 0x9125a, 0xd34d3, 0x534d3, 0xd14d3, 0x514d3, 0xd3453, 0x53453, 0xd1453, 0x51453, 0x9a6d3, 0x8a6d3, 0x9a2d3, 0x8a2d3, 0x9a653, 0x8a653, 0x9a253, 0x8a253, 0x9b49b, 0x8b49b, 0x9949b, 0x8949b, 0x9b48b, 0x8b48b, 0x9948b, 0x8948b, 0xd269b, 0x5269b, 0xd229b, 0x5229b, 0xd268b, 0x5268b, 0xd228b, 0x5228b]

private def cartanPacked : ℕ → ℕ :=
  lookupTable%[0x156a, 0x1542, 0x1548, 0x1560, 0x1694, 0x1414, 0x1496, 0x1616, 0x2956, 0x156, 0x954, 0x2154, 0x1111, 0x1991, 0x1919, 0x1199, 0x459, 0x2659, 0x2451, 0x651, 0x2585, 0x505, 0x5a5, 0x2525, 0x1a65, 0x1065, 0x1245, 0x1845]

private def root63Nat (k j : ℕ) : ℤ :=
  (((root63Packed k >>> (3 * j)) % 8 : ℕ) : ℤ) - 2

private def cartanNat (r j : ℕ) : ℤ :=
  (((cartanPacked r >>> (2 * j)) % 4 : ℕ) : ℤ) - 1

def root63 (k : Fin 63) (j : Fin 7) : ℤ := root63Nat k.val j.val

private theorem cartanNat_eq_ok :
    allBelow (fun r => allBelow (fun j =>
      cartanNat r j == cartanCoefficients (Fin.ofNat 28 r) (Fin.ofNat 7 j)) 7) 28 = true := by
  decide +kernel

private theorem cartanNat_eq (r : Fin 28) (j : Fin 7) :
    cartanNat r.val j.val = cartanCoefficients r j := by
  have h := beq_iff_eq.mp (allBelow_iff.mp (allBelow_iff.mp cartanNat_eq_ok r.val r.isLt) j.val j.isLt)
  simpa only [Fin.ofNat, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt j.isLt, Fin.eta] using h

private def dotZ7 (u v : Fin 7 → ℤ) : ℤ :=
  (List.ofFn fun j => u j * v j).sum

private def dotNat7 (u v : ℕ → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6

private theorem dotZ7_eq_dotNat7 (u v : Fin 7 → ℤ) (uf vf : ℕ → ℤ)
    (hu : ∀ j : Fin 7, u j = uf j.val) (hv : ∀ j : Fin 7, v j = vf j.val) :
    dotZ7 u v = dotNat7 uf vf := by
  simp only [dotZ7, dotNat7, List.sum_ofFn, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    hu, hv, Fin.val_zero, Fin.val_succ]
  ring

private theorem dotZ7_cast (u v : Fin 7 → ℤ) :
    ((dotZ7 u v : ℤ) : ℂ) = dotProduct (fun j => (u j : ℂ)) (fun j => (v j : ℂ)) := by
  simp only [dotZ7, List.sum_ofFn, Int.cast_sum, Int.cast_mul, dotProduct]

private theorem root63_norm_sq_ok :
    allBelow (fun k => dotNat7 (root63Nat k) (root63Nat k) == 4) 63 = true := by
  decide +kernel

private theorem root63_norm_sq (k : Fin 63) : dotZ7 (root63 k) (root63 k) = 4 := by
  rw [dotZ7_eq_dotNat7 (root63 k) (root63 k) (root63Nat k.val) (root63Nat k.val)
    (fun _ => rfl) (fun _ => rfl)]
  exact beq_iff_eq.mp (allBelow_iff.mp root63_norm_sq_ok k.val k.isLt)

private def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => anyBelow p n || p n

private theorem anyBelow_iff {p : ℕ → Bool} {n : ℕ} :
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

private theorem root63_nonzero_ok :
    allBelow (fun k => anyBelow (fun j => root63Nat k j != 0) 7) 63 = true := by
  decide +kernel

private theorem root63_nonzero (k : Fin 63) : ∃ j : Fin 7, root63 k j ≠ 0 := by
  obtain ⟨j, hj, hne⟩ := anyBelow_iff.mp (allBelow_iff.mp root63_nonzero_ok k.val k.isLt)
  exact ⟨⟨j, hj⟩, by simpa [root63] using hne⟩

private theorem root63_nonprop_ok :
    allBelow (fun k₁ => allBelow (fun k₂ =>
      k₁ == k₂ || anyBelow (fun i => anyBelow (fun j =>
        root63Nat k₁ i * root63Nat k₂ j != root63Nat k₁ j * root63Nat k₂ i) 7) 7) 63) 63 = true := by
  decide +kernel

private theorem root63_nonprop (k₁ k₂ : Fin 63) (hne : k₁ ≠ k₂) :
    ∃ i j : Fin 7, root63 k₁ i * root63 k₂ j ≠ root63 k₁ j * root63 k₂ i := by
  have h1 := allBelow_iff.mp (allBelow_iff.mp root63_nonprop_ok k₁.val k₁.isLt) k₂.val k₂.isLt
  rw [Bool.or_eq_true] at h1
  have h2 := h1.resolve_left (by intro heq; exact hne (Fin.ext (beq_iff_eq.mp heq)))
  obtain ⟨i, hi, h3⟩ := anyBelow_iff.mp h2
  obtain ⟨j, hj, h4⟩ := anyBelow_iff.mp h3
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, by simpa [root63] using h4⟩

private theorem cartanCoefficients_gram_Z : ∀ a b : Fin 7,
    (List.ofFn fun r : Fin 28 => cartanCoefficients r a * cartanCoefficients r b).sum =
      if a = b then 12 else 0 := by
  decide +kernel

private theorem cartanCoefficients_distinct_ok :
    allBelow (fun r₁ => allBelow (fun r₂ =>
      (r₁ == r₂ || anyBelow (fun j => cartanNat r₁ j != cartanNat r₂ j) 7) &&
      anyBelow (fun j => cartanNat r₁ j != -cartanNat r₂ j) 7) 28) 28 = true := by
  decide +kernel

private theorem cartanCoefficients_distinct :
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

private def root63ReflectTable : ℕ → ℕ :=
  lookupTable%[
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
    0xdb4cb0bac1022243a049c69661479088c2a61aaa00]

private def reflImgIdxNat (k r : ℕ) : ℕ :=
  ((root63ReflectTable k >>> (6 * r)) % 64) >>> 1

private def reflImgSignNat (k r : ℕ) : Bool :=
  ((root63ReflectTable k >>> (6 * r)) % 2) == 1

private theorem root63_reflect_cartan_ok :
    allBelow (fun k => allBelow (fun r =>
      let ip := dotNat7 (cartanNat r) (root63Nat k)
      let r' := reflImgIdxNat k r
      let s := reflImgSignNat k r
      (ip % 2 == 0) && (r' < 28) &&
      allBelow (fun j =>
        cartanNat r j - (ip / 2) * root63Nat k j ==
          if s then -cartanNat r' j else cartanNat r' j) 7) 28) 63 = true := by
  decide +kernel

private theorem root63_reflect_cartan_Z (k : Fin 63) (r : Fin 28) :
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

private theorem reflMat_transpose (k : Fin 63) : (reflMat k)ᵀ = reflMat k := by
  ext i j
  simp only [reflMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]
  ring

private theorem reflMat_mulVec (k : Fin 63) (x : Fin 7 → ℂ) :
    reflMat k *ᵥ x = x - ((1 / 2 : ℂ) * dotProduct (fun j => (root63 k j : ℂ)) x) •
      (fun j => (root63 k j : ℂ)) := by
  rw [reflMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem reflMat_mul_self (k : Fin 63) : reflMat k * reflMat k = 1 := by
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

private theorem reflMat_det (k : Fin 63) : (reflMat k).det = -1 := by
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

private def W56 (a : Fin 28 × Bool) : Fin 7 → ℂ :=
  (if a.2 then (-1 : ℂ) else 1) • (fun j => (cartanCoefficients a.1 j : ℂ))

private theorem W56_injective : Function.Injective W56 := by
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

private theorem reflMat_perm_cartan (k : Fin 63) :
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

private theorem reflMat_perm_W56 (k : Fin 63) :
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

private theorem cartanCoefficients_gram_C :
    (cartanCoefficients.map (Int.cast : ℤ → ℂ))ᵀ * (cartanCoefficients.map (Int.cast : ℤ → ℂ)) =
      (12 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hZ := congrArg (Int.cast : ℤ → ℂ) (cartanCoefficients_gram_Z a b)
  simp only [List.sum_ofFn, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_ofNat,
    Int.cast_zero] at hZ
  simpa only [Matrix.transpose_apply, Matrix.map_apply, mul_ite, mul_one, mul_zero] using hZ

private def reflUnit (k : Fin 63) : Matrix.GeneralLinearGroup (Fin 7) ℂ :=
  ⟨reflMat k, reflMat k, reflMat_mul_self k, reflMat_mul_self k⟩

private def reflGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 7) ℂ) :=
  Subgroup.closure (Set.range reflUnit)

private theorem reflGroup_perm_W56 (g : reflGroup) :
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

private theorem reflGroup_finite : Finite reflGroup := by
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

/-! ## Section 2: Direct Jacobian-divisibility + Cramer + Euler proof of R^G = ℂ[q_0..q_6] -/

def actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) : Poly 7 →ₐ[ℂ] Poly 7 :=
  aeval fun i => ∑ j, C (A i j) * X j

private theorem actPoly_eval (A : Matrix (Fin 7) (Fin 7) ℂ) (c : Fin 7 → ℂ) (f : Poly 7) :
    aeval c (actPoly A f) = aeval (A *ᵥ c) f := by
  rw [actPoly, eval_comp]
  rw [show polyMap (fun i => ∑ j, C (A i j) * X j) c = A *ᵥ c from by
    funext i
    simp [polyMap, Matrix.mulVec, dotProduct]]

private theorem actPoly_mul (A B : Matrix (Fin 7) (Fin 7) ℂ) (f : Poly 7) :
    actPoly (A * B) f = actPoly B (actPoly A f) := by
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, actPoly_eval, Matrix.mulVec_mulVec]

private theorem actPoly_one (f : Poly 7) : actPoly 1 f = f := by
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, actPoly_eval, Matrix.one_mulVec]

def IsGInvariant (f : Poly 7) : Prop :=
  ∀ k : Fin 63, actPoly (reflMat k) f = f

private theorem weight_one_eq_sum (s : Fin 7 →₀ ℕ) :
    Finsupp.weight 1 s = s.sum fun _ k => k := by
  simp [Finsupp.weight_apply]

private theorem homogeneousComponent_of_isHomogeneous {f : Poly 7} {m n : ℕ}
    (hf : f.IsHomogeneous m) :
    homogeneousComponent n f = if n = m then f else 0 := by
  ext d
  rw [coeff_homogeneousComponent]
  have hdw : d.degree = Finsupp.weight 1 d := by
    rw [Finsupp.degree, weight_one_eq_sum]
    rfl
  by_cases hnm : n = m
  · subst hnm
    simp only [ite_true]
    by_cases hcoeff : f.coeff d = 0
    · simp [hcoeff]
    · have hdeg : d.degree = n := hdw.trans (hf hcoeff)
      simp [hdeg]
  · simp only [hnm, ite_false]
    change (if d.degree = n then f.coeff d else 0) = 0
    by_cases hdeg : d.degree = n
    · rw [ite_eq_left hdeg]
      by_contra hne
      have hm : d.degree = m := hdw.trans (hf hne)
      exact hnm (hdeg.symm.trans hm)
    · rw [ite_eq_right hdeg]

private theorem actPoly_isHomogeneous (A : Matrix (Fin 7) (Fin 7) ℂ) {f : Poly 7} {d : ℕ}
    (hf : f.IsHomogeneous d) : (actPoly A f).IsHomogeneous d := by
  have hlin (i : Fin 7) : (∑ j : Fin 7, C (A i j) * X j : Poly 7).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    simpa only [zero_add] using (isHomogeneous_C (Fin 7) (A i j)).mul (isHomogeneous_X ℂ j)
  rw [actPoly, aeval_eq_eval₂Hom]
  have hsum : f = ∑ s ∈ f.support, monomial s (f.coeff s) := f.as_sum
  rw [hsum, map_sum]
  apply IsHomogeneous.sum
  intro s hs
  rw [eval₂Hom_monomial]
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have h1 := hf (mem_support_iff.mp hs)
    rw [weight_one_eq_sum] at h1
    exact h1
  have hprod : (∏ i ∈ s.support, (∑ j : Fin 7, C (A i j) * X j : Poly 7) ^ s i).IsHomogeneous
      (∑ i ∈ s.support, s i) :=
    IsHomogeneous.prod s.support
      (fun i => (∑ j : Fin 7, C (A i j) * X j : Poly 7) ^ s i) (fun i => s i)
      (fun i _ => by simpa only [one_mul] using (hlin i).pow (s i))
  rw [hdeg] at hprod
  change IsHomogeneous (C (f.coeff s) * s.prod fun i k => (∑ j, C (A i j) * X j) ^ k) d
  simpa only [Finsupp.prod, zero_add] using (isHomogeneous_C (Fin 7) (f.coeff s)).mul hprod

private theorem homogeneousComponent_actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) (d : ℕ) (f : Poly 7) :
    homogeneousComponent d (actPoly A f) = actPoly A (homogeneousComponent d f) := by
  have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f :=
    (sum_homogeneousComponent f).symm
  conv_lhs => rw [hsum, map_sum, map_sum]
  by_cases hd : d < f.totalDegree + 1
  · rw [Finset.sum_eq_single d]
    · simpa using homogeneousComponent_of_isHomogeneous (n := d)
        (actPoly_isHomogeneous A (homogeneousComponent_isHomogeneous d f))
    · intro i _ hid
      simpa [Ne.symm hid] using homogeneousComponent_of_isHomogeneous (n := d)
        (actPoly_isHomogeneous A (homogeneousComponent_isHomogeneous i f))
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hd))
  · have hz : homogeneousComponent d f = 0 := homogeneousComponent_eq_zero d f (by omega)
    rw [hz, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hid : d ≠ i := by have := Finset.mem_range.mp hi; omega
    simpa [hid] using homogeneousComponent_of_isHomogeneous (n := d)
      (actPoly_isHomogeneous A (homogeneousComponent_isHomogeneous i f))

private theorem isGInvariant_homogeneousComponent (f : Poly 7) (hf : IsGInvariant f) (d : ℕ) :
    IsGInvariant (homogeneousComponent d f) := by
  intro k
  rw [← homogeneousComponent_actPoly, hf k]

private theorem pderiv_actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) (j : Fin 7) (f : Poly 7) :
    pderiv j (actPoly A f) = ∑ m, actPoly A (pderiv m f) * C (A m j) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [actPoly]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : pderiv j (actPoly A (X i)) = C (A i j) := by
      simp [actPoly, pderiv_X, Pi.single_apply]
    rw [map_mul, pderiv_mul, hp, hX]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ m, actPoly A (pderiv m p) * C (A m j)) * actPoly A (X i) =
        ∑ m, actPoly A (pderiv m p) * actPoly A (X i) * C (A m j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h2 : actPoly A p * C (A i j) =
        ∑ m, actPoly A p * actPoly A (pderiv m (X i)) * C (A m j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm
        rw [pderiv_X_of_ne hm.symm, map_zero, mul_zero, zero_mul]
      · simp
    rw [h1, h2, add_comm]

def jacMat (h : Fin 7 → Poly 7) : Matrix (Fin 7) (Fin 7) (Poly 7) :=
  Matrix.of fun i j => pderiv j (h i)

private theorem jacMat_actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) (h : Fin 7 → Poly 7) :
    (jacMat (fun i => actPoly A (h i))).det = actPoly A (jacMat h).det * C A.det := by
  have hM : jacMat (fun i => actPoly A (h i)) =
      (jacMat h).map (actPoly A) * A.map C := by
    ext i j
    simp only [jacMat, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, pderiv_actPoly]
  rw [hM, Matrix.det_mul]
  congr 1
  · exact ((actPoly A).map_det (jacMat h)).symm
  · exact (C.map_det A).symm

private theorem jacMat_det_anti_invariant (h : Fin 7 → Poly 7) (hh : ∀ i, IsGInvariant (h i))
    (k : Fin 63) : actPoly (reflMat k) (jacMat h).det = -(jacMat h).det := by
  have hfix : (fun i => actPoly (reflMat k) (h i)) = h := by
    funext i
    exact hh i k
  have he := jacMat_actPoly (reflMat k) h
  rw [hfix, reflMat_det] at he
  generalize (jacMat h).det = d at he ⊢
  rw [map_neg, map_one, mul_neg, mul_one] at he
  exact neg_eq_iff_eq_neg.mp he.symm

def rootForm (k : Fin 63) : Poly 7 :=
  ∑ j : Fin 7, C (root63 k j : ℂ) * X j

private theorem rootForm_eval (k : Fin 63) (c : Fin 7 → ℂ) :
    aeval c (rootForm k) = dotProduct (fun j => (root63 k j : ℂ)) c := by
  simp [rootForm, dotProduct]

private theorem rootForm_isHomogeneous (k : Fin 63) : (rootForm k).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C (Fin 7) (root63 k j : ℂ)).mul (isHomogeneous_X ℂ j)

private theorem X_dvd_of_aeval_zero (j₀ : Fin 7) (G : Poly 7)
    (hG : aeval (fun j => if j = j₀ then (0 : Poly 7) else X j) G = 0) :
    X j₀ ∣ G := by
  let e₀ : Poly 7 →ₐ[ℂ] Poly 7 := aeval fun j => if j = j₀ then 0 else X j
  have hterm (d : Fin 7 →₀ ℕ) (c : ℂ) :
      e₀ (monomial d c) = if d j₀ = 0 then monomial d c else 0 := by
    rw [aeval_monomial]
    by_cases hd : d j₀ = 0
    · rw [ite_eq_left hd]
      have hprod : (d.prod fun j k => (if j = j₀ then (0 : Poly 7) else X j) ^ k) =
          monomial d 1 := by
        rw [monomial_eq, map_one, one_mul]
        apply Finsupp.prod_congr
        intro j hj
        have hne : j ≠ j₀ := by
          intro he; subst he; exact Finsupp.mem_support_iff.mp hj hd
        rw [ite_eq_right hne]
      rw [hprod]
      change C c * monomial d 1 = monomial d c
      rw [C_mul_monomial, mul_one]
    · rw [ite_eq_right hd]
      have hmem : j₀ ∈ d.support := Finsupp.mem_support_iff.mpr hd
      have h0 : (d.prod fun j k => (if j = j₀ then (0 : Poly 7) else X j) ^ k) = 0 := by
        apply Finset.prod_eq_zero hmem
        simp [zero_pow hd]
      rw [h0, mul_zero]
  have hcoeff (d : Fin 7 →₀ ℕ) (hd : d j₀ = 0) : G.coeff d = 0 := by
    have he := congrArg (fun p : Poly 7 => p.coeff d) hG
    conv_lhs at he => rw [G.as_sum, map_sum]
    change (∑ s ∈ G.support, e₀ (monomial s (G.coeff s))).coeff d = 0 at he
    simp_rw [hterm, coeff_sum] at he
    rw [Finset.sum_eq_single d] at he
    · by_cases hmem : d ∈ G.support
      · simpa [hd, coeff_monomial] using he
      · exact notMem_support_iff.mp hmem
    · intro s _ hsd
      split_ifs with hs
      · rw [coeff_monomial, ite_eq_right hsd]
      · simp
    · intro hnot
      rw [notMem_support_iff.mp hnot]
      simp
  refine ⟨∑ d ∈ G.support, monomial (d - Finsupp.single j₀ 1) (G.coeff d), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [G.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hpos : 1 ≤ d j₀ := by
    by_contra hlt
    have h0 : d j₀ = 0 := by omega
    exact mem_support_iff.mp hd (hcoeff d h0)
  rw [X, monomial_mul_monomial, one_mul]
  have hadd : Finsupp.single j₀ 1 + (d - Finsupp.single j₀ 1) = d := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp; omega
    · simp [hj]
  rw [hadd]

private theorem exists_rootForm_equiv (k : Fin 63) :
    ∃ (j₀ : Fin 7) (ψ : Poly 7 ≃ₐ[ℂ] Poly 7), ψ (X j₀) = rootForm k ∧
      ∀ y : Fin 7 → ℂ, aeval y (ψ.symm (rootForm k)) = y j₀ := by
  obtain ⟨j₀, hj₀⟩ := root63_nonzero k
  let a : ℂ := (root63 k j₀ : ℂ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr hj₀
  let ψHom : Poly 7 →ₐ[ℂ] Poly 7 := aeval fun j => if j = j₀ then rootForm k else X j
  let φHom : Poly 7 →ₐ[ℂ] Poly 7 := aeval fun j =>
    if j = j₀ then C a⁻¹ * (X j₀ - ∑ i ∈ Finset.univ.erase j₀, C (root63 k i : ℂ) * X i)
    else X j
  have hsplit : rootForm k = C a * X j₀ + ∑ i ∈ Finset.univ.erase j₀, C (root63 k i : ℂ) * X i := by
    rw [rootForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hψC (c : ℂ) : ψHom (C c) = C c := aeval_C _ c
  have hφC (c : ℂ) : φHom (C c) = C c := aeval_C _ c
  have hψφ : ψHom.comp φHom = AlgHom.id ℂ (Poly 7) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φHom, aeval_X]
    by_cases hj : j = j₀
    · subst hj
      simp only [ite_true, map_mul, map_sub, map_sum, hψC]
      have herase : ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * ψHom (X i) =
          ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * X i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [ψHom, hne]
      rw [herase, show ψHom (X j) = rootForm k by simp [ψHom], hsplit, add_sub_cancel_right,
        ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
    · simp [ψHom, hj]
  have hφψ : φHom.comp ψHom = AlgHom.id ℂ (Poly 7) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψHom, aeval_X]
    by_cases hj : j = j₀
    · subst hj
      simp only [ite_true, hsplit, map_add, map_mul, map_sum, hφC]
      have herase : ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * φHom (X i) =
          ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * X i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [φHom, hne]
      rw [herase, show φHom (X j) = C a⁻¹ * (X j - ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * X i)
        by simp [φHom], ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
    · simp [φHom, hj]
  let ψ := AlgEquiv.ofAlgHom ψHom φHom hψφ hφψ
  have hψX : ψ (X j₀) = rootForm k := by simp [ψ, ψHom]
  refine ⟨j₀, ψ, hψX, fun y => ?_⟩
  have h1 : ψ.symm (rootForm k) = X j₀ := by
    apply ψ.injective
    rw [AlgEquiv.apply_symm_apply, hψX]
  rw [h1, aeval_X]

private theorem rootForm_dvd_of_anti_invariant (k : Fin 63) (F : Poly 7)
    (hF : actPoly (reflMat k) F = -F) : rootForm k ∣ F := by
  obtain ⟨j₀, ψ, hψX, hψinv⟩ := exists_rootForm_equiv k
  let G := ψ.symm F
  have hG : aeval (fun j => if j = j₀ then (0 : Poly 7) else X j) G = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [← aeval_eq_eval, eval_comp, map_zero]
    let y' : Fin 7 → ℂ := polyMap (fun j => if j = j₀ then (0 : Poly 7) else X j) y
    have hy' : y' j₀ = 0 := by simp [y', polyMap]
    let c : Fin 7 → ℂ := fun j => aeval y' (ψ.symm (X j))
    have hc_eval (p : Poly 7) : aeval y' (ψ.symm p) = aeval c p := by
      have hcomp : (aeval (R := ℂ) y').comp ψ.symm.toAlgHom = aeval c := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [c]
      exact AlgHom.congr_fun hcomp p
    have hL : dotProduct (fun j => (root63 k j : ℂ)) c = 0 := by
      rw [← rootForm_eval, ← hc_eval, hψinv, hy']
    have hfix : reflMat k *ᵥ c = c := by
      rw [reflMat_mulVec, hL, mul_zero, zero_smul, sub_zero]
    have hFc : aeval c F = 0 := by
      have h1 : aeval c F = -aeval c F := by
        calc aeval c F = aeval (reflMat k *ᵥ c) F := by rw [hfix]
          _ = aeval c (actPoly (reflMat k) F) := (actPoly_eval _ _ _).symm
          _ = aeval c (-F) := by rw [hF]
          _ = -aeval c F := map_neg _ _
      exact (mul_eq_zero.mp (show (2 : ℂ) * aeval c F = 0 by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h1)).resolve_left (by norm_num)
    exact (hc_eval F).trans hFc
  obtain ⟨Q, hQ⟩ := X_dvd_of_aeval_zero j₀ G hG
  refine ⟨ψ Q, ?_⟩
  have h1 := congrArg ψ hQ
  rw [map_mul, hψX, AlgEquiv.apply_symm_apply] at h1
  exact h1

private theorem prime_X_poly7 (j₀ : Fin 7) : Prime (X j₀ : Poly 7) := by
  let e₀ : Poly 7 →ₐ[ℂ] Poly 7 := aeval fun j => if j = j₀ then 0 else X j
  have hdvd (f : Poly 7) : X j₀ ∣ f ↔ e₀ f = 0 := by
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul, show e₀ (X j₀) = 0 by simp [e₀], zero_mul]
    · exact X_dvd_of_aeval_zero j₀ f
  refine ⟨X_ne_zero j₀, ?_, fun a b hab => ?_⟩
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have h0 := congrArg e₀ hg
    rw [map_mul, show e₀ (X j₀) = 0 by simp [e₀], zero_mul, map_one] at h0
    exact zero_ne_one h0
  · rw [hdvd, map_mul, mul_eq_zero] at hab
    exact hab.imp (hdvd a).mpr (hdvd b).mpr

private theorem rootForm_prime (k : Fin 63) : Prime (rootForm k) := by
  obtain ⟨j₀, ψ, hψX, _⟩ := exists_rootForm_equiv k
  have hp := prime_X_poly7 j₀
  rw [← hψX]
  refine ⟨by rw [ne_eq, map_eq_zero_iff ψ ψ.injective]; exact hp.ne_zero, ?_, fun a b hab => ?_⟩
  · intro hu
    apply hp.not_isUnit
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine isUnit_iff_exists_inv.mpr ⟨ψ.symm v, ?_⟩
    have h1 := congrArg ψ.symm hv
    rw [map_mul, AlgEquiv.symm_apply_apply, map_one] at h1
    exact h1
  · obtain ⟨c, hc⟩ := hab
    have h1 : X j₀ ∣ ψ.symm a * ψ.symm b := ⟨ψ.symm c, by
      have h2 := congrArg ψ.symm hc
      rw [map_mul, map_mul, AlgEquiv.symm_apply_apply] at h2
      exact h2⟩
    rcases hp.dvd_or_dvd h1 with ⟨d, hd⟩ | ⟨d, hd⟩
    · left; refine ⟨ψ d, ?_⟩
      have := congrArg ψ hd
      simpa [map_mul, AlgEquiv.apply_symm_apply] using this
    · right; refine ⟨ψ d, ?_⟩
      have := congrArg ψ hd
      simpa [map_mul, AlgEquiv.apply_symm_apply] using this

private theorem homogeneousComponent_mul_of_isHomogeneous {p q : Poly 7} {d₁ : ℕ}
    (hp : p.IsHomogeneous d₁) (k : ℕ) :
    homogeneousComponent (d₁ + k) (p * q) = p * homogeneousComponent k q := by
  have hq : q = ∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q :=
    (sum_homogeneousComponent q).symm
  conv_lhs => rw [hq, Finset.mul_sum, map_sum]
  by_cases hk : k < q.totalDegree + 1
  · rw [Finset.sum_eq_single k]
    · simpa using homogeneousComponent_of_isHomogeneous (n := d₁ + k)
        (hp.mul (homogeneousComponent_isHomogeneous k q))
    · intro i _ hik
      have hne : k ≠ i := Ne.symm hik
      simpa [hne] using homogeneousComponent_of_isHomogeneous (n := d₁ + k)
        (hp.mul (homogeneousComponent_isHomogeneous i q))
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
  · have hzk : homogeneousComponent k q = 0 := homogeneousComponent_eq_zero k q (by omega)
    rw [hzk, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
    simpa [hne] using homogeneousComponent_of_isHomogeneous (n := d₁ + k)
      (hp.mul (homogeneousComponent_isHomogeneous i q))

private theorem isHomogeneous_of_mul_isHomogeneous {p q : Poly 7} {d₁ d₂ : ℕ}
    (hp : p.IsHomogeneous d₁) (hp0 : p ≠ 0) (hpq : (p * q).IsHomogeneous d₂) :
    (d₂ < d₁ → q = 0) ∧ (d₁ ≤ d₂ → q.IsHomogeneous (d₂ - d₁)) := by
  have hkill : ∀ k : ℕ, d₁ + k ≠ d₂ → homogeneousComponent k q = 0 := by
    intro k hk
    have h1 := homogeneousComponent_mul_of_isHomogeneous (q := q) hp k
    have h2 : homogeneousComponent (d₁ + k) (p * q) = 0 := by
      simpa [hk] using homogeneousComponent_of_isHomogeneous (n := d₁ + k) hpq
    rw [h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hp0
  constructor
  · intro hlt
    rw [← sum_homogeneousComponent q]
    apply Finset.sum_eq_zero
    intro k _
    exact hkill k (by omega)
  · intro hle
    have hq : q = homogeneousComponent (d₂ - d₁) q := by
      conv_lhs => rw [← sum_homogeneousComponent q]
      by_cases hmem : d₂ - d₁ < q.totalDegree + 1
      · rw [Finset.sum_eq_single (d₂ - d₁)]
        · intro k _ hk; exact hkill k (by omega)
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hmem))
      · rw [homogeneousComponent_eq_zero (d₂ - d₁) q (by omega)]
        apply Finset.sum_eq_zero
        intro k hk
        have := Finset.mem_range.mp hk
        exact hkill k (by omega)
    rw [hq]
    exact homogeneousComponent_isHomogeneous (d₂ - d₁) q

private theorem eq_C_of_isHomogeneous_zero {p : Poly 7} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  ext d
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_contra hne
    have hdeg := hp hne
    rw [weight_one_eq_sum] at hdeg
    have h0 : ∀ i, d i = 0 := by
      intro i
      by_contra hi
      have hpos : 0 < d.sum fun _ k => k :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
      omega
    exact hd (Finsupp.ext h0)

private theorem rootForm_not_associated {k₁ k₂ : Fin 63} (h : k₁ ≠ k₂) :
    ¬ Associated (rootForm k₁) (rootForm k₂) := by
  rintro ⟨u, hu⟩
  have h1 := (isHomogeneous_of_mul_isHomogeneous (rootForm_isHomogeneous k₁)
    (rootForm_prime k₁).ne_zero (hu ▸ rootForm_isHomogeneous k₂)).2 le_rfl
  simp only [Nat.sub_self] at h1
  have huC : (u : Poly 7) = C ((u : Poly 7).coeff 0) := eq_C_of_isHomogeneous_zero h1
  let c : ℂ := (u : Poly 7).coeff 0
  have hcoord (j : Fin 7) : (root63 k₁ j : ℂ) * c = (root63 k₂ j : ℂ) := by
    have he := congrArg (fun p : Poly 7 => p.coeff (Finsupp.single j 1)) hu
    rw [huC, rootForm, rootForm, Finset.sum_mul] at he
    have hcoeff (k : Fin 63) : (∑ i : Fin 7, C (root63 k i : ℂ) * X i).coeff (Finsupp.single j 1) =
        (root63 k j : ℂ) := by
      rw [coeff_sum, Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X]
        simp
      · intro i _ hij
        rw [coeff_C_mul, coeff_X, ite_eq_right (by
          intro heq
          have := congrArg (fun f : Fin 7 →₀ ℕ => f i) heq
          simp [hij] at this), mul_zero]
      · simp
    have hmul : (∑ i : Fin 7, C (root63 k₁ i : ℂ) * X i * C c).coeff (Finsupp.single j 1) =
        (root63 k₁ j : ℂ) * c := by
      rw [coeff_sum, Finset.sum_eq_single j]
      · rw [mul_comm _ (C c), ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X]
        simp [mul_comm]
      · intro i _ hij
        rw [mul_comm _ (C c), ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X, ite_eq_right (by
          intro heq
          have := congrArg (fun f : Fin 7 →₀ ℕ => f i) heq
          simp [hij] at this), mul_zero]
      · simp
    rwa [hmul, hcoeff] at he
  obtain ⟨i, j, hij⟩ := root63_nonprop k₁ k₂ h
  apply hij
  apply Int.cast_injective (α := ℂ)
  push_cast
  calc (root63 k₁ i : ℂ) * (root63 k₂ j : ℂ)
      = (root63 k₁ i : ℂ) * ((root63 k₁ j : ℂ) * c) := by rw [hcoord j]
    _ = (root63 k₁ j : ℂ) * ((root63 k₁ i : ℂ) * c) := by ring
    _ = (root63 k₁ j : ℂ) * (root63 k₂ i : ℂ) := by rw [hcoord i]

private theorem prod_rootForm_dvd_of_forall_dvd (F : Poly 7)
    (hF : ∀ k : Fin 63, rootForm k ∣ F) :
    (∏ k : Fin 63, rootForm k) ∣ F := by
  suffices ∀ s : Finset (Fin 63), (∏ k ∈ s, rootForm k) ∣ F from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks]
    obtain ⟨H, hH⟩ := ih
    have hk : rootForm k ∣ (∏ i ∈ s, rootForm i) * H := hH ▸ hF k
    rcases (rootForm_prime k).dvd_or_dvd hk with hprod | hdiv
    · rw [(rootForm_prime k).dvd_finsetProd_iff] at hprod
      obtain ⟨i, hi, hki⟩ := hprod
      have hne : k ≠ i := fun he => hks (he ▸ hi)
      have hassoc : Associated (rootForm k) (rootForm i) := by
        obtain ⟨d, hd⟩ := hki
        have hirr := (rootForm_prime i).irreducible
        rcases hirr.isUnit_or_isUnit hd with hu | hu
        · exact False.elim ((rootForm_prime k).not_isUnit hu)
        · exact ⟨hu.unit, hd.symm⟩
      exact False.elim (rootForm_not_associated hne hassoc)
    · obtain ⟨G, rfl⟩ := hdiv
      exact ⟨G, by rw [hH]; ring⟩

def qPoly (i : Fin 7) : Poly 7 :=
  aeval (cartanEmbed (X : Fin 7 → Poly 7)) (z412CasimirPoly i)

private def formPoly (r : Fin 28) : Poly 7 :=
  ∑ j : Fin 7, C (cartanCoefficients r j : ℂ) * X j

private theorem formPoly_eval (c : Fin 7 → ℂ) (r : Fin 28) :
    aeval c (formPoly r) = cartanForms c r := by
  simp [formPoly, cartanForms, Matrix.mulVec, dotProduct, aeval_eq_eval]

private theorem formPoly_isHomogeneous (r : Fin 28) : (formPoly r).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C (Fin 7) (cartanCoefficients r j : ℂ)).mul
    (isHomogeneous_X ℂ j)

private theorem qPoly_eval (c : Fin 7 → ℂ) (i : Fin 7) :
    aeval c (qPoly i) = aeval (cartanEmbed c) (z412CasimirPoly i) := by
  have hc : polyMap (cartanEmbed (X : Fin 7 → Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  rw [qPoly, eval_comp, hc]

private theorem qPoly_eq_sum_pow (i : Fin 7) :
    qPoly i = ∑ r : Fin 28, (formPoly r) ^ (2 * z412CasimirDegrees i) := by
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, qPoly_eval, z412CasimirPoly_cartan, map_sum, map_pow, formPoly_eval]

private theorem qPoly_isHomogeneous (i : Fin 7) :
    (qPoly i).IsHomogeneous (2 * z412CasimirDegrees i) := by
  rw [qPoly_eq_sum_pow]
  apply IsHomogeneous.sum
  intro r _
  simpa only [one_mul] using (formPoly_isHomogeneous r).pow (2 * z412CasimirDegrees i)

private theorem actPoly_formPoly_sq (k : Fin 63) :
    ∃ σ : Equiv.Perm (Fin 28), ∀ r : Fin 28,
      actPoly (reflMat k) ((formPoly r) ^ 2) = (formPoly (σ r)) ^ 2 := by
  obtain ⟨σ, sgn, hσ⟩ := reflMat_perm_cartan k
  refine ⟨σ, fun r => ?_⟩
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, actPoly_eval, map_pow, formPoly_eval]
  have hf : cartanForms (reflMat k *ᵥ c) r =
      (if sgn r then (-1 : ℂ) else 1) * cartanForms c (σ r) := by
    change dotProduct (fun j => (cartanCoefficients r j : ℂ)) (reflMat k *ᵥ c) = _
    have h1 : dotProduct (fun j => (cartanCoefficients r j : ℂ)) (reflMat k *ᵥ c) =
        dotProduct (reflMat k *ᵥ (fun j => (cartanCoefficients r j : ℂ))) c := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, reflMat_transpose]
    rw [h1, hσ r, smul_dotProduct, smul_eq_mul]
    rfl
  rw [hf, mul_pow]
  cases sgn r <;> simp

private theorem qPoly_isGInvariant (i : Fin 7) : IsGInvariant (qPoly i) := by
  intro k
  obtain ⟨σ, hσ⟩ := actPoly_formPoly_sq k
  rw [qPoly_eq_sum_pow, map_sum]
  have hterm (r : Fin 28) :
      actPoly (reflMat k) (formPoly r ^ (2 * z412CasimirDegrees i)) =
        formPoly (σ r) ^ (2 * z412CasimirDegrees i) := by
    rw [pow_mul, map_pow, hσ r, ← pow_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

private theorem pderiv_isHomogeneous {f : Poly 7} {d : ℕ} (hf : f.IsHomogeneous d) (j : Fin 7) :
    (pderiv j f).IsHomogeneous (d - 1) := by
  intro s hs
  rw [coeff_pderiv] at hs
  have hne : f.coeff (s + Finsupp.single j 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact hs rfl
  have hdeg := hf hne
  rw [weight_one_eq_sum] at hdeg ⊢
  have hadd : ((s + Finsupp.single j 1).sum fun _ k => k) = (s.sum fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  omega

private theorem jacMat_det_isHomogeneous (h : Fin 7 → Poly 7) (deg : Fin 7 → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (deg i)) :
    (jacMat h).det.IsHomogeneous (∑ i : Fin 7, (deg i - 1)) := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have hprod : (∏ i : Fin 7, jacMat h (σ i) i).IsHomogeneous (∑ i : Fin 7, (deg (σ i) - 1)) := by
    apply IsHomogeneous.prod
    intro i _
    exact pderiv_isHomogeneous (hh (σ i)) i
  have hsum : ∑ i : Fin 7, (deg (σ i) - 1) = ∑ i : Fin 7, (deg i - 1) :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hsum] at hprod
  intro d hd
  apply hprod
  intro hz
  apply hd
  rw [coeff_smul, hz, smul_zero]

private theorem casimir_jac_deg_sum :
    ∑ i : Fin 7, (2 * z412CasimirDegrees i - 1) = 63 := by
  decide +kernel

private theorem jacMat_qPoly_det_isHomogeneous :
    (jacMat qPoly).det.IsHomogeneous 63 := by
  rw [← casimir_jac_deg_sum]
  exact jacMat_det_isHomogeneous qPoly (fun i => 2 * z412CasimirDegrees i) qPoly_isHomogeneous

private theorem jacMat_qPoly_det_ne_zero : (jacMat qPoly).det ≠ 0 := by
  have hr : (z412CasimirCartanJacobian cartanWitness).rank = 7 :=
    z412CasimirPoly_cartan_jacobian_rank
  have hu : IsUnit (z412CasimirCartanJacobian cartanWitness) := by
    rw [← linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, ← rank_eq_finrank_span_row, Fintype.card_fin]
    exact hr.symm
  have hmap : (jacMat qPoly).map (aeval cartanWitness) = z412CasimirCartanJacobian cartanWitness := by
    ext i j; rfl
  intro h0
  apply ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [← hmap]
  exact ((aeval cartanWitness).map_det (jacMat qPoly)).symm.trans (by rw [h0, map_zero])

private theorem prod_rootForm_isHomogeneous :
    (∏ k : Fin 63, rootForm k).IsHomogeneous 63 := by
  simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin 63)) rootForm (fun _ => 1)
    (fun k _ => rootForm_isHomogeneous k)

private theorem jacMat_qPoly_det_eq_mul_prod :
    ∃ c : ℂ, c ≠ 0 ∧ (jacMat qPoly).det = C c * ∏ k : Fin 63, rootForm k := by
  obtain ⟨U, hU⟩ := prod_rootForm_dvd_of_forall_dvd (jacMat qPoly).det (fun k =>
    rootForm_dvd_of_anti_invariant k _ (jacMat_det_anti_invariant qPoly qPoly_isGInvariant k))
  have hP0 : (∏ k : Fin 63, rootForm k) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hU; exact jacMat_qPoly_det_ne_zero hU
  have hU0 : U.IsHomogeneous 0 := by
    have := (isHomogeneous_of_mul_isHomogeneous prod_rootForm_isHomogeneous hP0
      (hU ▸ jacMat_qPoly_det_isHomogeneous)).2 le_rfl
    simpa using this
  have hUC : U = C (U.coeff 0) := eq_C_of_isHomogeneous_zero hU0
  refine ⟨U.coeff 0, ?_, ?_⟩
  · intro hc0
    rw [hUC, hc0, map_zero, mul_zero] at hU
    exact jacMat_qPoly_det_ne_zero hU
  · rw [hU, mul_comm, ← hUC]

private theorem euler_identity {F : Poly 7} {d : ℕ} (hF : F.IsHomogeneous d) :
    ∑ j : Fin 7, X j * pderiv j F = C (d : ℂ) * F := by
  ext s
  rw [coeff_sum, coeff_C_mul]
  have hterm (j : Fin 7) : (X j * pderiv j F).coeff s = (s j : ℂ) * F.coeff s := by
    rw [X, coeff_monomial_mul']
    by_cases hpos : 0 < s j
    · have hle : Finsupp.single j 1 ≤ s := by
        intro i
        by_cases hi : i = j
        · subst hi; simp; omega
        · simp [hi]
      rw [ite_eq_left hle, one_mul, coeff_pderiv]
      have hadd : s - Finsupp.single j 1 + Finsupp.single j 1 = s := by
        ext i
        by_cases hi : i = j
        · subst hi; simp; omega
        · simp [hi]
      have hval : (((s - Finsupp.single j 1 : Fin 7 →₀ ℕ) j : ℕ) : ℂ) + 1 = (s j : ℂ) := by
        have h1 : (s - Finsupp.single j 1 : Fin 7 →₀ ℕ) j + 1 = s j := by simp; omega
        exact_mod_cast h1
      rw [hadd, hval, mul_comm]
    · have hs0 : s j = 0 := by omega
      have hnle : ¬ Finsupp.single j 1 ≤ s := by
        intro hle
        have := hle j
        simp [hs0] at this
      rw [ite_eq_right hnle, hs0, Nat.cast_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hcoeff : F.coeff s = 0
  · simp [hcoeff]
  · have hdeg := hF hcoeff
    rw [weight_one_eq_sum] at hdeg
    have hsum : ∑ j : Fin 7, (s j : ℂ) = (d : ℂ) := by
      rw [← Nat.cast_sum, ← hdeg]
      congr 1
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [hsum]

theorem isGInvariant_mem_adjoin_qPoly (h : Poly 7) (hh : IsGInvariant h) :
    h ∈ Algebra.adjoin ℂ (Set.range qPoly) := by
  have hhom : ∀ m : ℕ, ∀ f : Poly 7, f.IsHomogeneous m → IsGInvariant f →
      f ∈ Algebra.adjoin ℂ (Set.range qPoly) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro f hf hfinv
      by_cases hm : m = 0
      · subst hm
        rw [eq_C_of_isHomogeneous_zero hf]
        exact Subalgebra.algebraMap_mem _ _
      · obtain ⟨lam, hlam, hJeq⟩ := jacMat_qPoly_det_eq_mul_prod
        let J := (jacMat qPoly).det
        have hJ_dvd (i : Fin 7) :
            ∃ g : Poly 7, (jacMat (Function.update qPoly i f)).det = J * g := by
          have hinv : ∀ r : Fin 7, IsGInvariant (Function.update qPoly i f r) := by
            intro r
            by_cases hr : r = i
            · subst hr; simpa using hfinv
            · simpa [hr] using qPoly_isGInvariant r
          obtain ⟨q, hq⟩ := prod_rootForm_dvd_of_forall_dvd _ (fun k =>
            rootForm_dvd_of_anti_invariant k _ (jacMat_det_anti_invariant _ hinv k))
          refine ⟨C lam⁻¹ * q, ?_⟩
          rw [hq]
          change (∏ k : Fin 63, rootForm k) * q = (jacMat qPoly).det * (C lam⁻¹ * q)
          rw [hJeq]
          have hinvlam : C lam * C lam⁻¹ = (1 : Poly 7) := by
            rw [← C_mul, mul_inv_cancel₀ hlam, C_1]
          calc (∏ k : Fin 63, rootForm k) * q
              = (C lam * C lam⁻¹) * (∏ k : Fin 63, rootForm k) * q := by rw [hinvlam, one_mul]
            _ = C lam * (∏ k : Fin 63, rootForm k) * (C lam⁻¹ * q) := by ring
        choose g hg using hJ_dvd
        have hg_inv (i : Fin 7) : IsGInvariant (g i) := by
          intro k
          have hinv : ∀ r : Fin 7, IsGInvariant (Function.update qPoly i f r) := by
            intro r
            by_cases hr : r = i
            · subst hr; simpa using hfinv
            · simpa [hr] using qPoly_isGInvariant r
          have h1 := jacMat_det_anti_invariant (Function.update qPoly i f) hinv k
          have h2 := jacMat_det_anti_invariant qPoly qPoly_isGInvariant k
          rw [hg i, map_mul] at h1
          change actPoly (reflMat k) J * actPoly (reflMat k) (g i) = -(J * g i) at h1
          change actPoly (reflMat k) J = -J at h2
          rw [h2, neg_mul, neg_inj] at h1
          exact mul_left_cancel₀ jacMat_qPoly_det_ne_zero h1
        have hg_mem (i : Fin 7) : g i ∈ Algebra.adjoin ℂ (Set.range qPoly) := by
          let deg_i : Fin 7 → ℕ := Function.update (fun r => 2 * z412CasimirDegrees r) i m
          have hdeg_hom : ∀ r : Fin 7, (Function.update qPoly i f r).IsHomogeneous (deg_i r) := by
            intro r
            by_cases hr : r = i
            · subst hr; simpa [deg_i] using hf
            · simpa [deg_i, hr] using qPoly_isHomogeneous r
          have hdet_hom := jacMat_det_isHomogeneous (Function.update qPoly i f) deg_i hdeg_hom
          rw [hg i] at hdet_hom
          have hsum_deg : ∑ r : Fin 7, (deg_i r - 1) + (2 * z412CasimirDegrees i - 1) =
              63 + (m - 1) := by
            have h1 : ∑ r : Fin 7, (deg_i r - 1) =
                (m - 1) + ∑ r ∈ Finset.univ.erase i, (2 * z412CasimirDegrees r - 1) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              congr 1
              · simp [deg_i]
              · apply Finset.sum_congr rfl
                intro r hr
                simp [deg_i, Finset.ne_of_mem_erase hr]
            have h2 : (2 * z412CasimirDegrees i - 1) +
                ∑ r ∈ Finset.univ.erase i, (2 * z412CasimirDegrees r - 1) = 63 := by
              rw [Finset.add_sum_erase Finset.univ (fun r => 2 * z412CasimirDegrees r - 1)
                (Finset.mem_univ i), casimir_jac_deg_sum]
            omega
          have hdi_ge2 : 2 ≤ 2 * z412CasimirDegrees i := by fin_cases i <;> decide
          have hsplit := isHomogeneous_of_mul_isHomogeneous jacMat_qPoly_det_isHomogeneous
            jacMat_qPoly_det_ne_zero hdet_hom
          by_cases hlt : ∑ r : Fin 7, (deg_i r - 1) < 63
          · rw [hsplit.1 hlt]; exact Subalgebra.zero_mem _
          · have hle : 63 ≤ ∑ r : Fin 7, (deg_i r - 1) := by omega
            have hsub_lt : (∑ r : Fin 7, (deg_i r - 1)) - 63 < m := by omega
            exact ih _ hsub_lt (g i) (hsplit.2 hle) (hg_inv i)
        -- Cramer's rule on N = (jacMat qPoly)ᵀ
        let N := (jacMat qPoly)ᵀ
        let v : Fin 7 → Poly 7 := fun j => pderiv j f
        have hcramer (i : Fin 7) : N.cramer v i = J * g i := by
          rw [Matrix.cramer_apply, ← Matrix.det_transpose]
          have hupd : (N.updateCol i v)ᵀ = jacMat (Function.update qPoly i f) := by
            ext r j
            by_cases hr : r = i
            · subst hr; simp [N, v, jacMat]
            · simp [N, jacMat, hr]
          rw [hupd, hg i]
        have hmulVec : N *ᵥ g = v := by
          have h1 := Matrix.mulVec_cramer N v
          have hNdet : N.det = J := Matrix.det_transpose (jacMat qPoly)
          have h2 : N.cramer v = J • g := funext hcramer
          rw [h2, hNdet, Matrix.mulVec_smul] at h1
          funext j
          exact mul_left_cancel₀ jacMat_qPoly_det_ne_zero (congrFun h1 j)
        -- Euler's identity
        have heuler : C (m : ℂ) * f =
            ∑ i : Fin 7, C ((2 * z412CasimirDegrees i : ℕ) : ℂ) * g i * qPoly i := by
          calc C (m : ℂ) * f
              = ∑ j : Fin 7, X j * pderiv j f := (euler_identity hf).symm
            _ = ∑ j : Fin 7, X j * (∑ i : Fin 7, pderiv j (qPoly i) * g i) := by
                apply Finset.sum_congr rfl
                intro j _
                congr 1
                have hj := congrFun hmulVec j
                simpa [N, v, Matrix.mulVec, dotProduct, jacMat] using hj.symm
            _ = ∑ i : Fin 7, g i * (∑ j : Fin 7, X j * pderiv j (qPoly i)) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro i _
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : Fin 7, C ((2 * z412CasimirDegrees i : ℕ) : ℂ) * g i * qPoly i := by
                apply Finset.sum_congr rfl
                intro i _
                rw [euler_identity (qPoly_isHomogeneous i)]
                ring
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hf_eq : f = C (m : ℂ)⁻¹ *
            ∑ i : Fin 7, C ((2 * z412CasimirDegrees i : ℕ) : ℂ) * g i * qPoly i := by
          rw [← heuler, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hmC, C_1, one_mul]
        rw [hf_eq]
        apply Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        apply Subalgebra.sum_mem
        intro i _
        apply Subalgebra.mul_mem
        · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hg_mem i)
        · exact Algebra.subset_adjoin ⟨i, rfl⟩
  rw [← sum_homogeneousComponent h]
  apply Subalgebra.sum_mem
  intro m _
  exact hhom m _ (homogeneousComponent_isHomogeneous m h) (isGInvariant_homogeneousComponent h hh m)

private theorem isIntegral_adjoin_qPoly :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range qPoly)) (Poly 7) := by
  let A := Algebra.adjoin ℂ (Set.range qPoly)
  let : Fintype reflGroup := @Fintype.ofFinite _ reflGroup_finite
  constructor
  intro f
  let P : Polynomial (Poly 7) :=
    ∏ g : reflGroup, (Polynomial.X - Polynomial.C (actPoly g.1.1 f))
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_sub_C _
  have hPinv (k : Fin 63) : P.map (actPoly (reflMat k)).toRingHom = P := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    let gk : reflGroup := ⟨reflUnit k, Subgroup.subset_closure ⟨k, rfl⟩⟩
    let e : reflGroup ≃ reflGroup := Equiv.mulRight gk
    refine Fintype.prod_equiv e _ _ fun g => ?_
    have hmul : actPoly (reflMat k) (actPoly g.1.1 f) = actPoly (e g).1.1 f :=
      (actPoly_mul g.1.1 (reflMat k) f).symm
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hmul]
  have hPcoeff (n : ℕ) : P.coeff n ∈ A := by
    apply isGInvariant_mem_adjoin_qPoly
    intro k
    have h := congrArg (fun Q => Q.coeff n) (hPinv k)
    simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h
  let PA : Polynomial A := ∑ n ∈ P.support, Polynomial.monomial n ⟨P.coeff n, hPcoeff n⟩
  have hPA_map : PA.map A.val.toRingHom = P := by
    simp only [PA, Polynomial.map_sum, Polynomial.map_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Subalgebra.coe_val]
    exact P.as_sum_support.symm
  have hPA_monic : PA.Monic := by
    rw [Polynomial.Monic]
    apply Subtype.ext
    change (PA.leadingCoeff : Poly 7) = 1
    have hdeg : PA.natDegree = P.natDegree := by
      rw [← hPA_map]
      exact (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective PA).symm
    have hlc : (PA.leadingCoeff : Poly 7) = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg, ← hPA_map, Polynomial.coeff_map]
      rfl
    rw [hlc]
    exact hPmonic
  refine ⟨PA, hPA_monic, ?_⟩
  have heval : Polynomial.eval₂ (algebraMap A (Poly 7)) f PA = Polynomial.eval f P := by
    rw [← hPA_map, Polynomial.eval_map]
    rfl
  rw [heval]
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : reflGroup)) (by
    change f - actPoly (1 : Matrix (Fin 7) (Fin 7) ℂ) f = 0
    rw [actPoly_one, sub_self])

theorem polyMap_qPoly_surjective : Function.Surjective (polyMap qPoly) := by
  intro y
  let A := Algebra.adjoin ℂ (Set.range qPoly)
  let : Algebra.IsIntegral A (Poly 7) := isIntegral_adjoin_qPoly
  have hinj : Function.Injective (aeval (R := ℂ) qPoly : Poly 7 →ₐ[ℂ] Poly 7) :=
    algebraicIndependent_iff_injective_aeval.mp z412CasimirPoly_cartan_algebraicIndependent
  let e : Poly 7 ≃ₐ[ℂ] A :=
    AlgEquiv.ofBijective
      ((aeval (R := ℂ) qPoly).codRestrict A fun p => by
        change aeval qPoly p ∈ Algebra.adjoin ℂ (Set.range qPoly)
        rw [← aeval_range]
        exact ⟨p, rfl⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
        change b ∈ Algebra.adjoin ℂ (Set.range qPoly) at hb
        rw [← aeval_range] at hb
        obtain ⟨a, ha⟩ := hb
        exact ⟨a, Subtype.ext ha⟩⟩
  let My : Ideal (Poly 7) := vanishingIdeal ℂ {y}
  have : My.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨y, rfl⟩
  let mA : Ideal A := Ideal.map e.toRingHom My
  have : mA.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  obtain ⟨P, _, hPprime, hPover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral mA (⊥ : Ideal (Poly 7))
    (by rw [Ideal.under_bot]; exact bot_le)
  let : P.LiesOver mA := ⟨hPover.symm⟩
  have : P.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := A) P (by
    rw [hPover]; infer_instance)
  obtain ⟨c, hc⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp ‹P.IsMaximal›
  refine ⟨c, funext fun i => ?_⟩
  have hXi : X i - C (y i) ∈ My := by
    rw [mem_vanishingIdeal_singleton_iff]
    simp
  have hmemA : qPoly i - C (y i) ∈ A :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  have hqi : (⟨qPoly i - C (y i), hmemA⟩ : A) ∈ mA := by
    have heX : e (X i - C (y i)) = ⟨qPoly i - C (y i), hmemA⟩ := by
      apply Subtype.ext
      change aeval qPoly (X i - C (y i)) = qPoly i - C (y i)
      simp
    rw [← heX]
    exact Ideal.mem_map_of_mem _ hXi
  have hPmem : qPoly i - C (y i) ∈ P := by
    rw [← hPover] at hqi
    exact hqi
  rw [hc, mem_vanishingIdeal_singleton_iff, map_sub, aeval_C, Algebra.algebraMap_self_apply,
    sub_eq_zero] at hPmem
  exact hPmem



/-! ## Section 3: Arbitrary-point sl8ActionMatrix, 70x70 rank witness, and Zariski density -/

private def lo28 (p : Fin 28) : Fin 8 :=
  Fin.ofNat 8 (0xd6c91b6d2491249200000 >>> (3 * p.val))

private def hi28 (p : Fin 28) : Fin 8 :=
  Fin.ofNat 8 (0xff7d7eb3eb1fd635f58d1 >>> (3 * p.val))

private def pairIdx8 (i j : Fin 8) : Fin 28 :=
  Fin.ofNat 28 (i.val * (15 - i.val) / 2 + (j.val - i.val - 1))

private def dPair {R : Type} [CommRing R] (H : Mat8 R) : Matrix (Fin 28) (Fin 28) R :=
  .of fun p q =>
    H (lo28 p) (lo28 q) * (1 : Mat8 R) (hi28 p) (hi28 q) +
    H (hi28 p) (hi28 q) * (1 : Mat8 R) (lo28 p) (lo28 q) -
    H (lo28 p) (hi28 q) * (1 : Mat8 R) (hi28 p) (lo28 q) -
    H (hi28 p) (lo28 q) * (1 : Mat8 R) (lo28 p) (hi28 q)

private def infinitesimal {R : Type} [CommRing R] (H : Mat8 R) (x : Fin 70 → R) (r : Fin 70) : R :=
  epsilon R r.rev * ((dPair H)ᵀ * wedgeMatrix48 x + wedgeMatrix48 x * dPair H)
    (bridgeSlot r.rev 0) (bridgeSlot r.rev 5)

private def basisDir {R : Type} [CommRing R] (a b : Fin 8) : Mat8 R :=
  if a = b then Matrix.single a b 1 - Matrix.single 7 7 1 else Matrix.single a b 1

private def index8 : Fin 8 × Fin 8 ≃ Fin 64 := finProdFinEquiv

/-- General infinitesimal sl_8-action matrix on Lambda^4(C^8) along the 63 traceless basis directions. -/
def sl8ActionMatrix (α : Z412Alpha) : Matrix (Fin 70) (Fin 63) ℂ :=
  .of fun r s =>
    let ab := index8.symm (Fin.castAdd 1 s)
    infinitesimal (-basisDir (R := ℂ) ab.1 ab.2) α r

private def witnessZ : Fin 7 → ℤ := ![1, 3, 10, 31, 107, 353, 1181]

private def witnessAlphaZ (q : Fin 70) : ℤ :=
  (List.ofFn fun j : Fin 7 => witnessZ j * cartanBasis j q).sum

private def witnessAlphaFast (q : ℕ) : ℤ :=
  if q == 0 || q == 69 then 1
  else if q == 9 || q == 60 then 3
  else if q == 14 || q == 55 then 10
  else if q == 20 || q == 49 then 31
  else if q == 23 || q == 46 then 107
  else if q == 27 || q == 42 then 353
  else if q == 28 || q == 41 then 1181
  else 0

private theorem witnessAlphaFast_ok :
    allBelow (fun q => witnessAlphaFast q == witnessAlphaZ (Fin.ofNat 70 q)) 70 = true := by
  decide +kernel

private theorem witnessAlphaFast_eq (q : Fin 70) : witnessAlphaFast q.val = witnessAlphaZ q := by
  have h := beq_iff_eq.mp (allBelow_iff.mp witnessAlphaFast_ok q.val q.isLt)
  simpa only [Fin.ofNat, Nat.mod_eq_of_lt q.isLt, Fin.eta] using h

private theorem witnessAlphaZ_cast (q : Fin 70) :
    (witnessAlphaZ q : ℂ) = cartanEmbed cartanWitness q := by
  have hw (j : Fin 7) : (witnessZ j : ℂ) = cartanWitness j := by
    fin_cases j <;> norm_num [witnessZ, cartanWitness, Matrix.cons_val]
  simp only [witnessAlphaZ, List.sum_ofFn, Int.cast_sum, Int.cast_mul, hw, cartanEmbed,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private def coeffWedgeWitness (p q : Fin 28) : ℤ :=
  let w := wedgeCode p q
  if w = 0 then 0 else if w < 128 then witnessAlphaFast (w - 1) else -witnessAlphaFast (w % 128 - 1)

private theorem coeffWedgeWitness_eq (p q : Fin 28) :
    coeffWedgeWitness p q = wedgeMatrix48 witnessAlphaZ p q := by
  have hbound : allBelow (fun a => allBelow (fun b =>
      let w := wedgeCode (Fin.ofNat 28 a) (Fin.ofNat 28 b)
      w == 0 || (0 < w % 128 && w % 128 ≤ 70)) 28) 28 = true := by decide +kernel
  have hbpq := allBelow_iff.mp (allBelow_iff.mp hbound p.val p.isLt) q.val q.isLt
  simp only [Fin.ofNat, Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt q.isLt, Fin.eta,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbpq
  rw [wedgeMatrix48_eq_bridgeWedge]
  simp only [coeffWedgeWitness, bridgeWedge, Matrix.of_apply, coefficient]
  split_ifs with h0 h1
  · rfl
  · have hlt : wedgeCode p q - 1 < 70 := by
      rcases hbpq with hz | ⟨_, hle⟩
      · exact False.elim (h0 hz)
      · rw [Nat.mod_eq_of_lt h1] at hle; omega
    have hm : wedgeCode p q % 128 = wedgeCode p q := Nat.mod_eq_of_lt h1
    rw [show witnessAlphaFast (wedgeCode p q - 1) =
        witnessAlphaZ ⟨wedgeCode p q - 1, hlt⟩ from witnessAlphaFast_eq ⟨wedgeCode p q - 1, hlt⟩]
    congr 1; ext; simp [Fin.ofNat, hm, Nat.mod_eq_of_lt hlt]
  · have hlt : wedgeCode p q % 128 - 1 < 70 := by
      rcases hbpq with hz | ⟨_, hle⟩
      · exact False.elim (h0 hz)
      · omega
    rw [show witnessAlphaFast (wedgeCode p q % 128 - 1) =
        witnessAlphaZ ⟨wedgeCode p q % 128 - 1, hlt⟩ from
        witnessAlphaFast_eq ⟨wedgeCode p q % 128 - 1, hlt⟩]
    congr 2; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt hlt]

private def dPairColVal (a b : Fin 8) (p : Fin 28) (f : Fin 28 → ℤ) : ℤ :=
  if a = b then
    ((if lo28 p = 7 then 1 else 0) - (if lo28 p = a then 1 else 0) +
     (if hi28 p = 7 then 1 else 0) - (if hi28 p = a then 1 else 0)) * f p
  else if lo28 p = b then
    if a < hi28 p then -f (pairIdx8 a (hi28 p))
    else if hi28 p < a then f (pairIdx8 (hi28 p) a)
    else 0
  else if hi28 p = b then
    if lo28 p < a then -f (pairIdx8 (lo28 p) a)
    else if a < lo28 p then f (pairIdx8 a (lo28 p))
    else 0
  else 0

private theorem lo28_lt_hi28_ok :
    allBelow (fun p => decide (lo28 (Fin.ofNat 28 p) < hi28 (Fin.ofNat 28 p))) 28 = true := by
  decide +kernel

private theorem lo28_lt_hi28 (p : Fin 28) : lo28 p < hi28 p := by
  have h := of_decide_eq_true (allBelow_iff.mp lo28_lt_hi28_ok p.val p.isLt)
  simpa only [Fin.ofNat, Nat.mod_eq_of_lt p.isLt, Fin.eta] using h

private theorem pairIdx8_lo_hi_ok :
    allBelow (fun k =>
      pairIdx8 (lo28 (Fin.ofNat 28 k)) (hi28 (Fin.ofNat 28 k)) == Fin.ofNat 28 k) 28 = true := by
  decide +kernel

private theorem lo_hi_pairIdx8_ok :
    allBelow (fun i => allBelow (fun j =>
      !(decide (i < j)) ||
      (lo28 (pairIdx8 (Fin.ofNat 8 i) (Fin.ofNat 8 j)) == Fin.ofNat 8 i &&
       hi28 (pairIdx8 (Fin.ofNat 8 i) (Fin.ofNat 8 j)) == Fin.ofNat 8 j)) 8) 8 = true := by
  decide +kernel

private theorem lo28_hi28_iff_pairIdx8 (k : Fin 28) (i j : Fin 8) :
    (lo28 k = i ∧ hi28 k = j) ↔ i < j ∧ k = pairIdx8 i j := by
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨lo28_lt_hi28 k, ?_⟩
    have h := beq_iff_eq.mp (allBelow_iff.mp pairIdx8_lo_hi_ok k.val k.isLt)
    have h' : pairIdx8 (lo28 k) (hi28 k) = k := by
      simpa only [Fin.ofNat, Nat.mod_eq_of_lt k.isLt, Fin.eta] using h
    exact h'.symm
  · rintro ⟨hlt, rfl⟩
    have h := allBelow_iff.mp (allBelow_iff.mp lo_hi_pairIdx8_ok i.val i.isLt) j.val j.isLt
    have hlt' : i.val < j.val := hlt
    simp only [hlt', decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Fin.ofNat, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Fin.eta] at h
    exact h

private theorem dPair_diag_entry (d : Fin 8 → ℤ) (k p : Fin 28) :
    dPair (diagonal d) k p = if k = p then d (lo28 p) + d (hi28 p) else 0 := by
  have hlt := lo28_lt_hi28 p
  have hltk := lo28_lt_hi28 k
  have heq_iff : (lo28 k = lo28 p ∧ hi28 k = hi28 p) ↔ k = p := by
    rw [lo28_hi28_iff_pairIdx8]
    have hp : pairIdx8 (lo28 p) (hi28 p) = p :=
      ((lo28_hi28_iff_pairIdx8 p (lo28 p) (hi28 p)).mp ⟨rfl, rfl⟩).2.symm
    simp [hlt, hp]
  have hdiag (u v : Fin 8) : diagonal d u v * (1 : Mat8 ℤ) v u = if u = v then d u else 0 := by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  simp only [dPair, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hkp : k = p
  · subst hkp
    have hne : lo28 k ≠ hi28 k := hlt.ne
    simp [hne, hne.symm]
  · have hnot : ¬(lo28 k = lo28 p ∧ hi28 k = hi28 p) := fun h => hkp (heq_iff.mp h)
    have h1 : (if lo28 k = lo28 p then d (lo28 k) else 0) * (if hi28 k = hi28 p then 1 else 0) = 0 := by
      by_cases ha : lo28 k = lo28 p
      · have hb : hi28 k ≠ hi28 p := fun h => hnot ⟨ha, h⟩
        simp [hb]
      · simp [ha]
    have h2 : (if hi28 k = hi28 p then d (hi28 k) else 0) * (if lo28 k = lo28 p then 1 else 0) = 0 := by
      by_cases ha : lo28 k = lo28 p
      · have hb : hi28 k ≠ hi28 p := fun h => hnot ⟨ha, h⟩
        simp [hb]
      · simp [ha]
    have h3 : (if lo28 k = hi28 p then d (lo28 k) else 0) * (if hi28 k = lo28 p then 1 else 0) = 0 := by
      by_cases ha : lo28 k = hi28 p
      · have hb : hi28 k ≠ lo28 p := by omega
        simp [hb]
      · simp [ha]
    have h4 : (if hi28 k = lo28 p then d (hi28 k) else 0) * (if lo28 k = hi28 p then 1 else 0) = 0 := by
      by_cases ha : lo28 k = hi28 p
      · have hb : hi28 k ≠ lo28 p := by omega
        simp [hb]
      · simp [ha]
    rw [h1, h2, h3, h4, ite_eq_right hkp]
    ring

private theorem dPair_neg_single_entry (a b : Fin 8) (k p : Fin 28) :
    dPair (-Matrix.single a b (1 : ℤ)) k p =
      (if lo28 p = b then
         (if lo28 k = a ∧ hi28 k = hi28 p then -1 else 0) +
         (if lo28 k = hi28 p ∧ hi28 k = a then 1 else 0)
       else if hi28 p = b then
         (if lo28 k = lo28 p ∧ hi28 k = a then -1 else 0) +
         (if lo28 k = a ∧ hi28 k = lo28 p then 1 else 0)
       else 0) := by
  have hlt := lo28_lt_hi28 p
  have hterm (u v w z : Fin 8) :
      (-Matrix.single a b (1 : ℤ)) u v * (1 : Mat8 ℤ) w z =
        if v = b then (if u = a ∧ w = z then -1 else 0) else 0 := by
    simp only [Matrix.neg_apply, Matrix.single_apply, Matrix.one_apply,
      eq_comm (a := a), eq_comm (a := b)]
    by_cases hv : v = b <;> by_cases hu : u = a <;> by_cases hw : w = z <;> simp [hv, hu, hw]
  have hswap (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P ∧ Q then (-1 : ℤ) else 0) = if Q ∧ P then -1 else 0 := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  simp only [dPair, Matrix.of_apply, hterm]
  by_cases hlb : lo28 p = b
  · have hhb : hi28 p ≠ b := by omega
    simp only [hlb, hhb, ite_true, ite_false, add_zero, sub_zero]
    rw [hswap (hi28 k = a) (lo28 k = hi28 p)]
    split_ifs <;> ring
  · by_cases hhb : hi28 p = b
    · simp only [hlb, hhb, ite_true, ite_false, zero_add, sub_zero]
      rw [hswap (hi28 k = a) (lo28 k = lo28 p)]
      split_ifs <;> ring
    · simp [hlb, hhb]

private theorem dPair_sum_eq (a b : Fin 8) (p : Fin 28) (f : Fin 28 → ℤ) :
    (∑ k : Fin 28, dPair (-basisDir (R := ℤ) a b) k p * f k) = dPairColVal a b p f := by
  have hsum_pair (i j : Fin 8) (g : Fin 28 → ℤ) :
      (∑ k : Fin 28, (if lo28 k = i ∧ hi28 k = j then g k else 0)) =
        if i < j then g (pairIdx8 i j) else 0 := by
    simp only [lo28_hi28_iff_pairIdx8, ite_and]
    split <;> simp
  by_cases hab : a = b
  · subst hab
    let d : Fin 8 → ℤ := fun i => (if i = 7 then 1 else 0) - (if i = a then 1 else 0)
    have hmat : -basisDir (R := ℤ) a a = diagonal d := by
      ext i j
      simp only [basisDir, ite_true, neg_sub, Matrix.sub_apply, Matrix.single_apply,
        Matrix.diagonal_apply, d]
      by_cases hij : i = j
      · subst hij; simp [eq_comm]
      · have h1 : ¬(7 = i ∧ 7 = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        have h2 : ¬(a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        simp [hij, h1, h2]
    rw [hmat]
    simp_rw [dPair_diag_entry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [dPairColVal, ite_true, d]
    ring
  · have hmat : -basisDir (R := ℤ) a b = -Matrix.single a b 1 := by
      simp [basisDir, hab]
    rw [hmat]
    simp_rw [dPair_neg_single_entry]
    simp only [dPairColVal, ite_eq_right hab]
    by_cases hlb : lo28 p = b
    · simp only [hlb, ite_true, add_mul, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, hsum_pair]
      rcases lt_trichotomy a (hi28 p) with h | rfl | h
      · simp [h, h.not_gt]
      · simp
      · simp [h, h.not_gt]
    · by_cases hhb : hi28 p = b
      · simp only [hlb, hhb, ite_false, ite_true, add_mul, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, hsum_pair]
        rcases lt_trichotomy (lo28 p) a with h | rfl | h
        · simp [h, h.not_gt]
        · simp
        · simp [h, h.not_gt]
      · simp [hlb, hhb]

private def densityEntry (r s : ℕ) : ℤ :=
  let rf : Fin 70 := Fin.ofNat 70 r
  if s < 63 then
    let a : Fin 8 := Fin.ofNat 8 (s / 8)
    let b : Fin 8 := Fin.ofNat 8 (s % 8)
    let p0 := bridgeSlot rf.rev 0
    let p5 := bridgeSlot rf.rev 5
    epsilon ℤ rf.rev *
      (dPairColVal a b p0 (fun k => coeffWedgeWitness k p5) +
       dPairColVal a b p5 (fun k => coeffWedgeWitness k p0))
  else
    cartanBasis (Fin.ofNat 7 (s - 63)) rf

private def densityMatrixZ : Matrix (Fin 70) (Fin 70) ℤ :=
  .of fun r s => densityEntry r.val s.val

private theorem densityMatrixZ_left_cast (r : Fin 70) (s : Fin 63) :
    (densityMatrixZ r (Fin.castAdd 7 s) : ℂ) =
      sl8ActionMatrix (cartanEmbed cartanWitness) r s := by
  have hab_all : ∀ s : Fin 63,
      index8.symm (Fin.castAdd 1 s) = (Fin.ofNat 8 (s.val / 8), Fin.ofNat 8 (s.val % 8)) := by
    decide +kernel
  have hab := hab_all s
  have hcast_inf (a b : Fin 8) :
      ((infinitesimal (-basisDir (R := ℤ) a b) witnessAlphaZ r : ℤ) : ℂ) =
        infinitesimal (-basisDir (R := ℂ) a b) (cartanEmbed cartanWitness) r := by
    have hB : (-basisDir (R := ℤ) a b).map (Int.cast : ℤ → ℂ) = -basisDir (R := ℂ) a b := by
      ext i j
      simp only [Matrix.map_apply, Matrix.neg_apply, basisDir]
      split_ifs <;> simp [Matrix.single_apply]
    have hdP : (dPair (-basisDir (R := ℤ) a b)).map (Int.cast : ℤ → ℂ) =
        dPair (-basisDir (R := ℂ) a b) := by
      ext p q
      simp only [Matrix.map_apply, dPair, Matrix.of_apply, Int.cast_sub, Int.cast_add,
        Int.cast_mul, ← hB]
      have h1 (u v : Fin 8) : (((1 : Mat8 ℤ) u v : ℤ) : ℂ) = (1 : Mat8 ℂ) u v := by
        by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
      simp only [h1]
    have hW : (wedgeMatrix48 witnessAlphaZ).map (Int.cast : ℤ → ℂ) =
        wedgeMatrix48 (cartanEmbed cartanWitness) := by
      ext p q
      simp only [Matrix.map_apply, wedgeMatrix48, Matrix.of_apply, coefficient]
      split_ifs <;> simp [witnessAlphaZ_cast]
    have heps : (epsilon ℤ r.rev : ℂ) = epsilon ℂ r.rev := by
      unfold epsilon; split <;> simp
    simp only [infinitesimal, Int.cast_mul, heps]
    congr 1
    change (((Int.castRingHom ℂ).mapMatrix
        ((dPair (-basisDir (R := ℤ) a b))ᵀ * wedgeMatrix48 witnessAlphaZ +
         wedgeMatrix48 witnessAlphaZ * dPair (-basisDir (R := ℤ) a b)))
        (bridgeSlot r.rev 0) (bridgeSlot r.rev 5)) = _
    rw [map_add, map_mul, map_mul]
    change (((dPair (-basisDir (R := ℤ) a b))ᵀ.map (Int.cast : ℤ → ℂ)) *
        (wedgeMatrix48 witnessAlphaZ).map (Int.cast : ℤ → ℂ) +
        (wedgeMatrix48 witnessAlphaZ).map (Int.cast : ℤ → ℂ) *
        (dPair (-basisDir (R := ℤ) a b)).map (Int.cast : ℤ → ℂ)) _ _ = _
    rw [Matrix.transpose_map, hdP, hW]
  simp only [sl8ActionMatrix, Matrix.of_apply, hab, ← hcast_inf]
  congr 1
  simp only [densityMatrixZ, Matrix.of_apply, densityEntry, Fin.val_castAdd, s.isLt, ite_true,
    Fin.ofNat, Nat.mod_eq_of_lt r.isLt, Fin.eta, infinitesimal, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  congr 1
  have hsym : ∀ k : Fin 28,
      wedgeMatrix48 witnessAlphaZ (bridgeSlot r.rev 0) k =
        wedgeMatrix48 witnessAlphaZ k (bridgeSlot r.rev 0) := fun k =>
    (congrFun (congrFun (wedge_symmK witnessAlphaZ) (bridgeSlot r.rev 0)) k).symm
  simp_rw [hsym, mul_comm (wedgeMatrix48 witnessAlphaZ _ (bridgeSlot r.rev 0)), dPair_sum_eq,
    coeffWedgeWitness_eq]

private theorem densityMatrixZ_right_cast (r : Fin 70) (k : Fin 7) :
    (densityMatrixZ r (Fin.natAdd 63 k) : ℂ) = (cartanBasis k r : ℂ) := by
  congr 1
  have hge : ¬(63 + k.val < 63) := by omega
  simp only [densityMatrixZ, Matrix.of_apply, densityEntry, Fin.val_natAdd, hge, ite_false,
    Nat.add_sub_cancel_left, Fin.ofNat, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt k.isLt, Fin.eta]

private def densityInverse : ℕ → ℕ :=
  lookupTable%[
    0x223400000000000000000000000000000000000000000000000000000000000000000000000000000000000000257600000000000000000000000000000000000000000000000b3d000000000000000000000000000000000000000000000000000000001e1b00000000000000000000000000129600000000000000000000000000000000000003f9000000044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d3000000231e00000000000000000000000000000000000014810000000000000000000000000008fc000000000000000000000000000000000000000000000000000000001bda000000000000000000000000000000000000000000000001a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e3,
    0x1dfa00000013e90000000000000000000000000000000000001aa00000000000000000000000000026a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e4000000000000000000000000001b4900000000000000000000000000000000000021380000000161000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x7540000001b3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108600000000000000000000000000000000000000000000000179000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3d00000000000000000000000000000000000000000000000e460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002669000000154800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x6080000000000000000000000000016f600000000000000000000000000000000000000000000000000000000252700000000000000000000000000000000000000000000000a21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ecd00000000000000000000000000000000000000000000000658000000000000000000000000000000000000000000000000000000001e6a000000000000000000000000001ea60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x25670000000000000000000000000024b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000265800000020ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a110000000000000000000000000021f10000000000000000000000000000000000000000,
    0x1ffe00000000000000000000000000000000000000000000000a070000000000000000000000000000000000000000000000000000000000000000002487000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001408000000000000000000000000002552000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eaf0000000000000000000000000000000000000000000000000000000000000000000aa000000000000000000000000000000000000000000000001088000000000000000000000000000000,
    0x239000000000000000000000000000bcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af500000000000000000000000000000000000000000000001023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa300000000000000000000000000193e00000000000000000000,
    0x1d5600000000000000000000000000000000000000000000001df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080600000000000000000000000000000000000000000000000000000000000000000011bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de000000000000000000000000000000000000000000000001e860000000000,
    0x16100000021380000000000000000000000000000000000001b490000000000000000000000000005e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026a8000000000000000000000000001aa000000000000000000000000000000000000013e90000001dfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x223400000000000000000000000000000000000000000000000000000000000000000000000000000000000000257600000000000000000000000000000000000000000000000b3d0000000000000000000000000000000000000000000000000000000008fc000000000000000000000000001481000000000000000000000000000000000000231e00000022d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044400000003f90000000000000000000000000000000000001296000000000000000000000000001e1b000000000000000000000000000000000000000000000000000000001bda000000000000000000000000000000000000000000000001a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e3,
    0x102100000000000000000000000000210f00000000000000000000000000000000000000000000000000000000084a000000000000000000000000000000000000000000000020bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000001cf60000000000000000000000000000000000000000000000000000000008710000000000000000000000000008ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xbdb0000001fc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017da000000000000000000000000000000000000000000000018d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000016910000000000000000000000000000000000000000000000259e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011cf00000000ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1d100000000000000000000000000000000000000000000000071900000000000000000000000000000000000000000000000000000000000000000001c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186800000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130f000000000000000000000000000000000000000000000000000000000000000000168f00000000000000000000000000000000000000000000001c77000000000000000000000000000000,
    0x2630000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000006490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f800000009a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000526000000000000000000000000000d060000000000000000000000000000000000000000,
    0x927000000000000000000000000000000000000000000000009c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045a000000000000000000000000000000000000000000000000000000000000000000106300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000891000000000000000000000000000000000000000000000009370000000000,
    0x1b480000000000000000000000000024de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001437000000000000000000000000000000000000000000000010de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd9000000000000000000000000000c7400000000000000000000,
    0x11cf00000000ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d1000000000000000000000000000000000000000000000017da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000259e000000000000000000000000000000000000000000000016910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdb0000001fc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8ad000000000000000000000000000871000000000000000000000000000000000000000000000000000000001cf6000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020bf0000000000000000000000000000000000000000000000084a00000000000000000000000000000000000000000000000000000000210f0000000000000000000000000010210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x22340000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a100000000000000000000000000000000000000000000001bda000000000000000000000000000000000000000000000000000000001e1b000000000000000000000000001296000000000000000000000000000000000000231e00000022d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044400000003f900000000000000000000000000000000000014810000000000000000000000000008fc000000000000000000000000000000000000000000000000000000000b3d000000000000000000000000000000000000000000000025760000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e3,
    0x13e90000001dfa00000000000000000000000000000000000005e4000000000000000000000000001b4900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa00000000000000000000000000026a800000000000000000000000000000000000001610000002138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1639000000000000000000000000001023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa300000000000000000000000000000000000000000000000bcf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af50000000000000000000000000012e000000000000000000000,
    0x16b4000000000000000000000000000000000000000000000011bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de00000000000000000000000000000000000000000000000000000000000000000001df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000806000000000000000000000000000000000000000000000022bd0000000000,
    0x1d750000000000000000000000000020ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000002567000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1100000024b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000002658000000000000000000000000000d1f0000000000000000000000000000000000000000,
    0x2487000000000000000000000000000000000000000000000025520000000000000000000000000000000000000000000000000000000000000000001ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa0000000000000000000000000000a07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001088000000000000000000000000000000000000000000000000000000000000000000140800000000000000000000000000000000000000000000000eaf000000000000000000000000000000,
    0x1ea6000000000000000000000000001e6a00000000000000000000000000000000000000000000000000000000065800000000000000000000000000000000000000000000001ecd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a21000000000000000000000000000000000000000000000025270000000000000000000000000000000000000000000000000000000016f60000000000000000000000000006080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x26690000001548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017900000000000000000000000000000000000000000000001086000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4600000000000000000000000000000000000000000000000f3d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007540000001b3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2138000000016100000000000000000000000000000000000026a8000000000000000000000000001aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b490000000000000000000000000005e40000000000000000000000000000000000001dfa00000013e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x22340000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a100000000000000000000000000000000000000000000001bda0000000000000000000000000000000000000000000000000000000008fc00000000000000000000000000148100000000000000000000000000000000000003f9000000044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d3000000231e0000000000000000000000000000000000001296000000000000000000000000001e1b000000000000000000000000000000000000000000000000000000000b3d000000000000000000000000000000000000000000000025760000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e3,
    0x155a00000000000000000000000000000000000000000000001063000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089100000000000000000000000000000000000000000000000000000000000000000009c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045a00000000000000000000000000000000000000000000001f110000000000,
    0x16f40000000000000000000000000010de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd9000000000000000000000000000000000000000000000024de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001437000000000000000000000000000c2200000000000000000000,
    0x1c5000000000000000000000000000000000000000000000002900000000000000000000000000000000000000000000000000000000000000000001d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168f000000000000000000000000000719000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7700000000000000000000000000000000000000000000000000000000000000000018680000000000000000000000000000000000000000000000130f000000000000000000000000000000,
    0x6490000000000000000000000000009a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000026300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052600000001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d060000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f80000000000000000000000000000bf0000000000000000000000000000000000000000,
    0x526000000000000000000000000000d060000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064900000000bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000002630000000000000000000000000001b00000000000000000000000000000000000000000,
    0x1c770000000000000000000000000000000000000000000000168f000000000000000000000000000000000000000000000000000000000000000000130f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002900000000000000000000000000018680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5000000000000000000000000000000000000000000000000000000000000000000071900000000000000000000000000000000000000000000001d10000000000000000000000000000000,
    0x1437000000000000000000000000000c220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4800000000000000000000000000000000000000000000000c74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f40000000000000000000000000010de00000000000000000000,
    0x1f110000000000000000000000000000000000000000000000045a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000937000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c1000000000000000000000000000000000000000000000000000000000000000000089100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000927000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010630000000000000000000000000000000000000000000000155a0000000000,
    0x4e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000257600000000000000000000000000000000000000000000001bda000000000000000000000000000000000000000000000000000000001e1b00000000000000000000000000148100000000000000000000000000000000000003f900000022d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444000000231e00000000000000000000000000000000000012960000000000000000000000000008fc000000000000000000000000000000000000000000000000000000000b3d000000000000000000000000000000000000000000000001a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000002234,
    0x1aa000000005e40000000000000000000000000000000000001dfa000000000000000000000000002138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e900000000000000000000000000016100000000000000000000000000000000000026a80000001b49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10860000000f3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075400000000000000000000000000000000000000000000002669000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3c0000000000000000000000000000000000000000000000154800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001790000000e4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2527000000000000000000000000001ecd00000000000000000000000000000000000000000000000000000000060800000000000000000000000000000000000000000000001e6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f600000000000000000000000000000000000000000000001ea6000000000000000000000000000000000000000000000000000000000a210000000000000000000000000006580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x108800000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000000000000eaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025520000000000000000000000000014080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024870000000000000000000000000000000000000000000000000000000000000000000a0700000000000000000000000000000000000000000000001ffe000000000000000000000000000000,
    0x1a110000000000000000000000000021f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000002658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d750000000d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000025670000000000000000000000000024b40000000000000000000000000000000000000000,
    0x22bd0000000000000000000000000000000000000000000000080600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df00000000000000000000000000000000000000000000000000000000000000000001de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bd000000000000000000000000000000000000000000000016b40000000000,
    0x1af50000000000000000000000000012e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002390000000000000000000000000000000000000000000000193e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163900000000000000000000000000102300000000000000000000,
    0x1b4900000026a800000000000000000000000000000000000001610000000000000000000000000013e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002138000000000000000000000000001dfa00000000000000000000000000000000000005e40000001aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000257600000000000000000000000000000000000000000000001bda0000000000000000000000000000000000000000000000000000000008fc000000000000000000000000001296000000000000000000000000000000000000231e000000044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d300000003f90000000000000000000000000000000000001481000000000000000000000000001e1b000000000000000000000000000000000000000000000000000000000b3d000000000000000000000000000000000000000000000001a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000002234,
    0x84a0000000000000000000000000001f00000000000000000000000000000000000000000000000000000000010210000000000000000000000000000000000000000000000087100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210f000000000000000000000000000000000000000000000008ad0000000000000000000000000000000000000000000000000000000020bf000000000000000000000000001cf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x17da00000016910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdb000000000000000000000000000000000000000000000011cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc3000000000000000000000000000000000000000000000000ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d1000000259e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xdd9000000000000000000000000000c740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001437000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f400000000000000000000000000000000000000000000000c22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b480000000000000000000000000024de00000000000000000000,
    0x9370000000000000000000000000000000000000000000000089100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001063000000000000000000000000000000000000000000000000000000000000000000045a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c1000000000000000000000000000000000000000000000009270000000000,
    0x19f80000000000000000000000000000bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000005260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002630000000d060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000006490000000000000000000000000009a20000000000000000000000000000000000000000,
    0x130f000000000000000000000000000000000000000000000018680000000000000000000000000000000000000000000000000000000000000000001c7700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071900000000000000000000000000168f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d100000000000000000000000000000000000000000000000000000000000000000000290000000000000000000000000000000000000000000000001c5000000000000000000000000000000,
    0x18d1000000259e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011cf00000000000000000000000000000000000000000000000bdb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae00000000000000000000000000000000000000000000001fc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017da000000169100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1cf60000000000000000000000000020bf0000000000000000000000000000000000000000000000000000000008ad0000000000000000000000000000000000000000000000210f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000871000000000000000000000000000000000000000000000010210000000000000000000000000000000000000000000000000000000001f000000000000000000000000000084a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a100000000000000000000000000000000000000000000000b3d000000000000000000000000000000000000000000000000000000001e1b000000000000000000000000001481000000000000000000000000000000000000231e000000044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d300000003f900000000000000000000000000000000000012960000000000000000000000000008fc000000000000000000000000000000000000000000000000000000001bda00000000000000000000000000000000000000000000002576000000000000000000000000000000000000000000000000000000000000000000000000000000000000002234,
    0x5e40000001aa000000000000000000000000000000000000013e900000000000000000000000000016100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfa0000000000000000000000000021380000000000000000000000000000000000001b4900000026a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1e8600000000000000000000000000000000000000000000001de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bd0000000000000000000000000000000000000000000000000000000000000000000806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df000000000000000000000000000000000000000000000001d560000000000,
    0x1aa300000000000000000000000000193e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001639000000000000000000000000000000000000000000000012e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000239000000000000000000000000000bcf00000000000000000000,
    0xeaf000000000000000000000000000000000000000000000014080000000000000000000000000000000000000000000000000000000000000000001088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a07000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe000000000000000000000000000000000000000000000000000000000000000000255200000000000000000000000000000000000000000000002487000000000000000000000000000000,
    0x2658000000000000000000000000000d1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256700000021f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d750000000000000000000000000020ce0000000000000000000000000000000000000000,
    0x658000000000000000000000000000a21000000000000000000000000000000000000000000000000000000001ea6000000000000000000000000000000000000000000000016f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6a00000000000000000000000000000000000000000000000608000000000000000000000000000000000000000000000000000000001ecd0000000000000000000000000025270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1790000000e4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026690000000000000000000000000000000000000000000000075400000000000000000000000000000000000000000000000000000000000000000000000000000000000000154800000000000000000000000000000000000000000000001b3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010860000000f3d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x26a80000001b490000000000000000000000000000000000002138000000000000000000000000001dfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001610000000000000000000000000013e90000000000000000000000000000000000001aa000000005e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c,
    0x138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x138c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x138c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x138c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x138c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def densityProducts : ℕ → ℕ :=
  lookupTable%[
    0x9c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2e00000000000000000000000000000000000000000000004e2e000000000000000000000000000000000000000000000000000000004e2e000000000000000000000000004e2e0000000000000000000000000000000000004e2e0000004e2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2e0000004e2e0000000000000000000000000000000000004e2e000000000000000000000000004e2e000000000000000000000000000000000000000000000000000000004e2e00000000000000000000000000000000000000000000004e2e000000000000000000000000000000000000000000000000000000000000000000000000000000000000002718,
    0x76bd3d600000000000000000000000000000000000000000006be84dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078bbd9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a4a5030000000000000000000000000000000000000000000000000000000000000006f77960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095a40c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540a12a000000000000000000000000000000000000000000096b0ca30000000000,
    0x5f963e000000000000000000000001ccfc3d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034fc2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401584d0000000000000000000000000000000000000000000267d15700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cd34ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f2afad000000000000000000000003bd655300000000000000000000,
    0xa2b23a800000000000000000000000000000000000000000006d3e571000000000000000000000000000000000000000000000000000000000000000558c15c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000571a5010000000000000000000000021efb7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005809bcf00000000000000000000000000000000000000000000000000000000000000068bfa2000000000000000000000000000000000000000000006a97278000000000000000000000000000000,
    0x10a2599000000000000000000000000ebe9cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000017c83e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049e50a900020d6c270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ada7500000000000000000000000000000000000000000000000000000000000000000000000000000000000140f6da00000000000000000000000294dcd90000000000000000000000000000000000000000,
    0x712a75e00000000000000000000000668db760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c264060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a75ce970000000000000000000000000000000000000000000a0ebcf20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a724b86000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab04a010000000000000000000000084ebb5800000000000000000000,
    0x9ef6f8700000000000000000000000000000000000000000005f56b8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008805b8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005def95500000000000000000000000000000000000000000000000000000000000000078ea4520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a53c18e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076914390000000000000000000000000000000000000000000847b5360000000000,
    0x54e5f40000000000000000000000001ded9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000020b6ffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b5ad68000398bfc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025dbd69000000000000000000000000000000000000000000000000000000000000000000000000000000000005a8281500000000000000000000000364d5360000000000000000000000000000000000000000,
    0x689d6de000000000000000000000000000000000000000000041be9ef0000000000000000000000000000000000000000000000000000000000000002ce6db7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005239e1800000000000000000000000204b808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b40d55000000000000000000000000000000000000000000000000000000000000000907a52600000000000000000000000000000000000000000009c7e342000000000000000000000000000000,
    0xea8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5140000000000000000000000000000000000000000000000ea8a00000000000000000000000000000000000000000000000000000000ea8a00000000000000000000000000ea8a000000000000000000000000000000000000ea8a000000ea8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea8a000000ea8a000000000000000000000000000000000000ea8a00000000000000000000000000ea8a00000000000000000000000000000000000000000000000000000000ea8a0000000000000000000000000000000000000000000000271800000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea8a,
    0x6965c3c0000000000000000000000082f1fbf000000000000000000000000000000000000000000000000000006896199000000000000000000000000000000000000000000062fbfdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000828199d00000000000000000000000000000000000000000005a5ddbb00000000000000000000000000000000000000000000000000000624c1640000000000000000000000059a1bd10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10da8aa0003d781af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b4bf9000000000000000000000000000000000000000000005693f10000000000000000000000000000000000000000000000000000000000000000000000000000000000022dcb3300000000000000000000000000000000000000000002211ebe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005450ec50002df60b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8b83e6d000dc4cdf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007640a410000000000000000000000000000000000000000000530bfd200000000000000000000000000000000000000000000000000000000000000000000000000000000000799a2ca00000000000000000000000000000000000000000007bb88bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d67d03e000c54814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1e9ff4f00000000000000000000000518788900000000000000000000000000000000000000000000000000000a598ef80000000000000000000000000000000000000000000519ff6f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000956e4c600000000000000000000000000000000000000000001ef577400000000000000000000000000000000000000000000000000000959a46500000000000000000000000a5aeec70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xbecfa5600000000000000000000000000000000000000000000000000000000000000000000000000000000000becfa5600000000000000000000000000000000000000000010fe93d400000000000000000000000000000000000000000000000000000becfa5600000000000000000000000becfa56000000000000000000000000000000000becfa56000becfa56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000becfa56000becfa56000000000000000000000000000000000becfa5600000000000000000000000becfa56000000000000000000000000000000000000000000000000000006db87f00000000000000000000000000000000000000000000becfa5600000000000000000000000000000000000000000000000000000000000000000000000000000000000becfa56,
    0x558c15c000000000000000000000000000000000000000000021efb7c000000000000000000000000000000000000000000000000000000000000000a2b23a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068bfa20000000000000000000000006d3e571000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a97278000000000000000000000000000000000000000000000000000000000000000571a50100000000000000000000000000000000000000000005809bcf000000000000000000000000000000,
    0x17c83e40000000000000000000000020d6c270000000000000000000000000000000000000000000000000000000000000000000000000000000000010a259900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140f6da0000ebe9cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000294dcd90000000000000000000000000000000000000000000000000000000000000000000000000000000000049e50a90000000000000000000000005ada750000000000000000000000000000000000000000,
    0x78bbd9d00000000000000000000000000000000000000000006f77960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076bd3d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540a12a0000000000000000000000000000000000000000000000000000000000000006be84dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096b0ca300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a4a503000000000000000000000000000000000000000000095a40c00000000000,
    0x34fc2d000000000000000000000000267d15700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f963e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f2afad00000000000000000000000000000000000000000001ccfc3d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd6553000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401584d000000000000000000000002cd34ff00000000000000000000,
    0x689619900000000000000000000000828199d000000000000000000000000000000000000000000000000000006965c3c0000000000000000000000000000000000000000000624c1640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082f1fbf000000000000000000000000000000000000000000059a1bd10000000000000000000000000000000000000000000000000000062fbfdc000000000000000000000005a5ddbb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x97792000000000000000000000000000000000000000000000000000000000000000000000000000000000000097792000000000000000000000000000000000000000000000977920000000000000000000000000000000000000000000000000000000ea8a000000000000000000000000009779200000000000000000000000000000000000977920000097792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009779200000977920000000000000000000000000000000000097792000000000000000000000000046d9c00000000000000000000000000000000000000000000000000000009779200000000000000000000000000000000000000000000097792000000000000000000000000000000000000000000000000000000000000000000000000000000000000097792,
    0xb58dd300008af3c200000000000000000000000000000000009380ca000000000000000000000000e9785f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000486096000000000000000000000000b62a2f0000000000000000000000000000000000ae87b100004048d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8af3c20000b58dd30000000000000000000000000000000000486096000000000000000000000000b62a2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009380ca000000000000000000000000e9785f00000000000000000000000000000000004048d40000ae87b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xbcf5ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000bcf5ae80000000000000000000000000000000000000000000bcf5ae800000000000000000000000000000000000000000000000000000bcf5ae800000000000000000000000c63c63c000000000000000000000000000000000bcf5ae8000bcf5ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcf5ae8000bcf5ae8000000000000000000000000000000000b3b16ac00000000000000000000000bcf5ae800000000000000000000000000000000000000000000000000000bcf5ae80000000000000000000000000000000000000000000bcf5ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000bcf5ae8,
    0x1ef577400000000000000000000000519ff6f00000000000000000000000000000000000000000000000000000a5aeec70000000000000000000000000000000000000000000518788900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000959a46500000000000000000000000000000000000000000001e9ff4f00000000000000000000000000000000000000000000000000000956e4c600000000000000000000000a598ef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x25b4bf900022dcb3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010da8aa00000000000000000000000000000000000000000005450ec5000000000000000000000000000000000000000000000000000000000000000000000000000000000003d781af00000000000000000000000000000000000000000002df60b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005693f10002211ebe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x9380ca00004860960000000000000000000000000000000000b58dd3000000000000000000000000ae87b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008af3c20000000000000000000000004048d40000000000000000000000000000000000e9785f0000b62a2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xb843ab400000000000000000000000000000000000000000000000000000000000000000000000000000000000b843ab40000000000000000000000000000000000000000000b843ab400000000000000000000000000000000000000000000000000000b843ab400000000000000000000000b843ab40000000000000000000000000000000014b148dc000b843ab4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b843ab400025753a4000000000000000000000000000000000b843ab400000000000000000000000b843ab400000000000000000000000000000000000000000000000000000b843ab40000000000000000000000000000000000000000000b843ab400000000000000000000000000000000000000000000000000000000000000000000000000000000000b843ab4,
    0x168aa3600000000000000000000000000000000000000000000000000000000000000000000000000000000000168aa360000000000000000000000000000000000000000000168aa3600000000000000000000000000000000000000000000000000000168aa3600000000000000000000000168aa36000000000000000000000000000000000168aa3600004eca5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282b128000168aa36000000000000000000000000000000000168aa3600000000000000000000000168aa3600000000000000000000000000000000000000000000000000000168aa360000000000000000000000000000000000000000000168aa3600000000000000000000000000000000000000000000000000000000000000000000000000000000000168aa36,
    0xe9785f0000b62a2f0000000000000000000000000000000000ae87b1000000000000000000000000b58dd3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004048d40000000000000000000000008af3c200000000000000000000000000000000009380ca0000486096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5693f10002211ebe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005450ec5000000000000000000000000000000000000000000010da8aa000000000000000000000000000000000000000000000000000000000000000000000000000000000002df60b100000000000000000000000000000000000000000003d781af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b4bf900022dcb3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa53c18e00000000000000000000000000000000000000000005def9550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000847b53600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f56b8a000000000000000000000000000000000000000000000000000000000000000769143900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ef6f87000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078ea45200000000000000000000000000000000000000000008805b8b0000000000,
    0x401584d000000000000000000000002cd34ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f2afad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f963e00000000000000000000000000000000000000000003bd655300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ccfc3d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034fc2d000000000000000000000000267d15700000000000000000000,
    0x7b40d5500000000000000000000000000000000000000000005239e180000000000000000000000000000000000000000000000000000000000000009c7e3420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041be9ef00000000000000000000000907a52600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689d6de000000000000000000000000000000000000000000000000000000000000000204b80800000000000000000000000000000000000000000002ce6db7000000000000000000000000000000,
    0x49e50a90000000000000000000000005ada7500000000000000000000000000000000000000000000000000000000000000000000000000000000000140f6da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a2599000294dcd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebe9cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000017c83e40000000000000000000000020d6c270000000000000000000000000000000000000000,
    0x20b6ffc00000000000000000000000398bfc20000000000000000000000000000000000000000000000000000000000000000000000000000000000054e5f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a828150001ded9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000364d536000000000000000000000000000000000000000000000000000000000000000000000000000000000004b5ad680000000000000000000000025dbd690000000000000000000000000000000000000000,
    0x2ce6db70000000000000000000000000000000000000000000204b808000000000000000000000000000000000000000000000000000000000000000689d6de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000907a5260000000000000000000000041be9ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c7e3420000000000000000000000000000000000000000000000000000000000000005239e1800000000000000000000000000000000000000000007b40d55000000000000000000000000000000,
    0x9c2640600000000000000000000000a0ebcf2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000712a75e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab04a010000000000000000000000000000000000000000000668db76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084ebb58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a75ce9700000000000000000000000a724b8600000000000000000000,
    0x8805b8b000000000000000000000000000000000000000000078ea45200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ef6f87000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076914390000000000000000000000000000000000000000000000000000000000000005f56b8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000847b53600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005def9550000000000000000000000000000000000000000000a53c18e0000000000,
    0x7640a41000799a2ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b83e6d0000000000000000000000000000000000000000000d67d03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000dc4cdf40000000000000000000000000000000000000000000c548140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530bfd20007bb88bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x48609600009380ca00000000000000000000000000000000008af3c20000000000000000000000004048d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b58dd3000000000000000000000000ae87b10000000000000000000000000000000000b62a2f0000e9785f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa875dec00000000000000000000000000000000000000000000000000000000000000000000000000000000000a875dec0000000000000000000000000000000000000000000a875dec00000000000000000000000000000000000000000000000000000a875dec00000000000000000000000a875dec000000000000000000000000000000000a875dec00024c552c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c28dc4000a875dec000000000000000000000000000000000a875dec00000000000000000000000a875dec00000000000000000000000000000000000000000000000000000a875dec0000000000000000000000000000000000000000000a875dec00000000000000000000000000000000000000000000000000000000000000000000000000000000000a875dec,
    0x6bcd6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000006bcd6e000000000000000000000000000000000000000000006bcd6e0000000000000000000000000000000000000000000000000000006bcd6e0000000000000000000000006bcd6e0000000000000000000000000000000000c1c50400006bcd6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bcd6e000015fcf000000000000000000000000000000000006bcd6e0000000000000000000000006bcd6e0000000000000000000000000000000000000000000000000000006bcd6e000000000000000000000000000000000000000000006bcd6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000006bcd6e,
    0xb62a2f0000e9785f00000000000000000000000000000000004048d40000000000000000000000008af3c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae87b1000000000000000000000000b58dd3000000000000000000000000000000000048609600009380ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x530bfd20007bb88bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d67d03e00000000000000000000000000000000000000000008b83e6d00000000000000000000000000000000000000000000000000000000000000000000000000000000000c5481400000000000000000000000000000000000000000000dc4cdf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007640a41000799a2ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa598ef800000000000000000000000956e4c6000000000000000000000000000000000000000000000000000001e9ff4f0000000000000000000000000000000000000000000959a4650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051878890000000000000000000000000000000000000000000a5aeec700000000000000000000000000000000000000000000000000000519ff6f000000000000000000000001ef57740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x20ad3a00000000000000000000000000000000000000000000000000000000000000000000000000000000000020ad3a0000000000000000000000000000000000000000000020ad3a00000000000000000000000000000000000000000000000000000020ad3a000000000000000000000000225b38000000000000000000000000000000000020ad3a000020ad3a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ad3a000020ad3a00000000000000000000000000000000001f265400000000000000000000000020ad3a00000000000000000000000000000000000000000000000000000020ad3a0000000000000000000000000000000000000000000020ad3a00000000000000000000000000000000000000000000000000000000000000000000000000000000000020ad3a,
    0xae87b100004048d40000000000000000000000000000000000e9785f0000000000000000000000009380ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b62a2f0000000000000000000000004860960000000000000000000000000000000000b58dd300008af3c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4048d40000ae87b10000000000000000000000000000000000b62a2f00000000000000000000000048609600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9785f0000000000000000000000009380ca00000000000000000000000000000000008af3c20000b58dd3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xbe6909000000000000000000000000000000000000000000000000000000000000000000000000000000000000be690900000000000000000000000000000000000000000000be6909000000000000000000000000000000000000000000000000000001254c42c00000000000000000000000be69090000000000000000000000000000000000be69090000be69090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be69090000be69090000000000000000000000000000000000be6909000000000000000000000000578840c00000000000000000000000000000000000000000000000000000be690900000000000000000000000000000000000000000000be6909000000000000000000000000000000000000000000000000000000000000000000000000000000000000be69090,
    0x5a5ddbb0000000000000000000000062fbfdc0000000000000000000000000000000000000000000000000000059a1bd1000000000000000000000000000000000000000000082f1fbf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000624c16400000000000000000000000000000000000000000006965c3c00000000000000000000000000000000000000000000000000000828199d0000000000000000000000068961990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa75ce9700000000000000000000000a724b86000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab04a010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000712a75e000000000000000000000000000000000000000000084ebb580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000668db760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c2640600000000000000000000000a0ebcf200000000000000000000,
    0x95a40c000000000000000000000000000000000000000000005a4a503000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096b0ca300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be84dd000000000000000000000000000000000000000000000000000000000000000540a12a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076bd3d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f77960000000000000000000000000000000000000000000078bbd9d0000000000,
    0x4b5ad680000000000000000000000025dbd69000000000000000000000000000000000000000000000000000000000000000000000000000000000005a828150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054e5f40000364d536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ded9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000020b6ffc00000000000000000000000398bfc20000000000000000000000000000000000000000,
    0x5809bcf0000000000000000000000000000000000000000000571a5010000000000000000000000000000000000000000000000000000000000000006a97278000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d3e5710000000000000000000000068bfa2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2b23a800000000000000000000000000000000000000000000000000000000000000021efb7c0000000000000000000000000000000000000000000558c15c000000000000000000000000000000,
    0x30dcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dcc00000000000000000000000000000000000000000000046d9c000000000000000000000000000000000000000000000000000000030dcc000000000000000000000000030dcc0000000000000000000000000000000000030dcc0000030dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dcc0000030dcc0000000000000000000000000000000000030dcc000000000000000000000000030dcc00000000000000000000000000000000000000000000000000000001d51400000000000000000000000000000000000000000000030dcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dcc,
    0xa5aeec700000000000000000000000959a465000000000000000000000000000000000000000000000000000001ef57740000000000000000000000000000000000000000000956e4c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000519ff6f0000000000000000000000000000000000000000000a598ef8000000000000000000000000000000000000000000000000000005187889000000000000000000000001e9ff4f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5450ec50002df60b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005693f1000000000000000000000000000000000000000000025b4bf9000000000000000000000000000000000000000000000000000000000000000000000000000000000002211ebe000000000000000000000000000000000000000000022dcb3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010da8aa0003d781af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xd67d03e000c548140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530bfd200000000000000000000000000000000000000000007640a41000000000000000000000000000000000000000000000000000000000000000000000000000000000007bb88bc0000000000000000000000000000000000000000000799a2ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b83e6d000dc4cdf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x59a1bd100000000000000000000000624c164000000000000000000000000000000000000000000000000000005a5ddbb0000000000000000000000000000000000000000000828199d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062fbfdc000000000000000000000000000000000000000000068961990000000000000000000000000000000000000000000000000000082f1fbf000000000000000000000006965c3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xbef1d98000000000000000000000000000000000000000000000000000000000000000000000000000000000016dfb06c0000000000000000000000000000000000000000000bef1d9800000000000000000000000000000000000000000000000000000bef1d9800000000000000000000000bef1d98000000000000000000000000000000000bef1d98000bef1d98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bef1d98000bef1d98000000000000000000000000000000000bef1d9800000000000000000000000bef1d9800000000000000000000000000000000000000000000000000000bef1d9800000000000000000000000000000000000000000000feb1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000bef1d98,
    0x9c7e3420000000000000000000000000000000000000000000907a5260000000000000000000000000000000000000000000000000000000000000007b40d5500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204b808000000000000000000000005239e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce6db700000000000000000000000000000000000000000000000000000000000000041be9ef0000000000000000000000000000000000000000000689d6de000000000000000000000000000000,
    0x140f6da00000000000000000000000294dcd90000000000000000000000000000000000000000000000000000000000000000000000000000000000049e50a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c83e400005ada750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d6c270000000000000000000000000000000000000000000000000000000000000000000000000000000000010a2599000000000000000000000000ebe9cf0000000000000000000000000000000000000000,
    0x847b536000000000000000000000000000000000000000000076914390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a53c18e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078ea4520000000000000000000000000000000000000000000000000000000000000005def95500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008805b8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f56b8a00000000000000000000000000000000000000000009ef6f870000000000,
    0x3f2afad000000000000000000000003bd6553000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401584d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034fc2d000000000000000000000000000000000000000000002cd34ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267d15700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f963e000000000000000000000001ccfc3d00000000000000000000,
    0x5a8281500000000000000000000000364d536000000000000000000000000000000000000000000000000000000000000000000000000000000000004b5ad680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b6ffc00025dbd6900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000398bfc20000000000000000000000000000000000000000000000000000000000000000000000000000000000054e5f40000000000000000000000001ded9c00000000000000000000000000000000000000000,
    0x6a97278000000000000000000000000000000000000000000068bfa200000000000000000000000000000000000000000000000000000000000000005809bcf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021efb7c00000000000000000000000571a50100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000558c15c0000000000000000000000000000000000000000000000000000000000000006d3e5710000000000000000000000000000000000000000000a2b23a8000000000000000000000000000000,
    0xab04a010000000000000000000000084ebb58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a75ce9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c264060000000000000000000000000000000000000000000a724b860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0ebcf2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000712a75e00000000000000000000000668db7600000000000000000000,
    0x96b0ca30000000000000000000000000000000000000000000540a12a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095a40c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f779600000000000000000000000000000000000000000000000000000000000000005a4a503000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078bbd9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be84dd000000000000000000000000000000000000000000076bd3d60000000000,
    0x14e3856c00000000000000000000000000000000000000000000000000000000000000000000000000000000000befb9f40000000000000000000000000000000000000000000befb9f400000000000000000000000000000000000000000000000000000befb9f400000000000000000000000befb9f4000000000000000000000000000000000befb9f4000befb9f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000befb9f4000befb9f4000000000000000000000000000000000befb9f400000000000000000000000befb9f400000000000000000000000000000000000000000000000000000befb9f40000000000000000000000000000000000000000000befb9f4000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc1594]

private theorem densityMinorOK :
    packedOK 70 densityEntry densityInverse densityProducts = true := by
  decide +kernel

private theorem densityMatrixZ_det_ne_zero :
    (densityMatrixZ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  have hr : 70 ≤ (densityMatrixZ.map (Int.castRingHom ℂ)).rank :=
    rank_lower_of_packed (K := ℂ) densityMatrixZ id id densityEntry
      (fun _ _ => rfl) le_rfl densityInverse densityProducts
      densityMinorOK
  have hfull : (densityMatrixZ.map (Int.cast : ℤ → ℂ)).rank = 70 :=
    le_antisymm (by simpa using (densityMatrixZ.map (Int.cast : ℤ → ℂ)).rank_le_card_width) hr
  have hu : IsUnit (densityMatrixZ.map (Int.cast : ℤ → ℂ)) := by
    rw [← linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, ← rank_eq_finrank_span_row, Fintype.card_fin]
    exact hfull.symm
  exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero

/-! ### Zariski density of SL_8(C) · c via Localization.Away discr71 and dual-number specialization -/

private abbrev Base71 := MvPolynomial (Fin 71) ℂ

private def mat71 {S : Type} (w : Fin 71 → S) : Mat8 S :=
  .of fun a b => w (Fin.castAdd 7 (index8 (a, b)))

private def cvec71 {S : Type} (w : Fin 71 → S) : Fin 7 → S :=
  fun j => w (Fin.natAdd 64 j)

private def scaleLast {R : Type} [CommRing R] (d : R) : Mat8 R :=
  diagonal fun a => if a = 7 then d else 1

private def chart {K : Type} [Field K] (T : Mat8 K) : Mat8 K :=
  scaleLast T.det⁻¹ * T

private theorem chart_det {K : Type} [Field K] (T : Mat8 K) (h : T.det ≠ 0) :
    (chart T).det = 1 := by
  rw [chart, det_mul, scaleLast, det_diagonal]
  simp [h]

private def generic71 : Mat8 Base71 := mat71 X
private def discr71 : Base71 := generic71.det

private def w0 : Fin 71 → ℂ := fun t =>
  if h : t.val < 64 then
    (1 : Mat8 ℂ) (index8.symm ⟨t.val, h⟩).1 (index8.symm ⟨t.val, h⟩).2
  else cartanWitness ⟨t.val - 64, by omega⟩

private theorem w0_left (a b : Fin 8) :
    w0 (Fin.castAdd 7 (index8 (a, b))) = (1 : Mat8 ℂ) a b := by
  have hlt : (Fin.castAdd 7 (index8 (a, b))).val < 64 := (index8 (a, b)).isLt
  rw [w0]
  simp only [hlt, dite_true]
  have heq : (⟨(Fin.castAdd 7 (index8 (a, b))).val, hlt⟩ : Fin 64) = index8 (a, b) := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

private theorem mat71_w0 : mat71 w0 = (1 : Mat8 ℂ) := by
  ext a b
  exact w0_left a b

private theorem cvec71_w0 : cvec71 w0 = cartanWitness := by
  funext j
  have hge : ¬(64 + j.val < 64) := by omega
  simp [cvec71, w0, hge]

private theorem eval_generic71 {K : Type} [CommRing K] [Algebra ℂ K] (w : Fin 71 → K) :
    generic71.map (aeval w : Base71 →ₐ[ℂ] K) = mat71 w := by
  ext a b
  exact aeval_X w _

private theorem eval_discr71 {K : Type} [CommRing K] [Algebra ℂ K] (w : Fin 71 → K) :
    aeval w discr71 = (mat71 w).det :=
  ((aeval w : Base71 →ₐ[ℂ] K).map_det generic71).trans (congrArg Matrix.det (eval_generic71 w))

private theorem aeval_w0_discr71 : aeval w0 discr71 = 1 := by
  rw [eval_discr71, mat71_w0, det_one]

private theorem discr71_ne : discr71 ≠ 0 := by
  intro h
  have := aeval_w0_discr71
  rw [h, map_zero] at this
  exact zero_ne_one this

private abbrev L71 := Localization.Away discr71
private abbrev K71 := FractionRing Base71

private theorem map_wedge_ring {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (α : Fin 70 → R) : (wedgeMatrix48 α).map f = wedgeMatrix48 (f ∘ α) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, coefficient]
  split_ifs <;> simp

private theorem map_pull_ring {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Mat8 R) (α : Fin 70 → R) : f ∘ pull4 g α = pull4 (g.map f) (f ∘ α) := by
  have hg : (wedge2 g).map f = wedge2 (g.map f) := by
    ext i j
    simp only [wedge2, Matrix.of_apply, Matrix.map_apply, map_mul, map_sub]
  have he (q : Fin 70) : f (epsilon R q) = epsilon S q := by
    unfold epsilon; split <;> simp
  funext q
  simp only [Function.comp_apply, pull4, map_mul, he]
  congr 1
  change (((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g).map f) _ _ = _
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, hg, map_wedge_ring]

private theorem map_cartanEmbed {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Fin 7 → R) : f ∘ cartanEmbed c = cartanEmbed (f ∘ c) := by
  funext q
  simp only [Function.comp_apply, cartanEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul, map_intCast]

private def G71 : Mat8 L71 :=
  scaleLast (IsLocalization.Away.invSelf discr71 : L71) * generic71.map (algebraMap Base71 L71)

private def PhiL : Fin 70 → L71 :=
  pull4 G71.adjugate (cartanEmbed (fun j => algebraMap Base71 L71 (X (Fin.natAdd 64 j))))

private theorem isUnit_discr71_K71 :
    IsUnit ((IsScalarTower.toAlgHom ℂ Base71 K71) discr71) :=
  IsLocalization.map_units K71 ⟨discr71, mem_nonZeroDivisors_of_ne_zero discr71_ne⟩

private def ι71 : L71 →ₐ[ℂ] K71 :=
  IsLocalization.Away.liftAlgHom discr71 isUnit_discr71_K71

private theorem ι71_algebraMap (x : Base71) :
    ι71 (algebraMap Base71 L71 x) = algebraMap Base71 K71 x :=
  IsLocalization.Away.lift_eq discr71 (g := (IsScalarTower.toAlgHom ℂ Base71 K71).toRingHom)
    isUnit_discr71_K71 x

private theorem ι71_injective : Function.Injective ι71 := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj discr71 y
  have h1 := congrArg ι71 ha
  rw [map_mul, map_pow, hy, zero_mul, ι71_algebraMap] at h1
  have ha0 : a = 0 := IsFractionRing.injective Base71 K71 (h1.symm.trans (map_zero _).symm)
  rw [ha0, map_zero] at ha
  have hu : IsUnit (algebraMap Base71 L71 discr71 ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit discr71).pow n
  exact hu.mul_left_eq_zero.mp ha

private def Phi : Fin 70 → K71 := fun r => ι71 (PhiL r)

private theorem aeval_Phi_eq_zero_of_vanish (F : Poly 70)
    (hF : ∀ (g : Mat8 ℂ) (c : Fin 7 → ℂ), g.det = 1 →
      aeval (sl8Wedge4Action g (cartanEmbed c)) F = 0) :
    aeval Phi F = 0 := by
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj discr71 (aeval PhiL F)
  have hq0 : discr71 * q = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [← aeval_eq_eval, map_mul, map_zero]
    by_cases hw : aeval w discr71 = 0
    · rw [hw, zero_mul]
    · let u : L71 →ₐ[ℂ] ℂ :=
        IsLocalization.Away.liftAlgHom discr71 (isUnit_iff_ne_zero.mpr hw)
      have hu (x : Base71) : u (algebraMap Base71 L71 x) = aeval w x :=
        IsLocalization.Away.lift_eq discr71 (g := (aeval w : Base71 →ₐ[ℂ] ℂ).toRingHom)
          (isUnit_iff_ne_zero.mpr hw) x
      have hv : u (IsLocalization.Away.invSelf discr71) = (aeval w discr71)⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      have hG : G71.map u.toRingHom = chart (mat71 w) := by
        unfold G71 chart
        rw [Matrix.map_mul, ← eval_discr71 w]
        congr 1
        · ext a b
          simp only [scaleLast, diagonal_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, apply_ite u, map_zero, map_one, hv]
        · ext a b
          simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hu]
          exact aeval_X w _
      have hdet : (mat71 w).det ≠ 0 := by rwa [← eval_discr71 w]
      have hPhi : u.toRingHom ∘ PhiL = sl8Wedge4Action (chart (mat71 w)) (cartanEmbed (cvec71 w)) := by
        unfold PhiL
        have hadj : G71.adjugate.map u.toRingHom = (G71.map u.toRingHom).adjugate :=
          u.toRingHom.map_adjugate G71
        rw [map_pull_ring, hadj, hG, map_cartanEmbed]
        have hc : u.toRingHom ∘ (fun j => algebraMap Base71 L71 (X (Fin.natAdd 64 j))) = cvec71 w := by
          funext j
          simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hu, aeval_X,
            cvec71]
        rw [hc, sl8Wedge4Action, chart_det _ hdet, one_smul, Matrix.inv_def, chart_det _ hdet]
        simp
      have h1 := congrArg u hq
      rw [map_mul, map_pow, comp_aeval_apply, show (fun r => u (PhiL r)) = u.toRingHom ∘ PhiL from rfl,
        hPhi, hF (chart (mat71 w)) (cvec71 w) (chart_det _ hdet), zero_mul, hu] at h1
      rw [← h1, mul_zero]
  have hqz : q = 0 := (mul_eq_zero.mp hq0).resolve_left discr71_ne
  rw [hqz, map_zero] at hq
  have h1 := congrArg ι71 hq
  rw [map_mul, map_pow, comp_aeval_apply, ι71_algebraMap, map_zero] at h1
  have hd : algebraMap Base71 K71 discr71 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Base71 K71)).mpr discr71_ne
  exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ hd)

section DualJets
open TrivSqZeroExt

private abbrev DualC := TrivSqZeroExt ℂ ℂ

private def frameC (A : Mat8 ℂ) : Mat8 DualC :=
  1 + (inr 1 : DualC) • A.map (inlHom ℂ ℂ)

private theorem frameC_val (A : Mat8 ℂ) (i j : Fin 8) :
    (frameC A i j).fst = (1 : Mat8 ℂ) i j ∧ (frameC A i j).snd = A i j := by
  simp [frameC, Matrix.one_apply, apply_ite TrivSqZeroExt.fst, apply_ite TrivSqZeroExt.snd,
    smul_eq_mul, snd_mul, inlHom]

private theorem frameC_mul_add (A B : Mat8 ℂ) : frameC A * frameC B = frameC (A + B) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  apply TrivSqZeroExt.ext
  · change (∑ k : Fin 8, frameC A i k * frameC B k j).fst = (frameC (A + B) i j).fst
    rw [(frameC_val _ _ _).1]
    change (fstHom ℂ ℂ ℂ) (∑ k : Fin 8, frameC A i k * frameC B k j) = _
    rw [map_sum]
    have h1 : ∀ k : Fin 8, (fstHom ℂ ℂ ℂ) (frameC A i k * frameC B k j) =
        (1 : Mat8 ℂ) i k * (1 : Mat8 ℂ) k j := fun k => by
      rw [map_mul]; exact congrArg₂ (· * ·) (frameC_val A i k).1 (frameC_val B k j).1
    simp_rw [h1]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  · change (∑ k : Fin 8, frameC A i k * frameC B k j).snd = (frameC (A + B) i j).snd
    rw [(frameC_val _ _ _).2, Matrix.add_apply]
    change (sndHom ℂ ℂ) (∑ k : Fin 8, frameC A i k * frameC B k j) = _
    rw [map_sum]
    have h2 : ∀ k : Fin 8, (sndHom ℂ ℂ) (frameC A i k * frameC B k j) =
        (1 : Mat8 ℂ) i k * B k j + A i k * (1 : Mat8 ℂ) k j := fun k => by
      change (frameC A i k * frameC B k j).snd = _
      rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul,
        (frameC_val A i k).1, (frameC_val A i k).2,
        (frameC_val B k j).1, (frameC_val B k j).2, mul_comm ((1 : Mat8 ℂ) k j)]
    simp_rw [h2, Finset.sum_add_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one, add_comm]

private theorem frameC_mul (A : Mat8 ℂ) : frameC A * frameC (-A) = 1 := by
  rw [frameC_mul_add, add_neg_cancel, frameC, Matrix.map_zero _ (map_zero _), smul_zero, add_zero]

private theorem det_frameC (A : Mat8 ℂ) : (frameC A).det = 1 + (inr A.trace : DualC) := by
  rw [frameC, det_one_add_smul, sq, inr_mul_inr, mul_zero, add_zero]
  congr 1
  have he : (A.map (inlHom ℂ ℂ)).trace = inlHom ℂ ℂ A.trace := by simp [Matrix.trace, diag]
  rw [he]
  ext <;> simp [snd_mul, inlHom]

private theorem adjugate_frameC (A : Mat8 ℂ) (ht : A.trace = 0) :
    (frameC A).adjugate = frameC (-A) := by
  have hdet : (frameC A).det = 1 := by rw [det_frameC, ht, inr_zero, add_zero]
  calc (frameC A).adjugate
      = (frameC A).adjugate * (frameC A * frameC (-A)) := by rw [frameC_mul, Matrix.mul_one]
    _ = ((frameC A).adjugate * frameC A) * frameC (-A) := by rw [Matrix.mul_assoc]
    _ = frameC (-A) := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]

private theorem dualC_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι DualC) :
    (A * B).map TrivSqZeroExt.snd =
      A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  change sndHom ℂ ℂ ((A * B) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (A i k * B k j).snd = _
  rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, mul_comm (B k j).fst]
  rfl

private theorem wedge2_frameC (H : Mat8 ℂ) :
    wedge2 (frameC H) = 1 + (inr 1 : DualC) • (dPair H).map (inlHom ℂ ℂ) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · have h1 : (wedge2 (frameC H) i j).fst = wedge2 (1 : Mat8 ℂ) i j := by
      simp only [wedge2, Matrix.of_apply, fst_sub, fst_mul, (frameC_val _ _ _).1]
    have h2 : ((1 + (inr 1 : DualC) • (dPair H).map (inlHom ℂ ℂ)) i j).fst =
        (1 : Matrix (Fin 28) (Fin 28) ℂ) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, h2, wedge2_oneK ℂ]
  · have h2 : ((1 + (inr 1 : DualC) • (dPair H).map (inlHom ℂ ℂ)) i j).snd = dPair H i j := by
      by_cases hij : i = j <;> simp [hij, smul_eq_mul, snd_mul]
    rw [h2]
    simp only [wedge2, Matrix.of_apply, snd_sub, snd_mul, op_smul_eq_smul, smul_eq_mul,
      (frameC_val _ _ _).1, (frameC_val _ _ _).2, dPair]
    change (1 : Mat8 ℂ) (lo28 i) (lo28 j) * H (hi28 i) (hi28 j) +
      (1 : Mat8 ℂ) (hi28 i) (hi28 j) * H (lo28 i) (lo28 j) -
      ((1 : Mat8 ℂ) (lo28 i) (hi28 j) * H (hi28 i) (lo28 j) +
       (1 : Mat8 ℂ) (hi28 i) (lo28 j) * H (lo28 i) (hi28 j)) = _
    ring

private theorem snd_pull_frameC (H : Mat8 ℂ) (x : Fin 70 → ℂ) :
    TrivSqZeroExt.snd ∘ pull4 (frameC H) (inlHom ℂ ℂ ∘ x) = infinitesimal H x := by
  let F : Matrix (Fin 28) (Fin 28) DualC := 1 + (inr 1 : DualC) • (dPair H).map (inlHom ℂ ℂ)
  have hF_fst : F.map TrivSqZeroExt.fst = 1 := by
    ext i j; simp [F, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]
  have hF_snd : F.map TrivSqZeroExt.snd = dPair H := by
    ext i j; simp [F, Matrix.one_apply, apply_ite TrivSqZeroExt.snd, smul_eq_mul, snd_mul]
  have hW_fst : ((wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.fst = wedgeMatrix48 x := rfl
  have hW_snd : ((wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.snd = 0 := rfl
  have hF_fst_mul : (Fᵀ * (wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.fst =
      wedgeMatrix48 x := by
    change (Fᵀ * (wedgeMatrix48 x).map (inlHom ℂ ℂ)).map (fstHom ℂ ℂ ℂ).toRingHom = _
    rw [Matrix.map_mul]
    change Fᵀ.map TrivSqZeroExt.fst * ((wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.fst = _
    rw [Matrix.transpose_map, hF_fst, hW_fst, transpose_one, Matrix.one_mul]
  have Hmul :
      (Fᵀ * (wedgeMatrix48 x).map (inlHom ℂ ℂ) * F).map TrivSqZeroExt.snd =
      (dPair H)ᵀ * wedgeMatrix48 x + wedgeMatrix48 x * dPair H := by
    rw [dualC_mul, hF_fst_mul, hF_snd, hF_fst, dualC_mul, hW_fst, hW_snd,
      show Fᵀ.map TrivSqZeroExt.snd = (dPair H)ᵀ by rw [Matrix.transpose_map, hF_snd],
      Matrix.mul_zero, zero_add, Matrix.mul_one, add_comm]
  funext q
  have he (a : DualC) : (epsilon DualC q.rev * a).snd = epsilon ℂ q.rev * a.snd := by
    unfold epsilon; split <;> simp
  have hh := congrArg₂ (fun A B : Matrix (Fin 28) (Fin 28) DualC => Aᵀ * B * A)
    (wedge2_frameC H) (map_wedge_ring (inlHom ℂ ℂ) x).symm
  have hg := (congrArg (fun A => A.map TrivSqZeroExt.snd) hh).trans Hmul
  have subst_snd (M : Matrix (Fin 28) (Fin 28) DualC)
      (N : Matrix (Fin 28) (Fin 28) ℂ) (eq : M.map TrivSqZeroExt.snd = N) :
      (epsilon DualC q.rev * M (bridgeSlot q.rev 0) (bridgeSlot q.rev 5)).snd =
      epsilon ℂ q.rev * N (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) := by
    subst N
    exact he _
  exact subst_snd _ _ hg

private theorem snd_pull_one_dual (y : Fin 70 → DualC) :
    TrivSqZeroExt.snd ∘ pull4 (1 : Mat8 DualC) y = TrivSqZeroExt.snd ∘ y := by
  have h1 : pull4 (1 : Mat8 DualC) y = y := by
    apply wedge_injective DualC
    have h2 : IsUnit (2 : DualC) := by
      rw [isUnit_iff_isUnit_fst]
      rw [show (2 : DualC).fst = 2 by rw [← one_add_one_eq_two, fst_add, fst_one, one_add_one_eq_two]]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    rw [wedge_pull4K h2, wedge2_oneK, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [h1]

private theorem exists_L71_derivations :
    ∃ D_L : Fin 71 → Derivation ℂ L71 L71,
      ∀ s t : Fin 71, D_L s (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0 := by
  have hex (s : Fin 71) :
      ∃ D : Derivation ℂ L71 L71,
        ∀ t : Fin 71, D (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0 := by
    let a := algebraMap Base71 L71
    let g : Base71 →ₐ[ℂ] TrivSqZeroExt L71 L71 :=
      aeval fun t => inl (a (X t)) + if s = t then inr 1 else 0
    let p := fstHom ℂ L71 L71
    have hg : p.comp g = IsScalarTower.toAlgHom ℂ Base71 L71 := by
      ext t
      simp [g, p, a]
      split_ifs <;> simp
    have hu : IsUnit (g discr71) := by
      rw [isUnit_iff_isUnit_fst]
      change IsUnit ((p.comp g) discr71)
      rw [hg]
      exact IsLocalization.Away.algebraMap_isUnit discr71
    let h : L71 →ₐ[ℂ] TrivSqZeroExt L71 L71 := IsLocalization.Away.liftAlgHom discr71 hu
    have hl (x : Base71) : h (a x) = g x := IsLocalization.Away.lift_eq discr71 hu x
    have hp : p.comp h = AlgHom.id ℂ L71 := by
      apply IsLocalization.algHom_ext (Submonoid.powers discr71)
      apply AlgHom.ext
      intro x
      change p (h (a x)) = a x
      rw [hl]
      exact DFunLike.congr_fun hg x
    have hf (x : L71) : (h x).fst = x := DFunLike.congr_fun hp x
    let L := ((sndHom L71 L71).restrictScalars ℂ).comp h.toLinearMap
    have hd (x y : L71) : L (x * y) = x • L y + y • L x := by
      change (h (x * y)).snd = x • (h y).snd + y • (h x).snd
      rw [map_mul, snd_mul, hf, hf, op_smul_eq_smul]
    refine ⟨Derivation.mk' L hd, fun t => ?_⟩
    change (h (a (X t))).snd = _
    rw [hl]
    simp only [g, aeval_X, snd_add, snd_inl, zero_add]
    split_ifs <;> simp
  choose D_L hD_L using hex
  exact ⟨D_L, hD_L⟩

private theorem isUnit_ev0_discr71 : IsUnit ((aeval w0 : Base71 →ₐ[ℂ] ℂ) discr71) :=
  isUnit_iff_ne_zero.mpr (aeval_w0_discr71.trans_ne one_ne_zero)

private def ev0 : L71 →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom discr71 isUnit_ev0_discr71

private theorem ev0_algebraMap (x : Base71) :
    ev0 (algebraMap Base71 L71 x) = aeval w0 x :=
  IsLocalization.Away.lift_eq discr71 (g := (aeval w0 : Base71 →ₐ[ℂ] ℂ).toRingHom)
    isUnit_ev0_discr71 x

private theorem isUnit_evDual_discr71 (s : Fin 71) :
    IsUnit ((aeval (fun t => (inl (w0 t) : DualC) + if s = t then inr 1 else 0) :
      Base71 →ₐ[ℂ] DualC) discr71) := by
  let g : Base71 →ₐ[ℂ] DualC :=
    aeval fun t => inl (w0 t) + if s = t then inr 1 else 0
  rw [isUnit_iff_isUnit_fst]
  have hfg : (fstHom ℂ ℂ ℂ).comp g = aeval w0 := by
    apply MvPolynomial.algHom_ext
    intro t
    simp [g]
    split_ifs <;> simp
  change IsUnit (((fstHom ℂ ℂ ℂ).comp g) discr71)
  rw [hfg, aeval_w0_discr71]
  exact isUnit_one

private def evDual (s : Fin 71) : L71 →ₐ[ℂ] DualC :=
  IsLocalization.Away.liftAlgHom discr71 (isUnit_evDual_discr71 s)

private theorem evDual_algebraMap (s : Fin 71) (x : Base71) :
    evDual s (algebraMap Base71 L71 x) =
      aeval (fun t => (inl (w0 t) : DualC) + if s = t then inr 1 else 0) x :=
  IsLocalization.Away.lift_eq discr71
    (g := (aeval (fun t => (inl (w0 t) : DualC) + if s = t then inr 1 else 0) :
      Base71 →ₐ[ℂ] DualC).toRingHom)
    (isUnit_evDual_discr71 s) x

private theorem ev0_DL_eq_evDual_snd (D_L : Fin 71 → Derivation ℂ L71 L71)
    (hDL : ∀ s t, D_L s (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0)
    (s : Fin 71) (x : L71) :
    ev0 (D_L s x) = (evDual s x).snd := by
  let u : L71 →ₐ[ℂ] DualC :=
    { toFun := fun y => inl (ev0 y) + inr (ev0 (D_L s y))
      map_one' := by simp [map_one]
      map_mul' := fun y z => by
        ext
        · simp [map_mul]
        · simp [map_mul, (D_L s).leibniz, snd_mul, smul_eq_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun y z => by ext <;> simp
      commutes' := fun c => by
        have hD : D_L s (algebraMap ℂ L71 c) = 0 := (D_L s).map_algebraMap c
        have ha : algebraMap ℂ DualC c = inl c := rfl
        rw [hD, map_zero, inr_zero, add_zero, ev0.commutes c, ha, Algebra.algebraMap_self_apply] }
  have heq : u = evDual s := by
    apply IsLocalization.algHom_ext (Submonoid.powers discr71)
    apply MvPolynomial.algHom_ext
    intro t
    change inl (ev0 (algebraMap Base71 L71 (X t))) + inr (ev0 (D_L s (algebraMap Base71 L71 (X t)))) =
      evDual s (algebraMap Base71 L71 (X t))
    rw [ev0_algebraMap, aeval_X, hDL s t, evDual_algebraMap, aeval_X]
    split_ifs <;> simp
  have hx := congrArg (fun f : L71 →ₐ[ℂ] DualC => (f x).snd) heq
  simpa [u] using hx

private theorem ι71_DL_eq_D_ι71 (D_L : Fin 71 → Derivation ℂ L71 L71)
    (hDL : ∀ s t, D_L s (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0)
    (D : Fin 71 → Derivation ℂ K71 K71)
    (hD : ∀ s t, D s (algebraMap Base71 K71 (X t)) = if s = t then 1 else 0)
    (s : Fin 71) (x : L71) :
    ι71 (D_L s x) = D s (ι71 x) := by
  let u₁ : L71 →ₐ[ℂ] TrivSqZeroExt K71 K71 :=
    { toFun := fun y => inl (ι71 y) + inr (ι71 (D_L s y))
      map_one' := by simp
      map_mul' := fun y z => by
        ext
        · simp [map_mul]
        · simp [map_mul, (D_L s).leibniz, snd_mul, smul_eq_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun y z => by ext <;> simp
      commutes' := fun c => by
        have hD0 : D_L s (algebraMap ℂ L71 c) = 0 := (D_L s).map_algebraMap c
        have ha : algebraMap ℂ (TrivSqZeroExt K71 K71) c = inl (algebraMap ℂ K71 c) := rfl
        rw [hD0, map_zero, inr_zero, add_zero, ι71.commutes c, ha] }
  let u₂ : L71 →ₐ[ℂ] TrivSqZeroExt K71 K71 :=
    { toFun := fun y => inl (ι71 y) + inr (D s (ι71 y))
      map_one' := by simp
      map_mul' := fun y z => by
        ext
        · simp [map_mul]
        · simp [map_mul, (D s).leibniz, snd_mul, smul_eq_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun y z => by ext <;> simp
      commutes' := fun c => by
        have hD0 : D s (algebraMap ℂ K71 c) = 0 := (D s).map_algebraMap c
        have ha : algebraMap ℂ (TrivSqZeroExt K71 K71) c = inl (algebraMap ℂ K71 c) := rfl
        rw [ι71.commutes c, hD0, inr_zero, add_zero, ha] }
  have heq : u₁ = u₂ := by
    apply IsLocalization.algHom_ext (Submonoid.powers discr71)
    apply MvPolynomial.algHom_ext
    intro t
    change inl (ι71 (algebraMap Base71 L71 (X t))) + inr (ι71 (D_L s (algebraMap Base71 L71 (X t)))) =
      inl (ι71 (algebraMap Base71 L71 (X t))) + inr (D s (ι71 (algebraMap Base71 L71 (X t))))
    rw [hDL s t, ι71_algebraMap, hD s t]
    split_ifs <;> simp
  have hx := congrArg (fun f : L71 →ₐ[ℂ] TrivSqZeroExt K71 K71 => (f x).snd) heq
  simpa [u₁, u₂] using hx

private def col70 (j : Fin 70) : Fin 71 :=
  if h : j.val < 63 then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private theorem evDual_PhiL_snd_left (s : Fin 63) :
    (fun r => (evDual (col70 (Fin.castAdd 7 s)) (PhiL r)).snd) =
      fun r => (densityMatrixZ r (Fin.castAdd 7 s) : ℂ) := by
  let t0 : Fin 71 := col70 (Fin.castAdd 7 s)
  have ht0_eq : t0 = Fin.castAdd 7 (Fin.castAdd 1 s) := by
    ext; simp [t0, col70, s.isLt]
  let ab := index8.symm (Fin.castAdd 1 s)
  let a := ab.1
  let b := ab.2
  have hab_idx : index8 (a, b) = Fin.castAdd 1 s := index8.apply_symm_apply _
  have hgen : generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71)) =
      frameC (Matrix.single a b 1) := by
    apply Matrix.ext
    intro i j
    have hiff : t0 = Fin.castAdd 7 (index8 (i, j)) ↔ a = i ∧ b = j := by
      rw [ht0_eq, Fin.castAdd_inj, ← hab_idx, index8.injective.eq_iff, Prod.mk.injEq]
    apply TrivSqZeroExt.ext
    · rw [(frameC_val _ _ _).1]
      change (evDual t0 (algebraMap Base71 L71 (X (Fin.castAdd 7 (index8 (i, j)))))).fst = _
      rw [evDual_algebraMap, aeval_X, w0_left]
      by_cases h : t0 = Fin.castAdd 7 (index8 (i, j)) <;> simp [h]
    · rw [(frameC_val _ _ _).2]
      change (evDual t0 (algebraMap Base71 L71 (X (Fin.castAdd 7 (index8 (i, j)))))).snd = _
      rw [evDual_algebraMap, aeval_X, Matrix.single_apply]
      by_cases hmatch : a = i ∧ b = j
      · rw [ite_eq_left (hiff.mpr hmatch), ite_eq_left hmatch]; simp
      · rw [ite_eq_right (hiff.not.mpr hmatch), ite_eq_right hmatch]; simp
  let δ : ℂ := if a = b then 1 else 0
  have hdiscr_ev : evDual t0 (algebraMap Base71 L71 discr71) = 1 + inr δ := by
    have h1 : evDual t0 (algebraMap Base71 L71 discr71) =
        (generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71))).det := by
      unfold discr71
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h1, hgen, det_frameC]
    congr 2
    by_cases hab : a = b
    · simp only [δ, ite_eq_left hab, hab, trace_single_eq_same]
    · simp only [δ, ite_eq_right hab, trace_single_eq_of_ne _ _ _ hab]
  have hinv_ev : evDual t0 (IsLocalization.Away.invSelf discr71) = 1 - inr δ := by
    have hmul : evDual t0 (algebraMap Base71 L71 discr71) *
        evDual t0 (IsLocalization.Away.invSelf discr71) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have hmul2 : (1 + inr δ : DualC) * (1 - inr δ : DualC) = 1 := by
      apply TrivSqZeroExt.ext <;> simp [snd_mul]
    rw [hdiscr_ev] at hmul
    have hu : IsUnit (1 + inr δ : DualC) := isUnit_iff_exists_inv.mpr ⟨1 - inr δ, hmul2⟩
    exact hu.mul_left_cancel (hmul.trans hmul2.symm)
  have hscale_frame : (scaleLast (IsLocalization.Away.invSelf discr71)).map (evDual t0).toRingHom =
      frameC (-(δ • Matrix.single (7 : Fin 8) (7 : Fin 8) (1 : ℂ))) := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · rw [(frameC_val _ _ _).1]
      change ((evDual t0) (scaleLast (IsLocalization.Away.invSelf discr71) i j)).fst = _
      by_cases hij : i = j
      · subst hij
        by_cases hi7 : i = 7
        · subst hi7; simp [scaleLast, hinv_ev]
        · simp [scaleLast, hi7]
      · simp [scaleLast, hij]
    · rw [(frameC_val _ _ _).2]
      change ((evDual t0) (scaleLast (IsLocalization.Away.invSelf discr71) i j)).snd = _
      by_cases hij : i = j
      · subst hij
        by_cases hi7 : i = 7
        · subst hi7; simp [scaleLast, hinv_ev]
        · simp [scaleLast, hi7, Ne.symm hi7]
      · simp [scaleLast, hij, show ¬((7 : Fin 8) = i ∧ (7 : Fin 8) = j) from
          fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)]
  have hG_ev : G71.map (evDual t0).toRingHom = frameC (basisDir (R := ℂ) a b) := by
    unfold G71
    rw [Matrix.map_mul, hscale_frame,
      show (generic71.map (algebraMap Base71 L71)).map (evDual t0).toRingHom =
        frameC (Matrix.single a b 1) by rw [Matrix.map_map]; exact hgen,
      frameC_mul_add]
    congr 1
    by_cases hab : a = b
    · simp only [δ, basisDir, ite_eq_left hab, one_smul]
      abel
    · simp only [δ, basisDir, ite_eq_right hab, zero_smul, neg_zero, zero_add]
  have htr : (basisDir (R := ℂ) a b).trace = 0 := by
    unfold basisDir
    split
    · rename_i h; rw [h, trace_sub, trace_single_eq_same, trace_single_eq_same, sub_self]
    · rename_i h; exact trace_single_eq_of_ne _ _ _ h
  have hc_ev : (evDual t0).toRingHom ∘
      (fun j => algebraMap Base71 L71 (X (Fin.natAdd 64 j))) =
      inlHom ℂ ℂ ∘ cartanWitness := by
    funext j
    have hne : t0 ≠ Fin.natAdd 64 j := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [ht0_eq, Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    have hge : ¬(64 + j.val < 64) := by omega
    simp [evDual_algebraMap, hne, w0, hge]
  have hPhi_ev : (evDual t0).toRingHom ∘ PhiL =
      pull4 (frameC (-basisDir (R := ℂ) a b)) (inlHom ℂ ℂ ∘ cartanEmbed cartanWitness) := by
    unfold PhiL
    have hadj : G71.adjugate.map (evDual t0).toRingHom = (G71.map (evDual t0).toRingHom).adjugate :=
      (evDual t0).toRingHom.map_adjugate G71
    rw [map_pull_ring, hadj, hG_ev, adjugate_frameC _ htr,
      map_cartanEmbed, hc_ev, ← map_cartanEmbed (inlHom ℂ ℂ)]
  have hsnd := congrArg (TrivSqZeroExt.snd ∘ ·) hPhi_ev
  rw [snd_pull_frameC] at hsnd
  funext r
  have hr := congrFun hsnd r
  rw [densityMatrixZ_left_cast]
  exact hr

private theorem evDual_PhiL_snd_right (k : Fin 7) :
    (fun r => (evDual (col70 (Fin.natAdd 63 k)) (PhiL r)).snd) =
      fun r => (densityMatrixZ r (Fin.natAdd 63 k) : ℂ) := by
  let t0 : Fin 71 := col70 (Fin.natAdd 63 k)
  have ht0_eq : t0 = Fin.natAdd 64 k := by
    ext
    have hge : ¬(63 + k.val < 63) := by omega
    simp [t0, col70, hge]
    omega
  have hgen : generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71)) = 1 := by
    apply Matrix.ext
    intro i j
    have hne : t0 ≠ Fin.castAdd 7 (index8 (i, j)) := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [ht0_eq, Fin.val_natAdd, Fin.val_castAdd] at h1
      have := (index8 (i, j)).isLt
      omega
    change evDual t0 (algebraMap Base71 L71 (X (Fin.castAdd 7 (index8 (i, j))))) = (1 : Mat8 DualC) i j
    rw [evDual_algebraMap, aeval_X, ite_eq_right hne, add_zero, w0_left]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdiscr_ev : evDual t0 (algebraMap Base71 L71 discr71) = 1 := by
    have h1 : evDual t0 (algebraMap Base71 L71 discr71) =
        (generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71))).det := by
      unfold discr71
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h1, hgen, det_one]
  have hinv_ev : evDual t0 (IsLocalization.Away.invSelf discr71) = 1 := by
    have hmul : evDual t0 (algebraMap Base71 L71 discr71) *
        evDual t0 (IsLocalization.Away.invSelf discr71) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rwa [hdiscr_ev, one_mul] at hmul
  have hG_ev : G71.map (evDual t0).toRingHom = 1 := by
    unfold G71
    rw [Matrix.map_mul]
    have hgen' : (generic71.map (algebraMap Base71 L71)).map (evDual t0).toRingHom = 1 := by
      rw [Matrix.map_map]; exact hgen
    rw [hgen', Matrix.mul_one]
    apply Matrix.ext
    intro i j
    change evDual t0 (scaleLast (IsLocalization.Away.invSelf discr71) i j) = (1 : Mat8 DualC) i j
    by_cases hij : i = j
    · subst hij
      by_cases hi7 : i = 7
      · subst hi7; simp [scaleLast, hinv_ev]
      · simp [scaleLast, hi7]
    · simp [scaleLast, hij]
  have hPhi_ev : (evDual t0).toRingHom ∘ PhiL =
      pull4 (1 : Mat8 DualC) (cartanEmbed fun j =>
        evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j)))) := by
    unfold PhiL
    have hadj : G71.adjugate.map (evDual t0).toRingHom = (G71.map (evDual t0).toRingHom).adjugate :=
      (evDual t0).toRingHom.map_adjugate G71
    rw [map_pull_ring, hadj, hG_ev, Matrix.adjugate_one, map_cartanEmbed]
    rfl
  have hsnd := congrArg (TrivSqZeroExt.snd ∘ ·) hPhi_ev
  rw [snd_pull_one_dual] at hsnd
  funext r
  rw [densityMatrixZ_right_cast]
  have hr := congrFun hsnd r
  change (evDual t0 (PhiL r)).snd = (cartanEmbed (fun j =>
    evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j)))) r).snd at hr
  rw [hr]
  simp only [cartanEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change sndHom ℂ ℂ (∑ j : Fin 7,
    evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j))) * (cartanBasis j r : DualC)) = _
  rw [map_sum, Finset.sum_eq_single k]
  · have hge : ¬(64 + k.val < 64) := by omega
    have hev : evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 k))) =
        inl (cartanWitness k) + inr 1 := by
      simp [evDual_algebraMap, ht0_eq, w0, hge]
    rw [hev]
    change ((inl (cartanWitness k) + inr 1) * inlHom ℂ ℂ (cartanBasis k r : ℂ)).snd = _
    simp [snd_mul, mul_comm]
  · intro j _ hjk
    have hne : t0 ≠ Fin.natAdd 64 j := by
      intro heq
      apply hjk
      have h1 := congrArg Fin.val heq
      simp only [ht0_eq, Fin.val_natAdd] at h1
      exact Fin.ext (by omega)
    have hge : ¬(64 + j.val < 64) := by omega
    have hev : evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j))) = inl (cartanWitness j) := by
      simp [evDual_algebraMap, hne, w0, hge]
    rw [hev]
    change (inl (cartanWitness j) * inlHom ℂ ℂ (cartanBasis j r : ℂ)).snd = 0
    simp [snd_mul]
  · simp

end DualJets

private theorem aeval_Phi_injective : Function.Injective (aeval (R := ℂ) Phi) := by
  obtain ⟨D, hD⟩ := exists_coordinate_derivations (F := ℂ) (K := K71) (σ := Fin 71)
  obtain ⟨D_L, hDL⟩ := exists_L71_derivations
  let J_L : Matrix (Fin 70) (Fin 70) L71 := Matrix.of fun r j => D_L (col70 j) (PhiL r)
  have hJ_ev : J_L.map ev0 = densityMatrixZ.map (Int.cast : ℤ → ℂ) := by
    ext r j
    simp only [J_L, Matrix.map_apply, Matrix.of_apply, ev0_DL_eq_evDual_snd D_L hDL]
    by_cases hj : j.val < 63
    · have hj_eq : j = Fin.castAdd 7 ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj_eq]
      exact congrFun (evDual_PhiL_snd_left ⟨j.val, hj⟩) r
    · have hlt7 : j.val - 63 < 7 := by have := j.isLt; omega
      have hj_eq : j = Fin.natAdd 63 ⟨j.val - 63, hlt7⟩ := by
        ext; simp only [Fin.val_natAdd]; omega
      rw [hj_eq]
      exact congrFun (evDual_PhiL_snd_right ⟨j.val - 63, hlt7⟩) r
  have hJ_det_L : J_L.det ≠ 0 := by
    intro h0
    apply densityMatrixZ_det_ne_zero
    rw [← hJ_ev]
    exact (ev0.map_det J_L).symm.trans (by rw [h0, map_zero])
  have hJ_det_K : (J_L.map ι71).det ≠ 0 := by
    have hmapdet : (J_L.map ι71).det = ι71 J_L.det := (ι71.map_det J_L).symm
    rw [hmapdet]
    exact (map_ne_zero_iff ι71 ι71_injective).mpr hJ_det_L
  have hsub : (jacobian D Phi).submatrix id col70 = J_L.map ι71 := by
    ext r j
    simp only [jacobian, Matrix.submatrix_apply, Matrix.of_apply, id_eq, J_L, Matrix.map_apply,
      Phi]
    exact (ι71_DL_eq_D_ι71 D_L hDL D hD (col70 j) (PhiL r)).symm
  have hrank : (jacobian D Phi).rank = 70 := by
    apply le_antisymm (by simpa using (jacobian D Phi).rank_le_card_height)
    have hle := Matrix.rank_submatrix_le (jacobian D Phi) id col70
    rw [hsub, Matrix.rank_of_det_ne_zero hJ_det_K, Fintype.card_fin] at hle
    exact hle
  have htr : Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range Phi)) = (70 : Cardinal) := by
    rw [← rational_jacobian_rank D hD Phi, hrank]
    simp
  let P : Ideal (Poly 70) := RingHom.ker (aeval (R := ℂ) Phi)
  have : P.IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientKerEquivRange (aeval (R := ℂ) Phi)
  obtain ⟨s, hs_dim, hs_trdeg⟩ := fg_domain_krullDim_and_trdeg ℂ (Poly 70 ⧸ P)
  have hs70 : s = 70 := by
    have h1 : (s : Cardinal) = 70 := by
      rw [← hs_trdeg, e.trdeg_eq, aeval_range]
      exact htr
    exact_mod_cast h1
  rw [hs70] at hs_dim
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hPne
  have hbot_lt : (⊥ : Ideal (Poly 70)) < P := bot_lt_iff_ne_bot.mpr hPne
  have hle69 : ringKrullDim (Poly 70 ⧸ P) ≤ (69 : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient]
    refine iSup_le fun l => ?_
    let l' : LTSeries (PrimeSpectrum (Poly 70)) :=
      RelSeries.cons (l.map (fun x => x.1) (fun _ _ h => h)) ⟨⊥, Ideal.isPrime_bot⟩
        (lt_of_lt_of_le hbot_lt l.head.2)
    have hlen : (l'.length : WithBot ℕ∞) ≤ ringKrullDim (Poly 70) :=
      le_iSup (fun s : LTSeries (PrimeSpectrum (Poly 70)) => (s.length : WithBot ℕ∞)) l'
    have hdim70 : ringKrullDim (Poly 70) = ((70 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    rw [hdim70] at hlen
    have hl' : l'.length = l.length + 1 := by simp [l']; rfl
    rw [hl'] at hlen
    have hnat : l.length + 1 ≤ 70 := by exact_mod_cast hlen
    exact_mod_cast (show l.length ≤ 69 by omega)
  rw [hs_dim] at hle69
  have h70 : (70 : ℕ) ≤ 69 := by exact_mod_cast hle69
  omega

theorem z412_sl8_cartan_dense (F : Poly 70)
    (hF : ∀ (g : Mat8 ℂ) (c : Fin 7 → ℂ), g.det = 1 →
      aeval (sl8Wedge4Action g (cartanEmbed c)) F = 0) :
    F = 0 :=
  aeval_Phi_injective ((aeval_Phi_eq_zero_of_vanish F hF).trans (map_zero _).symm)

/-! ## Section 4: Global characteristic-polynomial identity & flagship theorems -/

private theorem charpoly_map_ring {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).charpoly = M.charpoly.map f := by
  have h1 : (M.map f).charmatrix = M.charmatrix.map (Polynomial.mapRingHom f) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [Matrix.charpoly, Matrix.charpoly, h1]
  exact ((Polynomial.mapRingHom f).map_det M.charmatrix).symm

private theorem charpoly_coeff_aeval_eq {σ : Type} {n : ℕ} (α : σ → ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) (N : Matrix (Fin n) (Fin n) ℂ)
    (hMN : M.map (aeval α).toRingHom = N) (m : ℕ) :
    aeval α (M.charpoly.coeff m) = N.charpoly.coeff m := by
  have hcp := charpoly_map_ring (aeval α).toRingHom M
  rw [hMN] at hcp
  have hcoeff := congrArg (fun P => P.coeff m) hcp
  rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcoeff
  exact hcoeff.symm

private theorem charCoeff_eval (α : Z412Alpha) (m : ℕ) :
    aeval α (((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m) =
      ((wedgeMatrix48 α * contractMatrix48 α).charpoly).coeff m := by
  have hw : (wedgeMatrix48 (X : Fin 70 → Poly 70)).map (aeval α).toRingHom = wedgeMatrix48 α := by
    rw [map_wedge_ring]
    congr 1; funext q; exact aeval_X α q
  have hc : (contractMatrix48 (X : Fin 70 → Poly 70)).map (aeval α).toRingHom =
      contractMatrix48 α := by
    unfold contractMatrix48
    rw [map_wedge_ring]
    congr 1; funext q
    simp only [Function.comp_apply, dual4, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, epsilon]
    split <;> simp
  have hmul : (wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).map
      (aeval α).toRingHom = wedgeMatrix48 α * contractMatrix48 α := by
    rw [Matrix.map_mul, hw, hc]
  exact charpoly_coeff_aeval_eq α _ _ hmul m

private theorem charpoly_conj_eq {n : ℕ} (A B U : Matrix (Fin n) (Fin n) ℂ)
    (hu : IsUnit U.det) (h : U * A = B * U) : A.charpoly = B.charpoly := by
  have hA : A = U⁻¹ * (B * U) := by
    rw [← h, Matrix.nonsing_inv_mul_cancel_left U A hu]
  rw [hA, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hu, Matrix.mul_one]

private theorem charCoeff_sl8_invariant (g : Mat8 ℂ) (hg : g.det = 1) (α : Z412Alpha) (m : ℕ) :
    aeval (sl8Wedge4Action g α)
        (((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m) =
      aeval α
        (((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m) := by
  have hinv : wedge2 g⁻¹ * wedge2 g = 1 := by
    rw [← wedge2_mul, Matrix.nonsing_inv_mul g (by rw [hg]; exact isUnit_one), wedge2_one]
  have hu : IsUnit (wedge2 g)ᵀ.det :=
    Matrix.isUnit_det_transpose _ (Matrix.isUnit_det_of_left_inverse hinv)
  rw [charCoeff_eval, charCoeff_eval, contract_action g hg]
  have hcp := charpoly_conj_eq
    (wedgeMatrix48 (sl8Wedge4Action g α) * (wedge2 g * contractMatrix48 α * (wedge2 g)ᵀ))
    (wedgeMatrix48 α * contractMatrix48 α) (wedge2 g)ᵀ hu (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wedge_action, hg, one_smul])
  rw [hcp]

private theorem charpoly_cartan (c : Fin 7 → ℂ) :
    (wedgeMatrix48 (cartanEmbed c) * contractMatrix48 (cartanEmbed c)).charpoly =
      ∏ r : Fin 28, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)) := by
  rw [contractMatrix48, dual4_cartanEmbed]
  let U := cartanChange.map (Int.cast : ℤ → ℂ)
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (cartanChange_det_ne_zero ℂ)
  have hsq : U⁻¹ * (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) =
      diagonal (fun r => cartanForms c r ^ 2) * U⁻¹ := by
    have h1 := cartan_wedge_diagonalization c
    have h2 : (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) * U =
        U * diagonal (fun r => cartanForms c r ^ 2) := by
      calc (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) * U
          = wedgeMatrix48 (cartanEmbed c) * (wedgeMatrix48 (cartanEmbed c) * U) := by
              rw [Matrix.mul_assoc]
        _ = wedgeMatrix48 (cartanEmbed c) * (U * diagonal (cartanForms c)) := by rw [h1]
        _ = (wedgeMatrix48 (cartanEmbed c) * U) * diagonal (cartanForms c) := by
              rw [Matrix.mul_assoc]
        _ = U * (diagonal (cartanForms c) * diagonal (cartanForms c)) := by
              rw [h1, Matrix.mul_assoc]
        _ = U * diagonal (fun r => cartanForms c r ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; funext r; exact (sq (cartanForms c r)).symm
    calc U⁻¹ * (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c))
        = U⁻¹ * ((wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) * U) * U⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hu, Matrix.mul_one]
      _ = U⁻¹ * (U * diagonal (fun r => cartanForms c r ^ 2)) * U⁻¹ := by rw [h2]
      _ = diagonal (fun r => cartanForms c r ^ 2) * U⁻¹ := by
            rw [Matrix.nonsing_inv_mul_cancel_left U _ hu]
  have hu_inv : IsUnit U⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hu.ringInverse
  rw [charpoly_conj_eq _ _ U⁻¹ hu_inv hsq]
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hdiag : Matrix.scalar (Fin 28) Polynomial.X -
      Polynomial.C.mapMatrix (diagonal fun r => cartanForms c r ^ 2) =
      diagonal fun r => Polynomial.X - Polynomial.C (cartanForms c r ^ 2) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hdiag, Matrix.det_diagonal]

private theorem charCoeff_cartan_eq (m : ℕ) :
    aeval (cartanEmbed (X : Fin 7 → Poly 7))
        (((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m) =
      (∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).coeff m := by
  apply MvPolynomial.funext
  intro c
  have hc : polyMap (cartanEmbed (X : Fin 7 → Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  simp only [← aeval_eq_eval]
  rw [eval_comp, hc, charCoeff_eval, charpoly_cartan]
  have hmap : ((∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).map
      (aeval c).toRingHom) = ∏ r : Fin 28, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, formPoly_eval]
  have hcoeff := congrArg (fun P => P.coeff m) hmap
  rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcoeff
  exact hcoeff.symm

private theorem charCoeff_cartan_isGInvariant (m : ℕ) :
    IsGInvariant (aeval (cartanEmbed (X : Fin 7 → Poly 7))
      (((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m)) := by
  intro k
  rw [charCoeff_cartan_eq]
  obtain ⟨σ, hσ⟩ := actPoly_formPoly_sq k
  have hP : (∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).map
      (actPoly (reflMat k)).toRingHom =
      ∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact Fintype.prod_equiv σ _ _ fun r => by rw [hσ r]
  have h := congrArg (fun Q => Q.coeff m) hP
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h

private theorem charCoeff_eq_aeval_casimir (m : ℕ) (hm : m < 28) :
    ∃ Q : Poly 7, aeval (0 : Fin 7 → ℂ) Q = 0 ∧
      ((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m =
        aeval z412CasimirPoly Q := by
  have hmem : aeval (cartanEmbed (X : Fin 7 → Poly 7))
      (((wedgeMatrix48 (X : Fin 70 → Poly 70) * contractMatrix48 X).charpoly).coeff m) ∈
      Algebra.adjoin ℂ (Set.range qPoly) :=
    isGInvariant_mem_adjoin_qPoly _ (charCoeff_cartan_isGInvariant m)
  rw [← aeval_range] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ
  have hQ0 : aeval (0 : Fin 7 → ℂ) Q = 0 := by
    have hq0 : polyMap qPoly 0 = 0 := by
      funext i
      rw [polyMap, qPoly_eval, show cartanEmbed (0 : Fin 7 → ℂ) = 0 from by
        funext q; simp [cartanEmbed], z412CasimirPoly_eval_zero]
      rfl
    have h1 := congrArg (aeval (0 : Fin 7 → ℂ)) hQ
    rw [eval_comp, hq0, charCoeff_cartan_eq] at h1
    have hprod0 : (∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).map
        (aeval (0 : Fin 7 → ℂ)).toRingHom = Polynomial.X ^ 28 := by
      have hform0 (r : Fin 28) : cartanForms (0 : Fin 7 → ℂ) r = 0 := by simp [cartanForms]
      simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, formPoly_eval, hform0,
        zero_pow (by decide : 2 ≠ 0), map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 : aeval (0 : Fin 7 → ℂ)
        ((∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).coeff m) = 0 := by
      have hc := congrArg (fun P => P.coeff m) hprod0
      rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coeff_X_pow, ite_eq_right hm.ne] at hc
      exact hc
    exact h1.trans h2
  refine ⟨Q, hQ0, sub_eq_zero.mp (z412_sl8_cartan_dense _ fun g c hg => ?_)⟩
  rw [map_sub, charCoeff_sl8_invariant g hg, eval_comp]
  have hinv : polyMap z412CasimirPoly (sl8Wedge4Action g (cartanEmbed c)) = polyMap qPoly c := by
    funext i
    rw [polyMap, z412CasimirPoly_sl8_invariant g hg, ← qPoly_eval]
    rfl
  rw [hinv, ← eval_comp, hQ, eval_comp]
  have hc : polyMap (cartanEmbed (X : Fin 7 → Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  rw [hc, sub_self]

private theorem charpoly_coeff_eq_zero_of_rank_le (A : Matrix (Fin 28) (Fin 28) ℂ)
    (k : ℕ) (hr : A.rank ≤ k) (m : ℕ) (hm : m < 28 - k) :
    A.charpoly.coeff m = 0 := by
  have he := LinearMap.finrank_eigenspace_le A.mulVecLin 0
  rw [Module.End.eigenspace_zero, Matrix.charpoly_mulVecLin] at he
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  unfold Matrix.rank at hr
  have h := A.charpoly.pow_rootMultiplicity_dvd 0
  rw [map_zero, sub_zero, Polynomial.X_pow_dvd_iff] at h
  exact h m (by omega)

/-! ### Flagship unconditional theorems -/

theorem z412_chevalley_image_subset (k : Fin 29) :
    polyMap z412CasimirPoly '' z412RankLocus ℂ k ⊆
    polyMap z412CasimirPoly '' z412CartanSlice k := by
  rintro y ⟨α, hα, rfl⟩
  obtain ⟨c, hc⟩ := polyMap_qPoly_surjective (polyMap z412CasimirPoly α)
  have hval : polyMap z412CasimirPoly (cartanEmbed c) = polyMap z412CasimirPoly α := by
    funext i
    have hi := congrFun hc i
    rw [polyMap, qPoly_eval] at hi
    exact hi
  refine ⟨cartanEmbed c, ⟨c, ?_, rfl⟩, hval⟩
  change (wedgeMatrix48 (cartanEmbed c)).rank ≤ k.val
  rw [cartan_wedge_rank c]
  let Snz : Finset (Fin 28) := Finset.univ.filter fun r => cartanForms c r ≠ 0
  let Sz : Finset (Fin 28) := Finset.univ.filter fun r => cartanForms c r = 0
  have hcard : Sz.card + Snz.card = 28 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 28)))
      (p := fun r => cartanForms c r = 0)
    simpa [Sz, Snz] using h
  have hrank_prod : (wedgeMatrix48 α * contractMatrix48 α).rank ≤ k.val :=
    (Matrix.rank_mul_le_left _ _).trans hα
  have hcp_zero : ∀ m < 28 - k.val,
      ((wedgeMatrix48 (cartanEmbed c) * contractMatrix48 (cartanEmbed c)).charpoly).coeff m = 0 := by
    intro m hm
    have hm28 : m < 28 := by omega
    obtain ⟨Q, _, hQ⟩ := charCoeff_eq_aeval_casimir m hm28
    have h1 := charpoly_coeff_eq_zero_of_rank_le (wedgeMatrix48 α * contractMatrix48 α)
      k.val hrank_prod m hm
    rw [← charCoeff_eval α m, hQ, eval_comp] at h1
    rw [← charCoeff_eval (cartanEmbed c) m, hQ, eval_comp, hval]
    exact h1
  have hcp_nz :
      ((wedgeMatrix48 (cartanEmbed c) * contractMatrix48 (cartanEmbed c)).charpoly).coeff Sz.card ≠ 0 := by
    rw [charpoly_cartan]
    have hsplit : (∏ r : Fin 28, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2))) =
        Polynomial.X ^ Sz.card *
          ∏ r ∈ Snz, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)) := by
      have hdisj : Disjoint Sz Snz := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Sz ∪ Snz = Finset.univ := by
        ext r; simp [Sz, Snz, em]
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      calc (∏ r ∈ Sz, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)))
          = ∏ r ∈ Sz, Polynomial.X := by
              apply Finset.prod_congr rfl
              intro r hr
              have h0 : cartanForms c r = 0 := (Finset.mem_filter.mp hr).2
              simp [h0]
        _ = Polynomial.X ^ Sz.card := Finset.prod_const _
    rw [hsplit, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hrnz : cartanForms c r ≠ 0 := (Finset.mem_filter.mp hr).2
    simp [pow_ne_zero 2 hrnz]
  have hSz_ge : 28 - k.val ≤ Sz.card := by
    by_contra hlt
    exact hcp_nz (hcp_zero Sz.card (by omega))
  have hSnz_eq : Fintype.card {r : Fin 28 // cartanForms c r ≠ 0} = Snz.card :=
    Fintype.card_subtype _
  rw [hSnz_eq]
  omega

theorem z412_nullcone_matrix_nilpotent (α : Z412Alpha)
    (h : ∀ i : Fin 7, aeval α (z412CasimirPoly i) = 0) :
    (wedgeMatrix48 α * contractMatrix48 α) ^ 28 = 0 ∧
    (contractMatrix48 α * wedgeMatrix48 α) ^ 28 = 0 := by
  have hpm : polyMap z412CasimirPoly α = 0 := funext h
  have hcp_wc : (wedgeMatrix48 α * contractMatrix48 α).charpoly = Polynomial.X ^ 28 := by
    have hlow : ∀ m < 28, (wedgeMatrix48 α * contractMatrix48 α).charpoly.coeff m = 0 := by
      intro m hm
      obtain ⟨Q, hQ0, hQ⟩ := charCoeff_eq_aeval_casimir m hm
      rw [← charCoeff_eval α m, hQ, eval_comp, hpm, hQ0]
    have hmon := (wedgeMatrix48 α * contractMatrix48 α).charpoly_monic
    have hdeg : (wedgeMatrix48 α * contractMatrix48 α).charpoly.natDegree = 28 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    generalize (wedgeMatrix48 α * contractMatrix48 α).charpoly = P at hlow hmon hdeg ⊢
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro m
    rcases lt_trichotomy m 28 with hm | rfl | hm
    · rw [hlow m hm, Polynomial.coeff_X_pow, ite_eq_right hm.ne]
    · rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, hdeg, Polynomial.coeff_X_pow_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_X_pow,
        ite_eq_right hm.ne']
  have hcp_cw : (contractMatrix48 α * wedgeMatrix48 α).charpoly = Polynomial.X ^ 28 := by
    rw [Matrix.charpoly_mul_comm, hcp_wc]
  constructor
  · have hch := Matrix.aeval_self_charpoly (wedgeMatrix48 α * contractMatrix48 α)
    rw [hcp_wc, map_pow, Polynomial.aeval_X] at hch
    exact hch
  · have hch := Matrix.aeval_self_charpoly (contractMatrix48 α * wedgeMatrix48 α)
    rw [hcp_cw, map_pow, Polynomial.aeval_X] at hch
    exact hch

end

end W4_CoupledCluster.CCZ412ChevalleySlice
