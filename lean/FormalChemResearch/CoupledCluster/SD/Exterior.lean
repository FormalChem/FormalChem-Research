module

public import FormalChemResearch.CoupledCluster.SD.Shuffle

@[expose] public section


noncomputable section
open Module Set.powersetCard

namespace FormalChemResearch.CCSD.GL

variable {p q d v : ℕ} {K : Type} [Field K]

abbrev Space (K : Type) (d : ℕ) := (i : Fin d) → K
abbrev EA (K : Type) [Field K] (d : ℕ) := ExteriorAlgebra K (Fin d → K)

def std (K : Type) [Field K] (d : ℕ) : Basis (Fin d) K (Space K d) := Pi.basisFun K _

def exteriorBasis (K : Type) [Field K] (d k : ℕ) :
    Basis (Occ d k) K (⋀[K]^k (Space K d)) := Basis.exteriorPower k (std K d)

def pack (K : Type) [Field K] (d k : ℕ) :
    (Occ d k → K) →ₗ[K] EA K d :=
  LinearMap.comp (Submodule.subtype _) (exteriorBasis K d k).equivFun.symm.toLinearMap

theorem pack_injective : Function.Injective (pack K d p) :=
  Subtype.val_injective.comp (exteriorBasis K d p).equivFun.symm.injective

theorem pack_sum (x : Occ d p → K) :
    pack K d p x = ∑ a, x a • (std K d).ExteriorAlgebra a.val := by
  rw [pack,LinearMap.comp_apply,LinearEquiv.coe_coe,Basis.equivFun_symm_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, ExteriorAlgebra.basis_eq_coe_basis (std K d) (s := a)]
  rfl

def diff (a : Occ d p) (z : Occ d (p+q)) (h : a.val ⊆ z.val) : Occ d q :=
  complement a z h rfl

def join (a : Occ d p) (b : Occ d q) (h : Disjoint a.val b.val) : Occ d (p+q) :=
  ⟨a.1 ∪ b.1, by rw [Finset.card_union_of_disjoint h,a.property,b.property]⟩

theorem ea_mul (a : Occ d p) (b : Occ d q) (h : Disjoint a.val b.val) :
    (std K d).ExteriorAlgebra a.val * (std K d).ExteriorAlgebra b.val =
      ((-1:K)^invCount a.val b.val) • (std K d).ExteriorAlgebra (join a b h).val := by
  rw [ExteriorAlgebra.basis_mul_of_disjoint (std K d) (s := a) (t := b) h,shuffle_sign]
  have he : (disjUnion (s := a) (t := b) h).val = (join a b h).val :=
    Finset.disjUnion_eq_union _ _ h
  rw [he]
  simp [Units.smul_def, ← Int.cast_smul_eq_zsmul K]

def product (x : Occ d p → K) (y : Occ d q → K) (z : Occ d (p+q)) : K :=
  ∑ a : Occ d p, if h : a.val ⊆ z.val then
    (-1:K)^invCount a.val (diff a z h).val * (x a * y (diff a z h)) else 0

theorem pack_product (x : Occ d p → K) (y : Occ d q → K) :
    pack K d (p+q) (product x y) = pack K d p x * pack K d q y := by
  rw [pack_sum,pack_sum,pack_sum,Finset.sum_mul]
  simp only [product,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z : Occ d (p+q) => a.val ⊆ z.val),
    ← Fintype.sum_subtype_add_sum_subtype (fun b : Occ d q => Disjoint a.val b.val)]
  let e : {z : Occ d (p+q) // a.val ⊆ z.val} ≃ {b : Occ d q // Disjoint a.val b.val} :=
    { toFun z := ⟨diff a z.val z.property, Finset.disjoint_sdiff⟩
      invFun b := ⟨join a b.val b.property,Finset.subset_union_left⟩
      left_inv z := Subtype.ext (Subtype.ext (Finset.union_sdiff_of_subset z.property))
      right_inv b := by
        apply Subtype.ext
        apply Subtype.ext
        change (a.val ∪ b.val.val) \ a.val = b.val.val
        exact Finset.union_sdiff_cancel_left b.property }
  congr 1
  · refine Fintype.sum_equiv e _ _ fun z => ?_
    rw [dite_eq_left z.property, smul_mul_assoc, mul_smul_comm, ea_mul _ _ (e z).property]
    have he : join a (e z).val (e z).property = z.val := congrArg Subtype.val (e.symm_apply_apply z)
    rw [he,smul_smul,smul_smul]
    congr 1
    change _ = x a * y (diff a z.val z.property) * (-1:K)^invCount a.val (diff a z.val z.property).val
    ring
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro b _
      rw [smul_mul_assoc,mul_smul_comm,ExteriorAlgebra.basis_mul_of_not_disjoint (std K d)
        (s:=a) (t:=b.val) b.property,smul_zero,smul_zero]
    · intro z _
      rw [dite_eq_right z.property,zero_smul]

def act (e : Space K d ≃ₗ[K] Space K d) (p : ℕ) :
    (Occ d p → K) ≃ₗ[K] (Occ d p → K) :=
  let b := Basis.equivFun (exteriorBasis K d p)
  let L := exteriorPower.map p e.toLinearMap
  let h : Function.Injective L := exteriorPower.map_injective_field e.injective
  b.symm.trans ((LinearEquiv.ofBijective L
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩).trans b)

theorem pack_act (e : Space K d ≃ₗ[K] Space K d) (x : Occ d p → K) :
    pack K d p (act e p x) = ExteriorAlgebra.map e.toLinearMap (pack K d p x) := by
  let b := Basis.equivFun (exteriorBasis K d p)
  change (b.symm (b (exteriorPower.map p e.toLinearMap (b.symm x))) : EA K d) = _
  rw [b.symm_apply_apply,exteriorPower.coe_map]
  rfl

theorem act_product (e : Space K d ≃ₗ[K] Space K d) (x : Occ d p → K) (y : Occ d q → K) :
    act e (p+q) (product x y) = product (act e p x) (act e q y) := by
  apply pack_injective
  rw [pack_act,pack_product,pack_product,pack_act,pack_act,map_mul]

end FormalChemResearch.CCSD.GL
