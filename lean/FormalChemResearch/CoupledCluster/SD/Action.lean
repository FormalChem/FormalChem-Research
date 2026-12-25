module

public import FormalChemResearch.CoupledCluster.SD.Exterior
public import FormalChemResearch.CoupledCluster.SD.ThreeHoles

@[expose] public section


noncomputable section
open Module Set.powersetCard

namespace FormalChemResearch.CCSD.GL

variable {d v p q : ℕ} {K : Type} [Field K]

def atoms (d : ℕ) : Fin d ≃ Occ d 1 :=
  Equiv.ofBijective (fun i => atom i) ⟨atom_injective,atom_surjective⟩

theorem pack_one (x : Occ d 1 → K) :
    pack K d 1 x = ExteriorAlgebra.ι K (x ∘ atom) := by
  have h (i : Fin d) : (std K d).ExteriorAlgebra (atom i).val =
      ExteriorAlgebra.ι K (std K d i) := by
    have hi : (ofFinEmbEquiv.symm (atom i)) 0 = i := by
      have he := (mem_range_ofFinEmbEquiv_symm_iff_mem (atom i)
        ((ofFinEmbEquiv.symm (atom i)) 0)).mp (Set.mem_range_self _)
      exact Finset.mem_singleton.mp he
    rw [ExteriorAlgebra.basis_apply_powersetCard _ (s:=atom i)]
    unfold ExteriorAlgebra.ιMulti_family
    rw [ExteriorAlgebra.ιMulti_apply]
    simp [List.ofFn_succ,hi]
  rw [pack_sum,← (atoms d).sum_comp]
  change ∑ i, x (atom i) • (std K d).ExteriorAlgebra (atom i).val = _
  simp_rw [h,← map_smul]
  rw [← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply,std,Pi.basisFun_apply,Pi.single_apply]

theorem act_one (e : Space K d ≃ₗ[K] Space K d) (x : Occ d 1 → K) (i : Fin d) :
    act e 1 x (atom i) = e (x ∘ atom) i := by
  have he := pack_act e x
  rw [pack_one,pack_one,ExteriorAlgebra.map_apply_ι] at he
  have h := (ExteriorAlgebra.ι_leftInverse (R := K) (M := Space K d)).injective he
  exact congrFun h i

def left (e : Space K d ≃ₗ[K] Space K d) (v k : ℕ) :
    (Exc d v k → K) ≃ₗ[K] (Exc d v k → K) where
  toFun := fun x z => act e k (fun a => x (a,z.2)) z.1
  invFun x z := (act e k).symm (fun a => x (a,z.2)) z.1
  left_inv x := by funext z; exact congrFun ((act e k).symm_apply_apply (fun a => x (a,z.2))) z.1
  right_inv x := by funext z; exact congrFun ((act e k).apply_symm_apply (fun a => x (a,z.2))) z.1
  map_add' x y := by
    funext z
    exact congrFun (map_add (act e k) (fun a => x (a,z.2)) (fun a => y (a,z.2))) z.1
  map_smul' c x := by
    funext z
    exact congrFun (map_smul (act e k) c (fun a => x (a,z.2))) z.1

def flip (K : Type) [Field K] (d v k : ℕ) :
    (Exc d v k → K) ≃ₗ[K] (Exc v d k → K) where
  toFun := fun x => x ∘ Prod.swap
  invFun := fun x => x ∘ Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flip_wedge (x : Exc d v p → K) (y : Exc d v q → K) :
    flip K d v (p+q) (wedge rfl x y) =
      wedge rfl (flip K d v p x) (flip K d v q y) := by
  funext z
  change wedge rfl x y z.swap = _
  rw [wedge,wedge]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun a => ?_
  have he : inside (Equiv.prodComm _ _ a) z ↔ inside a z.swap := and_comm
  by_cases ha : inside a z.swap
  · rw [dite_eq_left ha,dite_eq_left (he.mpr ha)]
    rw [crossings,crossings,add_comm (invCount _ _)]
    rfl
  · rw [dite_eq_right ha,dite_eq_right (mt he.mp ha)]

theorem wedge_column (x : Exc d v p → K) (y : Exc d v q → K) (z : Occ v (p+q)) :
    (fun i => wedge rfl x y (i,z)) =
      ∑ a : Occ v p, if h : a.val ⊆ z.val then
        (-1 : K)^invCount a.val (diff a z h).val •
          product (fun i => x (i,a)) (fun j => y (j,diff a z h)) else 0 := by
  funext i
  rw [wedge,Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split
  · rename_i h
    rw [Pi.smul_apply,smul_eq_mul,product,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rename_i hj
      rw [dite_eq_left (show j.val ⊆ i.val from hj.1)]
      rw [crossings, pow_add, mul_assoc,mul_left_comm]
      rfl
    · rename_i hj
      rw [dite_eq_right (fun h' => hj ⟨h',h⟩), mul_zero]
  · rename_i h
    rw [Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [dite_eq_right (fun e => h e.2)]

theorem left_wedge (e : Space K d ≃ₗ[K] Space K d) (x : Exc d v p → K) (y : Exc d v q → K) :
    left e v (p+q) (wedge rfl x y) = wedge rfl (left e v p x) (left e v q y) := by
  funext z
  have he : act e (p+q) (fun i => wedge rfl x y (i,z.2)) =
      (fun i => wedge rfl (left e v p x) (left e v q y) (i,z.2)) := by
    rw [wedge_column,wedge_column,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    split
    · rw [map_smul,act_product]
      rfl
    · exact map_zero _
  exact congrFun he z.1

end FormalChemResearch.CCSD.GL
