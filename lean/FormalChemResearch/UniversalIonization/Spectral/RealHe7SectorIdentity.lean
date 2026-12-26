module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7FreeSectors

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



theorem one3_ground (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (u v : TriH) :
    one3 Z i (P₃ Z i u) v = -((Z:ℂ)^2/2) * ⟪v3 (P₃ Z i u),v3 v⟫_ℂ := by
  have aux (x y : TriH) : one3 Z 0 (P₃ Z 0 x) y =
      -((Z:ℂ)^2/2) * ⟪v3 (P₃ Z 0 x),v3 y⟫_ℂ := by
    obtain ⟨e,he,hw⟩ := orb_1s_weak_nat Z hZ
    obtain ⟨k,hk,_⟩ := putOrb_contract (hyd1s Z) x
    obtain ⟨g,hg,_⟩ := directL_contract (HeSpatial.val k) y
    have hp : P₃ Z 0 x = directH k e := by
      apply v3_injective
      rw [P₃_val,projL_zero,directH_val,he,← putOrb_eq,hk]
    rw [hp,one3_direct Z k e y hg,hw,directH_val,he,hg,ContinuousLinearMap.adjoint_inner_right]
  rw [← one3_turn_zero Z i,turn_P₃,aux,← turn_P₃,turn_val,turn_val,
    LinearIsometry.inner_map_map]

theorem one3_comm (Z : ℕ) (hZ : 1 ≤ Z) (i j : Fin 3) (u v : TriH) :
    one3 Z j (P₃ Z i u) v = one3 Z j u (P₃ Z i v) := by
  by_cases h : i = j
  · subst j
    rw [← one3_herm Z i (P₃ Z i v),one3_ground Z hZ,one3_ground Z hZ,
      map_mul,map_neg,map_div₀,map_pow,map_natCast,map_ofNat,inner_conj_symm,P₃_inner]
  exact one3_comm_other Z hZ i j h u v

theorem free3_comm (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (u v : TriH) :
    free3 Z (P₃ Z i u) v = free3 Z u (P₃ Z i v) :=
  Finset.sum_congr rfl (fun j _ => one3_comm Z hZ i j u v)

theorem one3_add_right (Z : ℕ) (i : Fin 3) (x y z : TriH) :
    one3 Z i x (y+z) = one3 Z i x y + one3 Z i x z := by
  simp only [one3,map_add,inner_add_right,Finset.sum_add_distrib]
  ring

theorem free3_add_right (Z : ℕ) (x y z : TriH) :
    free3 Z x (y+z) = free3 Z x y + free3 Z x z := by
  simp only [free3,one3_add_right,Finset.sum_add_distrib]

theorem free3_herm (Z : ℕ) (x y : TriH) : conj (free3 Z x y) = free3 Z y x := by
  simp only [free3,map_sum,one3_herm]

theorem free3_add_left (Z : ℕ) (x y z : TriH) :
    free3 Z (x+y) z = free3 Z x z + free3 Z y z := by
  rw [← free3_herm,free3_add_right,map_add,free3_herm,free3_herm]

theorem free3_sectors (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v) :
    (free3 Z v v).re = (free3 Z (occ Z 0 v) (occ Z 0 v)).re +
        (free3 Z (occ Z 1 v) (occ Z 1 v)).re + (free3 Z (occ Z 2 v) (occ Z 2 v)).re ∧
    (free3 Z v (occN Z v)).re = (free3 Z (occ Z 1 v) (occ Z 1 v)).re +
      2 * (free3 Z (occ Z 2 v) (occ Z 2 v)).re := by
  apply occupation_split Z hZ hv (fun x y => (free3 Z x y).re)
  · intros; rw [free3_add_right,Complex.add_re]
  · intro x y; rw [← free3_herm,Complex.conj_re]
  · intros; simp only [occN_apply,free3_add_left,free3_add_right,free3_comm Z hZ]


attribute [local irreducible] P₃ Q₃ occ occN one3 free3 triPerm qZ E

private theorem delete_one (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (v : TriH) :
    pairH Z i (Q₃ Z i v) =
      (free3 Z v v).re - (free3 Z v (P₃ Z i v)).re - (one3 Z i v v).re -
      (Z:ℝ)^2/2 * ‖v3 (P₃ Z i v)‖^2 + pairW i (Q₃ Z i v) := by
  have hpq : P₃ Z i (Q₃ Z i v) = 0 := by rw [Q₃_apply,map_sub,P₃_idem Z hZ,sub_self]
  have hf : free3 Z v v = free3 Z v (P₃ Z i v) + free3 Z (Q₃ Z i v) (Q₃ Z i v) := by
    have he := free3_add_right Z v (P₃ Z i v) (Q₃ Z i v)
    rw [← (tri_project Z hZ i v).2.1] at he
    have ht := free3_add_left Z (P₃ Z i v) (Q₃ Z i v) (Q₃ Z i v)
    rw [← (tri_project Z hZ i v).2.1,free3_comm Z hZ,hpq] at ht
    have hz : free3 Z v 0 = 0 := by simp [free3,one3]
    rwa [ht,hz,zero_add] at he
  have ho : one3 Z i v v = one3 Z i (P₃ Z i v) (P₃ Z i v) +
      one3 Z i (Q₃ Z i v) (Q₃ Z i v) := by
    have he := one3_add_right Z i v (P₃ Z i v) (Q₃ Z i v)
    rw [← (tri_project Z hZ i v).2.1,← one3_comm Z hZ i i v v] at he
    have hs : one3 Z i (P₃ Z i v) (Q₃ Z i v) = 0 := by
      rw [one3_comm Z hZ i i,hpq]
      simp [one3]
    have ht (w) : one3 Z i v w = one3 Z i (P₃ Z i v) w + one3 Z i (Q₃ Z i v) w := by
      rw [← one3_herm,← one3_herm Z i w (P₃ Z i v),← one3_herm Z i w (Q₃ Z i v),
        ← map_add,← one3_add_right,← (tri_project Z hZ i v).2.1]
    refine he.trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [one3_comm Z hZ i i v v,one3_comm Z hZ i i v (P₃ Z i v),P₃_idem Z hZ]
    · exact (ht _).trans (by rw [hs,zero_add])
  rw [one3_ground Z hZ,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at ho
  have hr := congrArg Complex.re ho
  have hc : -((Z:ℂ)^2/2) * (‖v3 (P₃ Z i v)‖:ℂ)^2 =
      ((-((Z:ℝ)^2/2) * ‖v3 (P₃ Z i v)‖^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc,Complex.add_re,Complex.ofReal_re] at hr
  have hr' := congrArg Complex.re hf
  rw [Complex.add_re] at hr'
  unfold pairH
  linarith only [hr,hr']

theorem remove_identity_Z (Z : ℕ) (hZ : 1 ≤ Z) (η : TriH) (ha : alt η) :
    qZ Z η + E Z 2 * ‖v3 η‖^2 - reserve Z η - (∑ i, pairH Z i (Q₃ Z i η))/3 =
      ∑ n : Fin 3, ((1 + (n.val:ℝ))/3 * (free3 Z (occ Z n.val η) (occ Z n.val η)).re +
        (Z:ℝ)^2/2 * n.val/3 * ‖v3 (occ Z n.val η)‖^2) := by
  have hq := free3_eq Z η
  rw [remove_energy Z hZ] at hq
  have hs : (∑ i, (free3 Z η (P₃ Z i η)).re) = (free3 Z η (occN Z η)).re := by
    rw [Fin.sum_univ_three,occN_apply,free3_add_right,free3_add_right,Complex.add_re,Complex.add_re]
  have ht : (∑ i, (one3 Z i η η).re) = (free3 Z η η).re := by rw [free3,Complex.re_sum]
  have hw := (occ_mass_split Z hZ ha).2
  obtain ⟨hf,hg⟩ := free3_sectors Z hZ ha
  conv_rhs => rw [Fin.sum_univ_three]
  simp only [reserve,delete_one Z hZ,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,hs,ht,occ_mass_proj Z hZ,hw] at hq ⊢
  norm_num [show (2:Fin 3).val = 2 from rfl]
  linarith only [hq,hf,hg]

theorem remove_identity (η : TriH) (ha : alt η) :
    qZ 2 η + E 2 2 * ‖v3 η‖^2 - reserve 2 η - (∑ i, pairH 2 i (Q₃ 2 i η))/3 =
      ∑ n : Fin 3, ((1 + (n.val:ℝ))/3 * (qZ 2 (occ 2 n.val η) +
        E 2 2 * ‖v3 (occ 2 n.val η)‖^2 - ∑ i, pairW i (occ 2 n.val η)) +
        2 * (n.val:ℝ)/3 * ‖v3 (occ 2 n.val η)‖^2) := by
  rw [remove_identity_Z 2 (by decide) η ha]
  apply Finset.sum_congr rfl
  intro n _
  rw [free3_eq]
  norm_num

end
end AtomicIonization.Unconditional
