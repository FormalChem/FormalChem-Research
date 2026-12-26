module

public import FormalChemResearch.CoupledCluster.SD.Shift

@[expose] public section


noncomputable section
open Set.powersetCard

namespace FormalChemResearch.CCSD

variable {d p q : ℕ}

theorem shuffle_sign (a : Occ d p) (b : Occ d q) (h : Disjoint a.val b.val) :
    (permOfDisjoint (s := a) (t := b) h).sign = (-1 : ℤˣ)^invCount a.val b.val := by
  let σ := permOfDisjoint (s := a) (t := b) h
  let A := orderIsoOfFin (s := a)
  let B := orderIsoOfFin (s := b)
  let U := orderIsoOfFin (disjUnion (s:=a) (t:=b) h)
  have ha (i : Fin p) : (U (σ (i.castAdd q))).val = (A i).val := by
    unfold σ permOfDisjoint
    rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.trans_apply]
    change (U (U.symm _)).val = _
    rw [U.apply_symm_apply]
    rfl
  have hb (i : Fin q) : (U (σ (i.natAdd p))).val = (B i).val := by
    unfold σ permOfDisjoint
    rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.trans_apply]
    change (U (U.symm _)).val = _
    rw [U.apply_symm_apply]
    rfl
  have hlt (i j) : σ i < σ j ↔ (U (σ i)).val < (U (σ j)).val := U.lt_iff_lt.symm
  let f (i j : Fin (p+q)) := if σ i < σ j then (1 : ℤˣ) else -1
  have hp (i : Fin p) :
      (∏ j ∈ Finset.Ioi (i.castAdd q), f (i.castAdd q) j) =
        (-1 : ℤˣ) ^ (b.val.filter (· < (A i).val)).card := by
    have he : Finset.Ioi (i.castAdd q) = Finset.univ.filter (i.castAdd q < ·) := by ext; simp
    rw [he,Finset.prod_filter,Fin.prod_univ_add]
    have hz : (∏ j : Fin p, if i.castAdd q < j.castAdd q then f (i.castAdd q) (j.castAdd q) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      split
      · rename_i hij
        unfold f
        rw [ite_eq_left ((hlt _ _).mpr (by rw [ha,ha]; exact A.strictMono hij))]
      · rfl
    rw [hz,one_mul,← Finset.prod_const,Finset.prod_filter,← Finset.prod_finset_coe _ b.val]
    refine Fintype.prod_equiv B.toEquiv _ _ fun j => ?_
    rw [ite_eq_left (by change i.val < p + j.val; omega : i.castAdd q < j.natAdd p)]
    unfold f
    simp only [hlt,ha,hb]
    have hn : (A i).val ≠ (B j).val := fun e =>
      Finset.disjoint_left.mp h (A i).property (e.symm ▸ (B j).property)
    rcases lt_or_gt_of_ne hn with ht | ht <;> simp [ht,ht.not_gt]
  have hq (i : Fin q) : (∏ j ∈ Finset.Ioi (i.natAdd p), f (i.natAdd p) j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [Finset.mem_Ioi] at hj
    change p + i.val < j.val at hj
    obtain ⟨u,rfl⟩ : ∃ u : Fin q, j = u.natAdd p := ⟨⟨j.val-p,by omega⟩, by ext; simp; omega⟩
    unfold f
    rw [ite_eq_left ((hlt _ _).mpr (by rw [hb,hb]; exact B.strictMono (by change p + i.val < p + u.val at hj; omega)))]
  change σ.sign = _
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_add]
  change (∏ i : Fin p, ∏ j ∈ Finset.Ioi (i.castAdd q), f (i.castAdd q) j) *
    (∏ i : Fin q, ∏ j ∈ Finset.Ioi (i.natAdd p), f (i.natAdd p) j) = _
  simp_rw [hp,hq]
  rw [Finset.prod_const_one,mul_one,Finset.prod_pow_eq_pow_sum,invCount,CoupledCluster.inversions,
    ← Finset.sum_finset_coe _ a.val]
  exact congrArg ((-1:ℤˣ)^·) (Fintype.sum_equiv A.toEquiv _ _ fun _ => rfl)

end FormalChemResearch.CCSD
