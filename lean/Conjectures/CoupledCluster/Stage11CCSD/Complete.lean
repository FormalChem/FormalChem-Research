import Conjectures.CoupledCluster.Stage11CCSD.Strata
import Conjectures.CoupledCluster.Stage11CCSD.FibreEquation
import Conjectures.CoupledCluster.Stage11CCSD.LocalGeometryBridge
import Conjectures.CoupledCluster.Stage11CCSD.Z511X0
import Conjectures.CoupledCluster.Stage11CCSD.Z511X6

/-! CCSD complete intersections and the two integral Z(5,11) certificates. -/

noncomputable section
open MvPolynomial

namespace W4_CoupledCluster.Stage11CCSD

variable (K : Type) [Field K] {d v : ℕ}

def singlesSubspace (d v : ℕ) : Submodule K (Var d v → K) where
  carrier := singlesOff K d v
  zero_mem' _ := rfl
  add_mem' := by intro x y hx hy a; rw [Pi.add_apply,hx a,hy a,zero_add]
  smul_mem' := by intro c x hx a; rw [Pi.smul_apply,hx a,smul_zero]

theorem singlesSubspace_finrank (d v : ℕ) :
    Module.finrank K (singlesSubspace K d v) = d.choose 2 * v.choose 2 := by
  let e : (singlesSubspace K d v) ≃ₗ[K] (Exc d v 2 → K) :=
    { toFun x := x.val ∘ Sum.inr
      invFun y := ⟨Sum.elim (fun _ => 0) y, fun _ => rfl⟩
      left_inv x := by
        apply Subtype.ext
        funext i
        cases i with
        | inl a => exact (x.property a).symm
        | inr _ => rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [e.finrank_eq,Module.finrank_pi,card_exc]

private def eye3 (i : Exc 3 3 1) : ℤ := if i.1 = i.2 then 1 else 0

private theorem eye3_cube :
    wedge rfl eye3 (wedge rfl eye3 eye3) full33 = 6 := by decide +kernel

variable [CharZero K]

theorem ccsd_33_totalDegree : (exterior K 3 3 3 full33).totalDegree = 3 := by
  let p := exterior K 3 3 3 full33
  have h (m) (hm : m ∈ p.support) : Finsupp.weight weight m = 3 :=
    exterior_weighted K 3 full33 (mem_support_iff.mp hm)
  apply le_antisymm
  · change p.totalDegree ≤ 3
    rw [totalDegree, Finset.sup_le_iff]
    intro m hm
    refine le_trans ?_ (h m hm).le
    rw [Finsupp.weight_apply]
    apply Finset.sum_le_sum
    intro a _
    cases a <;> simp [weight,Nat.mul_two]
  · let s := Int.castRingHom K ∘ eye3
    let x : Var 3 3 → K := Sum.elim s (fun _ => 0)
    have hx : eval x p = 1 := by
      have he : eval x ∘ S K = s := by funext; simp [S,x]
      have hy : eval x ∘ centered K = ((3:K)⁻¹ * 2⁻¹) • wedge rfl s s := by
        funext b
        rw [Function.comp_apply,centered,map_sub,map_mul,eval_C,dividedSquare,map_mul,eval_C,
          map_wedge,he,D,eval_X]
        simp [x,mul_assoc]
      have h6 := congrArg (Int.castRingHom K) eye3_cube
      have hs : Int.castRingHom K ∘ wedge rfl eye3 eye3 = wedge rfl s s := by
        funext b
        rw [Function.comp_apply,map_wedge]
      rw [map_wedge,hs,map_ofNat] at h6
      unfold p
      rw [exterior_three,map_wedge,he,hy]
      change multiplySingle s (((3:K)⁻¹ * 2⁻¹) • wedge rfl s s) full33 = 1
      rw [map_smul,Pi.smul_apply,smul_eq_mul,
        show multiplySingle s (wedge rfl s s) full33 = 6 from h6]
      norm_num
    by_contra! hn
    have hz : eval x p = 0 := by
      rw [MvPolynomial.eval_eq]
      apply Finset.sum_eq_zero
      intro m hm
      by_cases hu : ∃ b, Sum.inr b ∈ m.support
      · obtain ⟨b,hb⟩ := hu
        rw [Finset.prod_eq_zero hb, mul_zero]
        exact zero_pow (Finsupp.mem_support_iff.mp hb)
      have he : Finsupp.weight weight m = m.sum (fun _ e => e) := by
        rw [Finsupp.weight_apply]
        apply Finset.sum_congr rfl
        intro a ha
        cases a with
        | inl i => simp [weight]
        | inr b => exact (hu ⟨b,ha⟩).elim
      exact (hn.not_ge ((h m hm).symm.le.trans (he.le.trans (le_totalDegree hm)))).elim
    exact one_ne_zero (hx.symm.trans hz)

theorem singles_off_positive (hd : 3 ≤ d) (hv : d ≤ v) :
    0 < krullDim (singlesOff K d v ∩ ccsdZeroLocus K d v) := by
  classical
  have hcard : 0 < Fintype.card (Exc d v 2) := by
    rw [card_exc]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hcard
  let f : Var d v → MvPolynomial Unit K := fun i => if i = Sum.inr b then X () else 0
  have h := krullDim_param K f (fun _ => Sum.inr b) (by intro i; simp [f])
  rw [Fintype.card_unit] at h
  rw [ccsd_singles_off_eq_ccd]
  apply lt_of_lt_of_le (show 0 < _ from h.symm ▸ Nat.one_pos)
  apply krullDim_mono
  rintro _ ⟨y,rfl⟩
  refine ⟨fun a => by simp [f],fun z => ?_⟩
  unfold wedge
  apply Finset.sum_eq_zero
  intro a _
  split
  · rename_i ha
    have hne : rest a z ha (show 4=2+2 from rfl) ≠ a := by
      intro he
      have hh : Disjoint a.1.val (rest a z ha (show 4=2+2 from rfl)).1.val := Finset.disjoint_sdiff
      rw [he,disjoint_self] at hh
      have e := a.1.property
      rw [hh] at e
      simp at e
    by_cases e : a = b
    · subst b; simp [f,hne]
    · simp [f,e]
  · rfl

theorem ccsd_strict_excess_outside_four [IsAlgClosed K]
    (hd : 3 ≤ d) (hv : d ≤ v) (h : (d,v) ∉ ciPairs) :
    ccsdVars d v - ccsdEqs d v < krullDim (ccsdZeroLocus K d v) ∧
      ∃ P ∈ (ccsdIdeal K d v).minimalPrimes,
        ccsdVars d v - ccsdEqs d v < krullDim (zeroLocus K P) := by
  have hh := singles_off_lower K d v
  have ht := triples_dominate hd hv h
  have hq := triples_quads_le hd hv
  have hn := singles_off_positive K hd hv
  have he : ccsdVars d v - ccsdEqs d v < krullDim (singlesOff K d v ∩ ccsdZeroLocus K d v) :=
    by omega
  exact ⟨he.trans_le (krullDim_mono Set.inter_subset_right), (ccsd_excess_of_singles_off K he).2⟩

theorem ccsd_krullDim_iff_in_four [IsAlgClosed K] (d v : ℕ) (hd : 3 ≤ d) (hv : d ≤ v) :
    krullDim (ccsdZeroLocus K d v) = ccsdVars d v - ccsdEqs d v ↔ (d,v) ∈ ciPairs := by
  constructor
  · intro he
    by_contra hn
    exact (ccsd_strict_excess_outside_four K hd hv hn).1.ne he.symm
  · intro h
    have he := (ccsd_complete_intersection_iff_in_four K d v hd hv).mpr h
    unfold IsCompleteIntersection at he
    omega

end W4_CoupledCluster.Stage11CCSD
