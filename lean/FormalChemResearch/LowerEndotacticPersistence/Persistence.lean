module

public import FormalChemResearch.LowerEndotacticPersistence.Drift
public import FormalChemResearch.LowerEndotacticPersistence.Minimum

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Filter Set Topology MeasureTheory LowerEndotacticPersistence.Affine
open scoped Classical
variable {n : ℕ} {R : Type*} [Fintype R] {x : ℝ → Vec n}

theorem first_contact {ε T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 T))
    (h0 : ∀ i, ε < x 0 i) {i} (hi : x T i ≤ ε) :
    ∃ τ ≥ (0 : ℝ), (∀ t ∈ Icc 0 τ, ∀ j, ε ≤ x t j) ∧ ∃ j, x τ j = ε := by
  let B := ⋃ j, {t ∈ Icc 0 T | x t j ≤ ε}
  have mem (t) : t ∈ B ↔ ∃ j, t ∈ Icc 0 T ∧ x t j ≤ ε := mem_iUnion
  have cl : IsClosed B := isClosed_iUnion_of_finite fun j =>
    isClosed_Icc.isClosed_le (hc j) continuousOn_const
  obtain ⟨τ,hτ,hm⟩ := (isCompact_Icc.of_isClosed_subset cl
    (fun t ht => ((mem t).mp ht).choose_spec.1)).exists_isLeast
      ⟨T,(mem T).mpr ⟨i,⟨hT,le_rfl⟩,hi⟩⟩
  obtain ⟨j,hj,hle⟩ := (mem τ).mp hτ
  have low (t) (ht : t ∈ Icc 0 τ) (k) : ε ≤ x t k := by
    by_contra! bad
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht.2.trans hj.2)
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' ht.1 ((hc k).mono sub)
      (show ε ∈ Icc (x t k) (x 0 k) from ⟨bad.le,(h0 k).le⟩)
    have ts := ht.2.trans (hm ((mem s).mpr ⟨k,sub hs,eq.le⟩))
    exact bad.ne ((hs.2.antisymm ts) ▸ eq : x t k = ε)
  exact ⟨τ,hj.1,low,j,hle.antisymm (low τ ⟨hj.1,le_rfl⟩ j)⟩

theorem score_point (M h : ℝ) (p : Vec n) (L : Plane n) :
    score M h L (point M h p) = M * L.eval h p := by
  simp only [score,dotProduct,point,Plane.eval,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem uniform_persistence_of_lowerEndotactic_caratheodory
    (N : Network (Fin n) R) (hN : N.IsLowerEndotactic)
    {a b M δ : ℝ} (ha : 0 < a) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℝ → R → ℝ) (x : ℝ → Vec n), RateBox a b k →
      N.Solution k x → (∀ i, δ ≤ x 0 i) → (∀ t ≥ 0, ∀ i, x t i ≤ M) →
      ∀ t ≥ 0, ∀ i, ε ≤ x t i := by
  choose E he using margin N hN (b := b) ha hM
  obtain ⟨F⟩ := exists_family n E (fun r => (he r).1) 0 le_rfl zero_le_one
  have drift := (eventually_all_finset F.A).mpr fun L _ => (he L.r).2.2
  have init : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ F.A, ∀ i, 0 < L.r i →
      M * h ^ F.hi < L.r i * δ := by
    apply (eventually_all_finset F.A).mpr
    intro L _
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < L.r i
    · filter_upwards [smallPower F.gt (div_pos (mul_pos hi hδ) hM)] with h hh _
      rw [Real.rpow_zero,mul_one,lt_div_iff₀ hM,mul_comm] at hh
      exact hh
    exact Eventually.of_forall fun _ bad => (hi bad).elim
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min 1 (δ/M) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min zero_lt_one (div_pos hδ hM)))
  obtain ⟨h,h0,hs,hv,hd,hinit⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from
    self_mem_nhdsWithin).and (small.and (F.valid.and (drift.and init)))).exists
  obtain ⟨h1,hδ'⟩ := lt_min_iff.mp hs
  obtain ⟨hnn,⟨Z,hZ,zr,zc⟩,good⟩ := hv
  have ne : F.A.Nonempty := ⟨Z,hZ⟩
  refine ⟨M*h,mul_pos hM h0,?_⟩
  intro k x hk hx hx0 up T hT i
  have start (j) : M*h < x 0 j := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hM).mp hδ').trans_le (hx0 j)
  by_contra! bad
  obtain ⟨τ,hτ,low,j,hj⟩ := first_contact hT
    (fun j => uIcc_of_le hT ▸ (hx.ac T hT j).continuousOn) start bad.le
  let p (t : ℝ) (l : Fin n) := Real.logb h (x t l / M)
  have recov (t) (ht : 0 ≤ t) : point M h (p t) = x t := by
    ext l
    simp only [point,p,Real.rpow_logb h0 h1.ne (div_pos (hx.pos t ht l) hM),
      mul_div_cancel₀ _ hM.ne']
  have box (t) (ht : t ∈ Icc 0 τ) (l) : p t l ∈ Ioc F.lo 1 := by
    have pos := div_pos (hx.pos t ht.1 l) hM
    constructor
    · exact F.lt.trans_le (Real.logb_nonneg_of_base_lt_one h0 h1 pos
        ((div_le_one hM).mpr (up t ht.1 l)))
    apply (Real.logb_le_iff_le_rpow_of_base_lt_one h0 h1 pos).mpr
    rw [Real.rpow_one,le_div_iff₀ hM,mul_comm]
    exact low t ht l
  let g (L : Plane n) (t : ℝ) := score M h L (x t)
  have approx (t) (ht : t ∈ Icc 0 τ) (L) (hl : L ∈ F.A)
      (act : ∀ K ∈ F.A, g L t ≤ g K t) : ∀ l, |p t l - L.r l| < E L.r := by
    apply good _ (box t ht) L hl
    intro K hK
    apply le_of_mul_le_mul_left _ hM
    rw [← score_point,← score_point,recov t ht.1]
    exact act K hK
  have mono := caratheodory_finset_inf'_monotoneOn hτ ne g
    (fun L _ => ac_score M h L (hx.ac τ hτ)) (by
      filter_upwards [hx.ode,hk.2] with t ode rate ht ht' L hl act
      refine ⟨_,deriv_score M h L (ode ht),?_⟩
      have hb := hd L hl (fun l => (F.bounds L hl l).1) (p t)
        (approx t ⟨ht.le,ht'⟩ L hl act) (k t) (rate ht.le)
      rwa [recov t ht.le] at hb)
  obtain ⟨L,hl,act⟩ := F.A.exists_min_image (fun L => g L 0) ne
  have zero : L.r = 0 := by
    ext l
    apply le_antisymm _ (F.bounds L hl l).1
    by_contra! hp
    have lb := Finset.single_le_sum (f := fun i => L.r i * x 0 i)
      (fun i _ => mul_nonneg (F.bounds L hl i).1 (hx.pos 0 le_rfl i).le) (Finset.mem_univ l)
    have cmp := act Z hZ
    simp only [g,score,zr,dotProduct,zero_mul,Finset.sum_const_zero,zero_add] at cmp
    linarith [mul_le_mul_of_nonneg_left (hx0 l) hp.le,hinit L hl l hp,
      mul_nonneg hM.le (hnn L hl),mul_le_mul_of_nonneg_left zc hM.le]
  have last (K) (hK : K ∈ F.A) : g L τ ≤ g K τ := by
    have eq : g L τ = g L 0 := by simp [g,score,zero]
    rw [eq]
    exact (Finset.le_inf' ne _ act).trans ((mono (left_mem_Icc.mpr hτ)
      (right_mem_Icc.mpr hτ) hτ).trans (Finset.inf'_le _ hK))
  have hclose := approx τ (right_mem_Icc.mpr hτ) L hl last j
  have pj : p τ j = 1 := by
    rw [show p τ j = Real.logb h (x τ j / M) from rfl,hj,mul_div_cancel_left₀ _ hM.ne']
    exact div_self (Real.log_neg h0 h1).ne
  rw [pj,zero,Pi.zero_apply,sub_zero,abs_one] at hclose
  linarith [(he 0).2.1]

end LowerEndotacticPersistence
