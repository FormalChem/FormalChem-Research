module

public import FormalChemResearch.LowerEndotacticPersistence.Levels

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence.Affine
open Filter Set Topology
open scoped Classical

variable {n : ℕ}
structure Family (E : Vec n → ℝ) (a : ℝ) where
  A : Finset (Plane n)
  lo : ℝ
  hi : ℝ
  lt : lo < a
  gt : a < hi
  bounds : ∀ L ∈ A, ∀ i, L.r i ∈ Icc a 1
  zero : ∃ L ∈ A, ∀ h, L.c h = 0
  valid : ∀ᶠ h : ℝ in 𝓝[>] 0,
    (∀ L ∈ A, 0 ≤ L.c h) ∧
    (∃ L ∈ A, L.r = (fun _ => a) ∧ L.c h ≤ h ^ hi) ∧
    ∀ p, (∀ i, p i ∈ Ioc lo 1) → Good E A h p

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def lift (t : ℝ) (L : Plane n) (σ : Perm (n+1)) : Plane (n+1) :=
  ⟨Fin.cons t L.r ∘ σ.symm, L.c⟩

theorem eval_lift (t : ℝ) (L : Plane n) (σ : Perm (n+1)) (h : ℝ) (p : Vec (n+1)) :
    (lift t L σ).eval h p = t * h ^ p (σ 0) + L.eval h (fun i => p (σ i.succ)) := by
  unfold Plane.eval
  rw [← Equiv.sum_comp σ, Fin.sum_univ_succ]
  simp [lift,add_assoc]

/-- Swapping a smallest exponent into the frozen position cannot raise the cost.
If the original plane minimizes, this exchange preserves its slope. -/
theorem exchange (t : ℝ) (L : Plane n) (σ : Perm (n+1)) {h : ℝ} (hh : 0 < h)
    (h1 : h < 1) (p : Vec (n+1)) (j : Fin (n+1)) (hj : p (σ j) < p (σ 0))
    (lb : ∀ i, t ≤ L.r i)
    (hmin : (lift t L σ).eval h p ≤ (lift t L ((Equiv.swap 0 j).trans σ)).eval h p) :
    lift t L σ = lift t L ((Equiv.swap 0 j).trans σ) := by
  let r : Vec (n+1) := Fin.cons t L.r
  have jr : t ≤ r j := by
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa [r] using lb i
  have ne : j ≠ 0 := by rintro rfl; exact lt_irrefl _ hj
  have eq : r j = r 0 := by
    have r0 : r 0 = t := rfl
    rw [r0]
    apply le_antisymm _ jr
    by_contra! bad
    have pow := Real.rpow_lt_rpow_of_exponent_gt hh h1 hj
    let τ := Equiv.swap 0 j
    have cmp : (∑ i, r i * h ^ p (σ i)) ≤ ∑ i, r i * h ^ p (σ (τ i)) := by
      unfold Plane.eval at hmin
      rw [← Equiv.sum_comp σ, ← Equiv.sum_comp (τ.trans σ)
        (fun i => (lift t L (τ.trans σ)).r i * h ^ p i)] at hmin
      simpa [lift,τ,r] using hmin
    have rest : (∑ i ∈ (Finset.univ.erase 0).erase j, r i * h ^ p (σ i)) =
        ∑ i ∈ (Finset.univ.erase 0).erase j, r i * h ^ p (σ (τ i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_erase] at hi
      rw [show τ i = i from Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
    simp only [← Finset.univ.sum_erase_add _ (Finset.mem_univ (0 : Fin (n+1))),
      ← (Finset.univ.erase (0 : Fin (n+1))).sum_erase_add _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩),
      rest, τ, Equiv.swap_apply_left,Equiv.swap_apply_right,r0] at cmp
    nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr pow)]
  suffices r ∘ σ.symm = r ∘ ((Equiv.swap 0 j).trans σ).symm by
    exact congrArg (fun v => Plane.mk v L.c) this
  ext i
  simp only [Function.comp_apply,Equiv.symm_trans_apply,Equiv.symm_swap]
  by_cases h0 : σ.symm i = 0
  · simp [h0,eq]
  by_cases hj' : σ.symm i = j
  · simp [hj',eq]
  rw [Equiv.swap_apply_of_ne_of_ne h0 hj']

theorem localFamily (E : Vec (n+1) → ℝ) (hE : ∀ r, 0 < E r)
    {t : ℝ} (ht : t ≤ 1)
    (ih : ∀ D : Vec n → ℝ, (∀ r, 0 < D r) → Nonempty (Family D t)) :
    Nonempty (Patch E t t) := by
  let D (r : Vec n) := Finset.univ.inf' Finset.univ_nonempty
    (fun σ : Perm (n+1) => E (Fin.cons t r ∘ σ.symm))
  obtain ⟨F⟩ := ih D fun r => (Finset.lt_inf'_iff _).mpr fun _ _ => hE _
  let A := (F.A ×ˢ (Finset.univ : Finset (Perm (n+1)))).image
    (fun z => lift t z.1 z.2)
  have mem (L) (hl : L ∈ F.A) (σ : Perm (n+1)) : lift t L σ ∈ A :=
    Finset.mem_image.mpr ⟨(L,σ),Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩,rfl⟩
  have repr (K) (hk : K ∈ A) : ∃ L ∈ F.A, ∃ σ, K = lift t L σ := by
    obtain ⟨⟨L,σ⟩,hz,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨L,(Finset.mem_product.mp hz).1,σ,rfl⟩
  obtain ⟨Z,hz,hZ⟩ := F.zero
  have hn : A.Nonempty := ⟨_,mem Z hz 1⟩
  let ε := A.inf' hn fun K => E K.r
  have he : 0 < ε := (Finset.lt_inf'_iff _).mpr fun _ _ => hE _
  refine ⟨⟨A,max F.lo (t-ε),min F.hi (t+ε),max_lt F.lt (by linarith),
    lt_min F.gt (by linarith),?_,⟨_,mem Z hz 1,hZ⟩,?_⟩⟩
  · intro K hk
    obtain ⟨L,hl,σ,rfl⟩ := repr K hk
    refine ⟨fun i => ?_,σ 0,by simp [lift]⟩
    simp only [lift,Function.comp_apply]
    cases σ.symm i using Fin.cases with
    | zero => simpa using ht
    | succ j => simpa using F.bounds L hl j
  filter_upwards [F.valid,self_mem_nhdsWithin,
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 from nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one))]
    with h hv h0 h1
  obtain ⟨nonneg,⟨X,hX,xr,xc⟩,good⟩ := hv
  have hh : 0 < h := h0
  have cheap : ∃ K ∈ A, K.r = (fun _ => t) ∧ K.c h ≤ h ^ min F.hi (t+ε) := by
    refine ⟨_,mem X hX 1,?_,xc.trans (Real.rpow_le_rpow_of_exponent_ge hh h1.le (min_le_left ..))⟩
    ext i
    change (Fin.cons t X.r : Vec (n+1)) i = t
    cases i using Fin.cases <;> simp [xr]
  refine ⟨?_,by simpa using cheap,cheap,?_⟩
  · intro K hk
    obtain ⟨L,hl,σ,rfl⟩ := repr K hk
    exact nonneg L hl
  intro p b hb top near K hk act
  obtain ⟨L,hl,σ,rfl⟩ := repr K hk
  obtain ⟨i,hi⟩ := hb.2
  have align : ∃ τ, lift t L σ = lift t L τ ∧ p (τ 0) = b := by
    rcases (hb.1 (σ 0)).eq_or_lt with heq | hlt
    · exact ⟨σ,rfl,heq.symm⟩
    let j := σ.symm i
    have hj : p (σ j) = b := by simp [j,hi]
    exact ⟨_,exchange t L σ hh h1 p j (hj.trans_lt hlt) (fun k => (F.bounds L hl k).1)
      (act _ (mem L hl _)),by simpa using hj⟩
  obtain ⟨τ,eq,hτ⟩ := align
  rw [eq] at act hk ⊢
  have low := (max_lt_iff.mp near.1)
  have upper := (lt_min_iff.mp near.2).2
  have tail := good (fun j => p (τ j.succ))
    (fun j => ⟨low.1.trans_le (hb.1 _),top _⟩) L hl (by
      intro J hJ
      have hc := act _ (mem J hJ τ)
      rwa [eval_lift,eval_lift,add_le_add_iff_left] at hc)
  intro k
  obtain ⟨j,rfl⟩ := τ.surjective k
  cases j using Fin.cases with
  | zero =>
    have he' : ε ≤ E (lift t L τ).r := Finset.inf'_le _ hk
    apply lt_of_lt_of_le _ he'
    simp [lift,hτ,abs_lt]
    constructor <;> linarith
  | succ j =>
    have he' : D L.r ≤ E (lift t L τ).r := Finset.inf'_le _ (Finset.mem_univ τ)
    apply lt_of_lt_of_le _ he'
    simpa [lift] using tail j

theorem exists_family (n : ℕ) (E : Vec n → ℝ) (hE : ∀ r, 0 < E r)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : Nonempty (Family E a) := by
  induction n generalizing a with
  | zero =>
    let L : Plane 0 := ⟨fun _ => a,fun _ => 0⟩
    refine ⟨⟨{L},a-1,a+1,by linarith,by linarith,fun _ _ i => Fin.elim0 i,
      ⟨L,by simp,fun _ => rfl⟩,?_⟩⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ⟨by simp [L],⟨L,by simp,rfl,(Real.rpow_pos_of_pos (show 0 < h from hh) _).le⟩,
      fun _ _ _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨P⟩ := chain (E := E) ha ha1 fun t ht =>
      localFamily E hE ht.2 fun D hD => ih D hD t (ha.trans ht.1) ht.2
    refine ⟨⟨P.A,P.left,a+(P.right-1),P.lt,by linarith [P.gt],
      fun L hL => (P.bounds L hL).1,P.zero,?_⟩⟩
    filter_upwards [P.valid] with h hv
    refine ⟨hv.1,hv.2.1,fun p hp => ?_⟩
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image p Finset.univ_nonempty
    exact hv.2.2.2 p (p i) ⟨fun j => hi j (Finset.mem_univ _),i,rfl⟩
      (fun j => (hp j).2) ⟨(hp i).1,(hp i).2.trans_lt P.gt⟩

end LowerEndotacticPersistence.Affine
