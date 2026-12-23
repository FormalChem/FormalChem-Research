import Conjectures.LowerEndotacticPersistence.Examples.Bounds3D

namespace LowerEndotacticPersistence
open Set Filter Topology Metric
open GAC.Persistence (PositiveState contDiff_one_massAction locallyLipschitz_massAction)

noncomputable section

def SeedSolution (T : ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  0 < T ∧ u 0 = ![1,1,4] ∧ ∀ t ∈ Ico 0 T, HasDerivAt u (field3D (u t)) t

def MaximalSeedSolution (T : ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  SeedSolution T u ∧ (∀ t ∈ Ico 0 T, PositiveState (u t)) ∧
    ∀ S v, SeedSolution S v → (∀ t ∈ Ico 0 S, PositiveState (v t)) →
      EqOn v u (Ico 0 T) → S ≤ T

variable {T S : ℝ} {u v : ℝ → Fin 3 → ℝ}

private theorem positive (h : SeedSolution T u) (t : ℝ) (ht : t ∈ Ico 0 T) :
    PositiveState (u t) := by
  have h0 : ∀ i, (1:ℝ)/2 < u 0 i := by
    rw [h.2.1]
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val]
  intro i
  exact lt_trans (by norm_num : (0:ℝ) < 1/2) (blowup3D_lower_box ht.1
    (fun s hs => h.2.2 s ⟨hs.1,hs.2.trans_lt ht.2⟩) (by norm_num) (by norm_num) h0 i)

private theorem time_bound (h : SeedSolution T u) : T ≤ 1/4 := by
  by_contra! hT
  have sub : Icc 0 (1/4 : ℝ) ⊆ Ico 0 T := fun _ ht => ⟨ht.1,ht.2.trans_lt hT⟩
  have hz : u 0 2 = 4 := congrFun h.2.1 2
  have hb := (blowup3D_z_growth (by norm_num : (0:ℝ) ≤ 1/4)
    (fun t ht => h.2.2 t (sub ht)) (fun t ht => positive h t (sub ht)) (by linarith)).2
  rw [hz] at hb
  norm_num at hb

private theorem agree {a b : ℝ} (hab : a ≤ b) (ha : u a = v a)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (field3D (u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (field3D (v t)) t) : u b = v b := by
  have cu : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn cu).union
    (isCompact_Icc.image_of_continuousOn cv)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (locallyLipschitz_massAction blowup3DNatNetwork blowup3DRates).locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field3D)
    (s := fun _ => u '' Icc a b ∪ v '' Icc a b) (fun _ _ => hK) cu
    (fun t ht => (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) cv
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) ha (right_mem_Icc.mpr hab)

private theorem same (h : SeedSolution T u) (k : SeedSolution S v)
    {t : ℝ} (ht : 0 ≤ t) (htT : t < T) (htS : t < S) : u t = v t :=
  agree ht (h.2.1.trans k.2.1.symm)
    (fun s hs => h.2.2 s ⟨hs.1,hs.2.trans_lt htT⟩)
    (fun s hs => k.2.2 s ⟨hs.1,hs.2.trans_lt htS⟩)

private theorem smooth (x : Fin 3 → ℝ) : ContDiffAt ℝ 1 field3D x :=
  (contDiff_one_massAction _ _).contDiffAt

theorem blowup3D_exists_maximal : ∃ T u, MaximalSeedSolution T u := by
  obtain ⟨v,hv,e,he,dv⟩ :=
    (smooth ![1,1,4]).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have k : SeedSolution e v := ⟨he,hv,fun t ht => dv t ⟨by linarith [ht.1], by simpa using ht.2⟩⟩
  let A := {s | ∃ w, SeedSolution s w}
  have ne : A.Nonempty := ⟨e,v,k⟩
  have bd : BddAbove A := ⟨1/4,fun _ ⟨_,h⟩ => time_bound h⟩
  let R := sSup A
  have hr : 0 < R := he.trans_le (le_csSup bd (show e ∈ A from ⟨v,k⟩))
  have pick (t : ℝ) : ∃ s w, SeedSolution s w ∧ (t < R → t < s) := by
    by_cases h : t < R
    · obtain ⟨s,⟨w,hw⟩,hs⟩ := exists_lt_of_lt_csSup ne h
      exact ⟨s,w,hw,fun _ => hs⟩
    exact ⟨e,v,k,fun ht => (h ht).elim⟩
  choose s w hw hs using pick
  let x := fun t => if t ≤ 0 then v t else w t t
  have eq {b : ℝ} {y : ℝ → Fin 3 → ℝ} (hy : SeedSolution b y)
      {t : ℝ} (ht : 0 ≤ t) (htb : t < b) (htr : t < R) : x t = y t := by
    dsimp [x]
    split
    · next h => exact same k hy ht (h.trans_lt he) htb
    · exact same (hw t) hy ht (hs t htr) htb
  have sol : SeedSolution R x := by
    refine ⟨hr,by simp [x,hv],?_⟩
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      have ev : x =ᶠ[𝓝 0] v := by
        filter_upwards [Iio_mem_nhds he, Iio_mem_nhds hr] with r hre hrr
        by_cases h : r ≤ 0
        · simp [x,h]
        exact eq k (le_of_not_ge h) hre hrr
      rw [ev.eq_of_nhds]
      exact (k.2.2 0 ⟨le_rfl,he⟩).congr_of_eventuallyEq ev
    · have ev : x =ᶠ[𝓝 t] w t := by
        filter_upwards [Ioo_mem_nhds h (hs t ht.2), Iio_mem_nhds ht.2] with r hri hrr
        exact eq (hw t) hri.1.le hri.2 hrr
      rw [ev.eq_of_nhds]
      exact ((hw t).2.2 t ⟨h.le,hs t ht.2⟩).congr_of_eventuallyEq ev
  exact ⟨R,x,sol,positive sol,fun S y hy _ _ => le_csSup bd (show S ∈ A from ⟨y,hy⟩)⟩

/-- Restart near a cluster point with a common existence time. Uniqueness
on the overlap gives a two-sided derivative at the old endpoint. -/
private theorem no_cluster (h : MaximalSeedSolution T u) (p : Fin 3 → ℝ)
    (hc : MapClusterPt p (𝓝[<] T) u) : False := by
  obtain ⟨e,he,a,r,L,K,hr,pl⟩ := IsPicardLindelof.of_contDiffAt_one (smooth p)
  have freq : ∃ᶠ t in 𝓝[<] T, u t ∈ closedBall p (r : ℝ) :=
    hc.frequently (closedBall_mem_nhds _ (by exact_mod_cast hr))
  obtain ⟨s,hus,hs,hs'⟩ := (freq.and_eventually
    (Filter.Eventually.and (Ioo_mem_nhdsLT h.1.1 : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T)
      (Ioo_mem_nhdsLT (sub_lt_self T he) : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T-e) T))).exists
  obtain ⟨v,hv,dv⟩ := (pl s).exists_eq_forall_mem_Icc_hasDerivWithinAt hus
  have hT : T < s + e := by linarith [hs'.1]
  have d (t : ℝ) (ht : s ≤ t) (ht' : t < s + e) : HasDerivAt v (field3D (v t)) t := by
    have hl : s-e < t := by linarith
    exact (dv t ⟨hl.le,ht'.le⟩).hasDerivAt (Icc_mem_nhds hl ht')
  let w := fun t => if t < T then u t else v t
  have hw : SeedSolution (s+e) w := by
    refine ⟨h.1.1.trans hT,by simp [w,h.1.1,h.1.2.1],?_⟩
    intro t ht
    by_cases lt : t < T
    · have ev : w =ᶠ[𝓝 t] u := by
        filter_upwards [Iio_mem_nhds lt] with x hx
        exact ite_eq_left hx
      rw [ev.eq_of_nhds]
      exact (h.1.2.2 t ⟨ht.1,lt⟩).congr_of_eventuallyEq ev
    have hst := hs.2.trans_le (le_of_not_gt lt)
    have ev : w =ᶠ[𝓝 t] v := by
      filter_upwards [Ioi_mem_nhds hst] with x hx
      change s < x at hx
      dsimp [w]
      split
      · next hxt =>
        exact agree hx.le hv.symm
          (fun y hy => h.1.2.2 y ⟨hs.1.le.trans hy.1,hy.2.trans_lt hxt⟩)
          (fun y hy => d y hy.1 (hy.2.trans_lt (hxt.trans hT)))
      · rfl
    rw [ev.eq_of_nhds]
    exact (d t hst.le ht.2).congr_of_eventuallyEq ev
  exact hT.not_ge (h.2.2 _ w hw (positive hw) (fun t ht => ite_eq_left ht.2))

theorem blowup3D_explosion (h : MaximalSeedSolution T u) :
    T ≤ 1/4 ∧ Tendsto (fun t => u t 2) (𝓝[<] T) atTop := by
  refine ⟨time_bound h.1, tendsto_atTop.mpr ?_⟩
  intro b
  have zge (t : ℝ) (ht : t ∈ Ico 0 T) : 3 ≤ u t 2 := by
    have h0 : 3 ≤ u 0 2 := by rw [h.1.2.1]; norm_num [Matrix.cons_val]
    exact h0.trans (blowup3D_z_growth ht.1
      (fun s hs => h.1.2.2 s ⟨hs.1,hs.2.trans_lt ht.2⟩)
      (fun s hs => h.2.1 s ⟨hs.1,hs.2.trans_lt ht.2⟩) h0).1
  by_cases hit : ∃ t ∈ Ico 0 T, b ≤ u t 2
  · obtain ⟨t,ht,hb⟩ := hit
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    exact hb.trans (blowup3D_z_growth hs.1.le
      (fun r hr => h.1.2.2 r ⟨ht.1.trans hr.1,hr.2.trans_lt hs.2⟩)
      (fun r hr => h.2.1 r ⟨ht.1.trans hr.1,hr.2.trans_lt hs.2⟩) (zge t ht)).1
  let M := max 4 b
  have hm : 4 ≤ M := le_max_left _ _
  have h0 : ∀ i, u 0 i ≤ M := by
    rw [h.1.2.1]
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val] <;> linarith
  have bound : ∀ᶠ t in 𝓝[<] T, u t ∈ Icc (0 : Fin 3 → ℝ) (fun _ => M) := by
    filter_upwards [Ioo_mem_nhdsLT h.1.1] with t ht
    refine ⟨fun i => (h.2.1 t ⟨ht.1.le,ht.2⟩ i).le,
      blowup3D_upper_box ht.1.le (fun r hr => h.1.2.2 r ⟨hr.1,hr.2.trans_lt ht.2⟩)
        (by linarith) h0 ?_⟩
    intro r hr
    exact le_trans (le_of_not_ge fun hb => hit ⟨r,⟨hr.1,hr.2.trans_lt ht.2⟩,hb⟩)
      (le_max_right _ _)
  obtain ⟨p,_,hc⟩ := isCompact_Icc.exists_mapClusterPt
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr bound))
  exact (no_cluster h p hc).elim

end
end LowerEndotacticPersistence
