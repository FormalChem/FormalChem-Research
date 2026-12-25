module

public import FormalChemResearch.LowerEndotacticPersistence.Bounds

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter Topology Metric Chemlib.Dynamics LowerEndotacticPersistence.Affine
open scoped Classical

theorem smooth3 : ContDiff ℝ 1 field3D := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field3D] <;> fun_prop

variable {p : Vec 3} {u v : ℝ → Vec 3} {T : ℝ}
abbrev Sol := IsForwardSolutionSegment field3D

theorem local_segment (p : Vec 3) : ∃ T > 0, ∃ u, Sol p u T := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hf : ContDiff ℝ 1 (fun y => e.symm (field3D (e y))) :=
    e.symm.contDiff.comp (smooth3.comp e.contDiff)
  obtain ⟨T,hT,v,hv,hd⟩ := NagumoTangency.exists_forward_solution hf.locallyLipschitz (e.symm p)
  refine ⟨T,hT,e ∘ v,by simp [hv],?_⟩
  intro t ht
  simpa using (e.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht))

theorem agree_segment (hu : Sol p u T) (hv : Sol p v T) : EqOn u v (Icc 0 T) := by
  have cu : ContinuousOn u (Icc 0 T) := fun t ht => (hu.2 t ht).continuousWithinAt
  have cv : ContinuousOn v (Icc 0 T) := fun t ht => (hv.2 t ht).continuousWithinAt
  let K := u '' Icc 0 T ∪ v '' Icc 0 T
  have cp : IsCompact K := (isCompact_Icc.image_of_continuousOn cu).union
    (isCompact_Icc.image_of_continuousOn cv)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp
    smooth3.locallyLipschitz.locallyLipschitzOn
  have mem (t) (ht : t ∈ Ico 0 T) : Icc (0:ℝ) T ∈ 𝓝[≥] t :=
    inter_mem (mem_of_superset self_mem_nhdsWithin (Ici_subset_Ici.mpr ht.1))
      (nhdsWithin_le_nhds (Iic_mem_nhds ht.2))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field3D) (s := fun _ => K)
    (fun _ _ => hL) cu
    (fun t ht => (hu.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem t ht))
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) cv
    (fun t ht => (hv.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem t ht))
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (hu.1.trans hv.1.symm)

def times (p : Vec 3) := {t : ℝ | 0 < t ∧ ∃ x, Sol p x t}

def orbit (p : Vec 3) (t : ℝ) : Vec 3 :=
  if h : ∃ s ∈ times p, t < s then h.choose_spec.1.2.choose t else p

theorem orbit_eq {s : ℝ} (hu : Sol p u s) {t : ℝ} (ht : 0 ≤ t) (hs : t < s) :
    orbit p t = u t := by
  have h : ∃ b ∈ times p, t < b := ⟨s,⟨ht.trans_lt hs,u,hu⟩,hs⟩
  let v := h.choose_spec.1.2.choose
  have hv : Sol p v h.choose := h.choose_spec.1.2.choose_spec
  rw [orbit,dite_eq_left h]
  have cut {w : ℝ → Vec 3} {b : ℝ} (hw : Sol p w b) (hb : t < b) : Sol p w t :=
    ⟨hw.1,fun r hr => (hw.2 r (Icc_subset_Icc_right hb.le hr)).mono (Icc_subset_Icc_right hb.le)⟩
  exact agree_segment (cut hv h.choose_spec.2) (cut hu hs) (right_mem_Icc.mpr ht)

theorem orbit_init (p : Vec 3) : orbit p 0 = p := by
  obtain ⟨T,hT,u,hu⟩ := local_segment p
  exact (orbit_eq hu le_rfl hT).trans hu.1

theorem orbit_deriv {t : ℝ} (ht : 0 ≤ t) (h : ∃ s ∈ times p, t < s) :
    HasDerivWithinAt (orbit p) (field3D (orbit p t)) (Ici 0) t := by
  obtain ⟨s,⟨_,u,hu⟩,hs⟩ := h
  rw [orbit_eq hu ht hs]
  apply ((hu.2 t ⟨ht,hs.le⟩).mono_of_mem_nhdsWithin (s := Ici 0)
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hs)))).congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hs)] with r hr hrs
  exact orbit_eq hu hr hrs

theorem continue_unbounded (h : ¬ BddAbove (times p)) : HasForwardContinuation field3D p := by
  have d (t) (ht : 0 ≤ t) := orbit_deriv (p := p) ht (not_bddAbove_iff.mp h t)
  have g : IsGlobalForwardSolution field3D p (orbit p) :=
    ⟨⟨orbit_init p,d⟩,fun t ht => (d t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩
  exact ⟨⟨_,g⟩,fun T _ u hu => ⟨_,g,agree_segment
    ⟨orbit_init p,fun t ht => (d t ht.1).mono Icc_subset_Ici_self⟩ hu⟩⟩

structure Maximal (p : Vec 3) (u : ℝ → Vec 3) (T : ℝ) : Prop where
  pos : 0 < T
  init : u 0 = p
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (field3D (u t)) (Ici 0) t
  longest : ∀ s ∈ times p, s ≤ T

theorem finite_maximal (h : BddAbove (times p)) : Maximal p (orbit p) (sSup (times p)) := by
  obtain ⟨s,hs,w,hw⟩ := local_segment p
  have mem : s ∈ times p := ⟨hs,w,hw⟩
  exact ⟨hs.trans_le (le_csSup h mem),orbit_init p,
    fun _ ht => orbit_deriv ht.1 (exists_lt_of_lt_csSup ⟨s,mem⟩ ht.2),
    fun _ ht => le_csSup h ht⟩

theorem Maximal.seg (hm : Maximal p u T) {s : ℝ} (hs : s < T) : Segment u 0 s :=
  fun t ht => hm.deriv t ⟨ht.1,ht.2.trans_lt hs⟩

/-- A bounded subsequence near a finite endpoint allows a restart with uniform lifespan. -/
theorem Maximal.no_cluster (hm : Maximal p u T) (q : Vec 3)
    (hq : MapClusterPt q (𝓝[<] T) u) : False := by
  obtain ⟨δ,hd,a,r,L,K,hr,pl⟩ := IsPicardLindelof.of_contDiffAt_one (smooth3.contDiffAt (x := q))
  have fr : ∃ᶠ t in 𝓝[<] T, u t ∈ closedBall q (r : ℝ) :=
    hq.frequently (closedBall_mem_nhds _ (by exact_mod_cast hr))
  obtain ⟨s,hs,hlo,st⟩ := (fr.and_eventually (Ioo_mem_nhdsLT
    (max_lt hm.pos (sub_lt_self T hd)) : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (max 0 (T-δ)) T)).exists
  obtain ⟨h0,hsT⟩ := max_lt_iff.mp hlo
  obtain ⟨v,hv,dv⟩ := (pl s).exists_eq_forall_mem_Icc_hasDerivWithinAt hs
  let w (t : ℝ) := if t ≤ s then u t else v t
  have left (t) (ht : t ≤ s) : w t = u t := ite_eq_left ht
  have right (t) (ht : s ≤ t) : w t = v t := by
    rcases ht.eq_or_lt with rfl | h
    · exact (left _ le_rfl).trans hv.symm
    exact ite_eq_right h.not_ge
  have long : T < s+δ := by linarith
  apply long.not_ge
  apply hm.longest
  refine ⟨hm.pos.trans long,w,(left 0 h0.le).trans hm.init,?_⟩
  intro t ht
  have dl (h : t ≤ s) : HasDerivWithinAt w (field3D (w t)) (Icc 0 s) t := by
    rw [left t h]
    exact ((hm.seg st t ⟨ht.1,h⟩).mono Icc_subset_Ici_self).congr
      (fun z hz => left z hz.2) (left t h)
  have dr (h : s ≤ t) : HasDerivWithinAt w (field3D (w t)) (Icc s (s+δ)) t := by
    rw [right t h]
    have sub : Icc s (s+δ) ⊆ Icc (s-δ) (s+δ) := Icc_subset_Icc_left (by linarith)
    exact ((dv t (sub ⟨h,ht.2⟩)).mono sub).congr (fun z hz => right z hz.1) (right t h)
  rcases lt_trichotomy t s with h | rfl | h
  · apply (dl h.le).mono_of_mem_nhdsWithin
    exact inter_mem (mem_of_superset self_mem_nhdsWithin Icc_subset_Ici_self)
      (nhdsWithin_le_nhds (Iic_mem_nhds h))
  · exact ((dl le_rfl).union (dr le_rfl)).mono (by intro y hy; simp only [mem_union,mem_Icc]; grind)
  · apply (dr h.le).mono_of_mem_nhdsWithin
    exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds h))
      (mem_of_superset self_mem_nhdsWithin Icc_subset_Iic_self)

end LowerEndotacticPersistence
