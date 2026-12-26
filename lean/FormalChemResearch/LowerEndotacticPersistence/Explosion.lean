module

public import FormalChemResearch.LowerEndotacticPersistence.Continuation

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter Topology Chemlib.Kinetics LowerEndotacticPersistence.Affine

theorem seed_lifespan {T : ℝ} (ht : T ∈ times seed) : T ≤ 1/4 := by
  obtain ⟨_,u,hu⟩ := ht
  by_contra! bad
  have seg : Segment u 0 (1/4) := by
    intro t ht
    exact (hu.2 t ⟨ht.1,ht.2.trans bad.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (ht.2.trans_lt bad))))
  exact lt_irrefl _ (seed_bound (by norm_num) seg hu.1).2.2

theorem blowup3D_exists_maximal :
    ∃ T u, Maximal seed u T ∧ ∀ t ∈ Ico 0 T, IsPos (u t) := by
  have h := finite_maximal (show BddAbove (times seed) from ⟨1/4,fun _ ht => seed_lifespan ht⟩)
  exact ⟨_,_,h,fun t ht => (seed_bound ht.1 (h.seg ht.2) h.init).1 t (right_mem_Icc.mpr ht.1)⟩

theorem blowup3D_explosion {T : ℝ} {u : ℝ → Vec 3} (h : Maximal seed u T) :
    T ≤ 1/4 ∧ Tendsto (fun t => u t 2) (𝓝[<] T) atTop := by
  constructor
  · by_contra! bad
    exact lt_irrefl _ (seed_bound (by norm_num) (h.seg bad) h.init).2.2
  apply tendsto_atTop.mpr
  intro B
  by_contra bad
  let M := max 4 B
  have hm : 4 ≤ M := le_max_left ..
  have freq : ∃ᶠ t in 𝓝[<] T, u t ∈ Icc (0 : Vec 3) (fun _ => M) := by
    have small : ∃ᶠ t in 𝓝[<] T, ¬ B ≤ u t 2 := by exact fun hn => bad (hn.mono fun _ hn => not_not.mp hn)
    apply (small.and_eventually (Ioo_mem_nhdsLT h.pos : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T)).mono
    rintro t ⟨lt,ht⟩
    have seg := h.seg ht.2
    have pos := (seed_bound ht.1.le seg h.init).1
    have up (s) (hs : s ∈ Icc 0 t) : u s 2 ≤ M := by
      have hz := (seed_bound hs.1 (seg.restrict le_rfl hs.2) h.init).2.1
      have grow := blowup3D_z_growth hs.2 (seg.restrict hs.1 le_rfl)
        (fun r hr => pos r ⟨hs.1.trans hr.1,hr.2⟩) (by linarith)
      exact grow.1.trans ((le_of_not_ge lt).trans (le_max_right ..))
    have init : ∀ i, u 0 i ≤ M := by
      rw [h.init]
      intro i
      fin_cases i <;> norm_num [seed] <;> linarith
    exact ⟨fun i => (pos t (right_mem_Icc.mpr ht.1.le) i).le,
      blowup3D_upper_box seg (by linarith) init up t (right_mem_Icc.mpr ht.1.le)⟩
  obtain ⟨q,_,hq⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently freq
  exact h.no_cluster q hq

end LowerEndotacticPersistence
