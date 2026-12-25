module

public import FormalChemResearch.LowerEndotacticPersistence.Examples
public import FormalChem.Dynamics.KamkeComparison
public import Chemlib.Dynamics.LaSalle
public import Chemlib.Dynamics.NagumoTangency

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter Topology Chemlib.Kinetics Chemlib.Dynamics
open FormalChem.Dynamics.KamkeComparison LowerEndotacticPersistence.Affine

variable {u : ℝ → Vec 3} {a b : ℝ}
def Segment (u : ℝ → Vec 3) (a b : ℝ) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt u (field3D (u t)) (Ici a) t

theorem Segment.restrict {s t : ℝ} (h : Segment u a b) (ha : a ≤ s) (hb : t ≤ b) :
    Segment u s t := fun x hx =>
  (h x (Icc_subset_Icc ha hb hx)).mono (Ici_subset_Ici.mpr ha)

theorem cooperative : Quasimonotone field3D := by
  intro x y i h hi
  fin_cases i <;> norm_num [field3D] at hi ⊢ <;> rw [hi] <;> linarith [h 0,h 1,h 2]

theorem blowup3D_lower_box (hb : 0 ≤ b) (hu : Segment u 0 b)
    {δ : ℝ} (hp : 0 < δ) (hδ : δ < 1) (hi : ∀ i, δ < u 0 i) : ∀ i, δ < u b i := by
  let f (x : Vec 3) := -field3D (-x)
  have q : Quasimonotone f := fun x y i h he =>
    neg_le_neg (cooperative (-y) (-x) i (neg_le_neg h) (congrArg Neg.neg he.symm))
  have hs : StrictlyBelow (f (fun _ => -δ)) 0 := by
    intro i
    fin_cases i <;> norm_num [f,field3D] <;>
      nlinarith [mul_pos hp (sq_pos_of_neg (sub_neg.mpr hδ))]
  have cmp := strict_comparison (T := b) (x := fun t => -u t) (y := fun _ _ => -δ)
    (dx := fun t => -field3D (u t)) (dy := fun _ => 0) q
    (fun t ht => ((hu t ht).mono Icc_subset_Ici_self).neg)
    (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt)
    (fun t _ => by simp [f]) (fun _ _ => hs) (fun i => neg_lt_neg (hi i))
    b (right_mem_Icc.mpr hb)
  exact fun i => neg_lt_neg_iff.mp (cmp i)

theorem Segment.coord (hu : Segment u a b) (i : Fin 3) :
    ContinuousOn (fun t => u t i) (Icc a b) := fun t ht =>
  (hasDerivWithinAt_pi.mp (hu t ht) i).continuousWithinAt.mono Icc_subset_Ici_self

theorem Segment.right (hu : Segment u a b) (i : Fin 3) (t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => u s i) (field3D (u t) i) (Ici t) t :=
  (hasDerivWithinAt_pi.mp (hu t (Ico_subset_Icc_self ht)) i).mono (Ici_subset_Ici.mpr ht.1)

theorem blowup3D_upper_box (hu : Segment u a b) {M : ℝ} (hm : 1 < M)
    (ha : ∀ i, u a i ≤ M) (hz : ∀ t ∈ Icc a b, u t 2 ≤ M) :
    ∀ t ∈ Icc a b, ∀ i, u t i ≤ M := by
  have step (i j : Fin 3) (eq : ∀ x, field3D x i = x j - x i ^ 2)
      (hj : ∀ t ∈ Icc a b, u t j ≤ M) : ∀ t ∈ Icc a b, u t i ≤ M := by
    intro t ht
    refine image_le_of_deriv_right_lt_deriv_boundary (hu.coord i) (hu.right i)
      (B := fun _ => M) (B' := fun _ => 0) (ha i) (fun s => hasDerivAt_const s M) ?_ ht
    intro s hs he
    rw [eq,he]
    nlinarith [hj s (Ico_subset_Icc_self hs)]
  have x := step 0 2 (fun _ => rfl) hz
  have y := step 1 0 (fun _ => rfl) x
  intro t ht i
  fin_cases i
  · exact x t ht
  · exact y t ht
  exact hz t ht

theorem reciprocal_bound {z v : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn z (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < z t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt z (v t) t)
    (hv : ∀ t ∈ Ioo a b, z t ^ 2 ≤ v t) :
    z a ≤ z b ∧ b-a < (z a)⁻¹ := by
  let w (t) := (z t)⁻¹ + t
  have hw : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f' := fun t => -v t / z t ^ 2 + 1)
    · exact (hc.inv₀ fun t ht => (hp t ht).ne').add continuousOn_id
    · rw [interior_Icc]
      intro t ht
      exact (((hd t ht).inv (hp t (Ioo_subset_Icc_self ht)).ne').add
        (hasDerivAt_id' t)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have pos := hp t (Ioo_subset_Icc_self ht)
      rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
      linarith [hv t ht]
  have ha := hp a (left_mem_Icc.mpr hab)
  have hb := hp b (right_mem_Icc.mpr hab)
  have cmp := hw (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold w at cmp
  exact ⟨(inv_le_inv₀ hb ha).mp (by linarith),by linarith [inv_pos.mpr hb]⟩

theorem blowup3D_z_growth (hab : a ≤ b) (hu : Segment u a b)
    (hp : ∀ t ∈ Icc a b, IsPos (u t)) (hi : 3 ≤ u a 2) :
    u a 2 ≤ u b 2 ∧ b-a < (u a 2)⁻¹ := by
  have low (t) (ht : t ∈ Icc a b) : 3 ≤ u t 2 := by
    apply neg_le_neg_iff.mp
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -u s 2)
      (f' := fun s => -field3D (u s) 2) (hu.coord 2).neg (fun s hs => (hu.right 2 s hs).neg)
      (B := fun _ => -3) (B' := fun _ => 0) (neg_le_neg hi)
      (fun s => hasDerivAt_const s _) ?_ ht
    intro s hs he
    change -(u s 1 - 2*(u s 2)^2 + (u s 2)^3) < 0
    rw [neg_inj.mp he]
    linarith [hp s (Ico_subset_Icc_self hs) 1]
  apply reciprocal_bound (v := fun t => field3D (u t) 2) hab (hu.coord 2)
    (fun t ht => hp t ht 2)
  · intro t ht
    exact (hasDerivWithinAt_pi.mp (hu t (Ioo_subset_Icc_self ht)) 2).hasDerivAt
      (Ici_mem_nhds ht.1)
  intro t ht
  have h := Ioo_subset_Icc_self ht
  change (u t 2)^2 ≤ u t 1 - 2*(u t 2)^2 + (u t 2)^3
  nlinarith [hp t h 1,mul_nonneg (sq_nonneg (u t 2)) (sub_nonneg.mpr (low t h))]

def seed : Vec 3 := ![1,1,4]

theorem seed_bound (hb : 0 ≤ b) (hu : Segment u 0 b) (hi : u 0 = seed) :
    (∀ t ∈ Icc 0 b, IsPos (u t)) ∧ 4 ≤ u b 2 ∧ b < 1/4 := by
  have hp (t) (ht : t ∈ Icc 0 b) : IsPos (u t) := by
    have lo := blowup3D_lower_box ht.1 (hu.restrict le_rfl ht.2) (by norm_num : (0:ℝ)<1/2)
      (by norm_num) (by rw [hi]; intro i; fin_cases i <;> norm_num [seed])
    exact fun i => lt_trans (by norm_num) (lo i)
  have growth := blowup3D_z_growth hb hu hp (by rw [hi]; norm_num [seed])
  rw [hi] at growth
  exact ⟨hp,by simpa [seed] using growth.1,by norm_num [seed] at growth; linarith⟩

theorem blowup3D_no_global_positive_solution_from_blowup_seed :
    ¬ ∃ u, IsGlobalForwardSolution field3D seed u := by
  rintro ⟨u,hu⟩
  exact lt_irrefl _ (seed_bound (show (0:ℝ) ≤ 1/4 by norm_num)
    (fun t ht => hu.1.2 t ht.1) hu.1.1).2.2

theorem global_z_bound {p : Vec 3} (hu : IsGlobalForwardSolution field3D p u)
    (hp : IsPos p) (t : ℝ) (ht : 0 ≤ t) : u t 2 < 3 := by
  have pos := FormalChem.Dynamics.GlobalAttractor.Persistence.massAction_pos
    rates3_pos hp (N := blowup3D) (by rwa [blowup3D_massAction] : IsGlobalForwardSolution
      (blowup3D.massActionVF rates3) p u)
  by_contra! hi
  have seg : Segment u t (t + (u t 2)⁻¹) := fun s hs =>
    (hu.1.2 s (ht.trans hs.1)).mono (Ici_subset_Ici.mpr ht)
  have h := (blowup3D_z_growth (le_add_of_nonneg_right (inv_pos.mpr (pos t ht 2)).le)
    seg (fun s hs => pos s (ht.trans hs.1)) hi).2
  linarith

theorem blowup3D_uniform_compact {K : Set (Vec 3)} (hc : IsCompact K)
    (hp : ∀ p ∈ K, IsPos p) :
    ∃ ε M : ℝ, 0 < ε ∧ IsCompact (Icc (fun _ : Fin 3 => ε) (fun _ => M)) ∧
      ∀ p ∈ K, ∀ x, IsGlobalForwardSolution field3D p x →
        ∀ t ≥ 0, ∀ i, ε ≤ x t i ∧ x t i ≤ M := by
  let A := insert (1:ℝ) (⋃ i : Fin 3, (fun p : Vec 3 => p i) '' K)
  have ca : IsCompact A := (isCompact_iUnion fun i => hc.image (continuous_apply i)).insert _
  have ne : A.Nonempty := ⟨1,mem_insert ..⟩
  obtain ⟨m,hm,hmin⟩ := ca.exists_isLeast ne
  obtain ⟨B,_,hmax⟩ := ca.exists_isGreatest ne
  have pm : 0 < m := by
    rcases hm with rfl | h
    · exact zero_lt_one
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨p,hp',rfl⟩ := hi
    exact hp p hp' i
  have ml : m ≤ 1 := hmin (mem_insert ..)
  refine ⟨m/2,max 3 B,half_pos pm,isCompact_Icc,?_⟩
  intro p hpk x hx t ht i
  have mem (j) : p j ∈ A := mem_insert_of_mem _ (mem_iUnion.mpr ⟨j,p,hpk,rfl⟩)
  have seg : Segment x 0 t := fun s hs => hx.1.2 s hs.1
  have lo := blowup3D_lower_box ht seg (half_pos pm) (by linarith)
    (by rw [hx.1.1]; exact fun j => (half_lt_self pm).trans_le (hmin (mem j)))
  have up := blowup3D_upper_box seg (show 1 < max (3:ℝ) B by grind)
    (by rw [hx.1.1]; exact fun j => le_max_of_le_right (hmax (mem j)))
    (fun s hs => le_max_of_le_left (global_z_bound hx (hp p hpk) s hs.1).le)
  exact ⟨(lo i).le,up t (right_mem_Icc.mpr ht) i⟩

end LowerEndotacticPersistence
