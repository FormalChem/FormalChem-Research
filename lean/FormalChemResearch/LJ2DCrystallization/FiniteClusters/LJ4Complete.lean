module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Hessian
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Localization
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4ReplayPilot
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Alignment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section

abbrev _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U : ℝ := -101468417169 / 20000000000

def _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness : Config 2 4 :=
  ![![-1254600333462441881/2000000000000000000,1185715883760727563/2000000000000000000],
    ![1254600333462441881/2000000000000000000,-1185715883760727563/2000000000000000000],
    ![-1720759793050537781/5000000000000000000,-1820727747462323063/5000000000000000000],
    ![1720759793050537781/5000000000000000000,1820727747462323063/5000000000000000000]]

set_option maxHeartbeats 2000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper : CollisionFree _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness ∧ ljEnergy 2 4 _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [sqDist, _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness, Fin.sum_univ_two]
  · norm_num [ljEnergy, Pilot.pairs4, ljPair, sqDist, _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness, Fin.sum_univ_two, _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_flip (X : Config 2 4) (i j : Fin 4) : sqDist X i j = sqDist X j i := by
  simp only [sqDist, Fin.sum_univ_two]
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_budget {X : Config 2 4} (he : ljEnergy 2 4 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U)
    (s : Finset (Fin 4 × Fin 4)) (hs : s ⊆ unorderedPairs 4) :
    ∑ p ∈ s, (ljPair (sqDist X p.1 p.2) + 1) ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U + 6 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro p _ _
    linarith [ljPair_ge_neg_one (sqDist X p.1 p.2)]
  · rw [Finset.sum_add_distrib, Finset.sum_const, unordered_pairs_card]
    change ljEnergy 2 4 X + _ ≤ _
    norm_num [Nat.choose]
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U at he
    linarith

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upperPair {X : Config 2 4} (he : ljEnergy 2 4 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U)
    (i j : Fin 4) (hne : i ≠ j) : ljPair (sqDist X i j) < -732/10000 := by
  suffices h : ∀ a b, a < b → ljPair (sqDist X a b) < -732/10000 by
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact h i j h'
    · rw [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_flip]; exact h j i h'
  intro a b hab
  have h := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_budget he {(a,b)} (Finset.singleton_subset_iff.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩))
  simp only [Finset.sum_singleton, _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U] at h
  linarith

theorem lj4_sublevel_bounds (X : Config 2 4) (hf : CollisionFree X)
    (he : ljEnergy 2 4 X ≤ -101468417169 / 20000000000) :
    ∀ i j, i ≠ j → (2237 / 2500 : ℝ)^2 ≤ sqDist X i j ∧
      sqDist X i j ≤ (443 / 256 : ℝ)^2 := by
  have coarse (i j : Fin 4) (h : i ≠ j) : 0.79 ≤ sqDist X i j := by
    by_contra! hn
    have t := ljPair_strictAntiOn ⟨hf i j h, by linarith⟩
      (show (0.79:ℝ) ∈ Set.Ioc 0 1 by norm_num) hn
    linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upperPair he i j h, show 0 < ljPair 0.79 by norm_num [ljPair]]
  obtain ⟨a,b,hab,hq⟩ := plane_four_points_max_sqDist_ge_two_rmin_sq X (by norm_num) coarse
  have long : -1/2 ≤ ljPair (sqDist X a b) := by
    refine le_trans (b := ljPair 1.58) (by norm_num [ljPair]) ?_
    exact ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 1.58 by norm_num)
      (show 1 ≤ sqDist X a b by linarith) (by linarith)
  have fine (i j : Fin 4) (h : i < j) : (2237 / 2500 : ℝ)^2 ≤ sqDist X i j := by
    by_contra! hn
    have ne : (i,j) ≠ (a,b) := by
      rintro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      linarith
    have s := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_budget he {(i,j),(a,b)} (by
      simp [Finset.insert_subset_iff, unorderedPairs, h, hab])
    rw [Finset.sum_insert (by simpa using ne), Finset.sum_singleton] at s
    have t := ljPair_strictAntiOn ⟨hf i j h.ne, by linarith⟩
      (show (2237/2500:ℝ)^2 ∈ Set.Ioc 0 1 by norm_num) hn
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U at s
    linarith [show -1/4 < ljPair ((2237/2500)^2) by norm_num [ljPair]]
  intro i j hij
  constructor
  · rcases lt_or_gt_of_ne hij with h|h
    · exact fine i j h
    · rw [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_flip]; exact fine j i h
  · by_contra! hn
    have t := ljPair_strictMonoOn (show (1:ℝ) ≤ (443/256)^2 by norm_num)
      (show 1 ≤ sqDist X i j by linarith) hn
    linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upperPair he i j hij, show -732/10000 < ljPair ((443/256)^2) by norm_num [ljPair]]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_diff (X : Config 2 4) (hf : CollisionFree X) :
    DifferentiableAt ℝ (ljEnergy 2 4) X := by
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have h := (hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  have hd : DifferentiableAt ℝ (fun Z : Config 2 4 => sqDist Z p.1 p.2) X := by
    simp only [sqDist, Fin.sum_univ_two]
    fun_prop
  exact ((hd.inv h).pow 6).sub (differentiableAt_const _ |>.mul ((hd.inv h).pow 3))

theorem lj4_global_minimizer_stationary (X : Config 2 4)
    (h : GlobalMinimizer (ljEnergy 2 4) X) : Stationary (ljEnergy 2 4) X :=
  global_minimizer_stationary h (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_diff X h.1)

def _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_domain : Set (Config 2 4) :=
  Set.Icc (fun _ _ => -2) (fun _ _ => 2) ∩
    {X | ∀ i j, i ≠ j → (2237 / 2500 : ℝ)^2 ≤ sqDist X i j}

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_compact_domain : IsCompact _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_domain := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  unfold sqDist
  fun_prop

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_free_domain {X : Config 2 4} (h : X ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_domain) : CollisionFree X :=
  fun i j hij => lt_of_lt_of_le (by norm_num) (h.2 i j hij)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_normalize (X : Config 2 4) (hf : CollisionFree X) (he : ljEnergy 2 4 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U) :
    ∃ Y ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_domain, ljEnergy 2 4 Y = ljEnergy 2 4 X := by
  let Y : Config 2 4 := fun i k => X i k - X 0 k
  have dist (i j : Fin 4) : sqDist Y i j = sqDist X i j := by
    simp [sqDist, Y]
  have b := lj4_sublevel_bounds X hf he
  have cube (i : Fin 4) (k : Fin 2) : -2 ≤ Y i k ∧ Y i k ≤ 2 := by
    by_cases h : i = 0
    · simp [Y,h]
    have t := (b i 0 h).2
    rw [← dist] at t
    have s : (Y i k - Y 0 k)^2 ≤ sqDist Y i 0 :=
      Finset.single_le_sum (f := fun a => (Y i a - Y 0 a)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    rw [show Y 0 k = 0 by simp [Y], sub_zero] at s
    constructor <;> nlinarith
  refine ⟨Y, ⟨⟨fun i k => (cube i k).1, fun i k => (cube i k).2⟩, ?_⟩, ?_⟩
  · intro i j hij
    rw [dist]
    exact (b i j hij).1
  · simp only [ljEnergy, dist]

theorem lj4_global_minimizer_exists :
    ∃ X : Config 2 4, GlobalMinimizer (ljEnergy 2 4) X ∧
      ljEnergy 2 4 X ≤ -101468417169 / 20000000000 := by
  obtain ⟨W, hw, ew⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_normalize _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.1 _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.2
  have hc : ContinuousOn (ljEnergy 2 4) _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_domain :=
    fun X hx => (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_diff X (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_free_domain hx)).continuousAt.continuousWithinAt
  obtain ⟨X,hx,hmin⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_compact_domain.exists_isMinOn ⟨W,hw⟩ hc
  have e : ljEnergy 2 4 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U := (hmin hw).trans (ew.le.trans _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.2)
  refine ⟨X, ⟨_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_free_domain hx, ?_⟩, e⟩
  intro Z hz
  rcases le_total (ljEnergy 2 4 Z) _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U with h|h
  · obtain ⟨Y,hy,ey⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_normalize Z hz h
    exact (hmin hy).trans ey.le
  · exact e.trans h

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_weak_iff {X : Config 2 4} (hf : CollisionFree X) (i j : Fin 4) :
    (i,j) ∈ weakPairs (fun r => ljPair (r^2)) X (1/10) ↔
      i < j ∧ -(1/10) ≤ ljPair (sqDist X i j) := by
  rw [weakPairs, Finset.mem_filter, unorderedPairs, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  apply and_congr_right
  intro h
  simp only [GeneralSoundnessKernel.pairEnergy, Real.sq_sqrt (hf i j h.ne).le]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_narrow {X : Config 2 4} (hf : CollisionFree X) (he : ljEnergy 2 4 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U)
    (hw : -(1/10) ≤ ljPair (sqDist X 0 1)) (i j : Fin 4) (h : i < j)
    (hne : (i,j) ≠ (0,1)) :
    ljPair (sqDist X i j) < -9734/10000 ∧ sqDist X i j ∈ Set.Icc (95/100:ℝ) (1062/1000) := by
  have s := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_budget he {(i,j),(0,1)} (by
    simp [Finset.insert_subset_iff, unorderedPairs, h])
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at s
  unfold _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U at s
  have e : ljPair (sqDist X i j) < -9734/10000 := by linarith
  refine ⟨e, ?_, ?_⟩
  · by_contra! hn
    have t := ljPair_strictAntiOn ⟨hf i j h.ne, by linarith⟩
      (show (95/100:ℝ) ∈ Set.Ioc 0 1 by norm_num) hn
    linarith [show -9734/10000 < ljPair (95/100) by norm_num [ljPair]]
  · by_contra! hn
    have t := ljPair_strictMonoOn (show (1:ℝ) ≤ 1062/1000 by norm_num)
      (show 1 ≤ sqDist X i j by linarith) hn
    linarith [show -9734/10000 < ljPair (1062/1000) by norm_num [ljPair]]

theorem lj4_sublevel_census (X : Config 2 4) (hf : CollisionFree X)
    (he : ljEnergy 2 4 X ≤ -101468417169 / 20000000000) :
    weakPairs (fun r => ljPair (r^2)) X (1/10) = ∅ ∨
    ∃ σ : Equiv.Perm (Fin 4), weakPairs (fun r => ljPair (r^2)) (X ∘ σ) (1/10) = {(0,1)} := by
  classical
  by_cases h : weakPairs (fun r => ljPair (r^2)) X (1/10) = ∅
  · exact Or.inl h
  obtain ⟨⟨a,b⟩,hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨hab,hw⟩ := (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_weak_iff hf a b).mp hp
  have ex : ∀ a b : Fin 4, a < b → ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
    intro i j hij
    let τ := Equiv.swap (0 : Fin 4) i
    refine ⟨(Equiv.swap 1 (τ j)).trans τ, ?_, ?_⟩
    · have hn : 0 ≠ τ j := by
        intro ht
        have := congrArg τ ht
        simp [τ] at this
        exact hij.ne this
      simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4) ≠ 1) hn, τ]
    · simp [τ]
  obtain ⟨σ,ha,hb⟩ := ex a b hab
  let Y := X ∘ σ
  have fy : CollisionFree Y := fun i j h => hf _ _ (σ.injective.ne h)
  have ey : ljEnergy 2 4 Y ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U :=
    (Pilot.invariant X σ ljPair (by norm_num [ljPair])).trans_le he
  have wy : -(1/10) ≤ ljPair (sqDist Y 0 1) := by
    change _ ≤ ljPair (sqDist X (σ 0) (σ 1))
    rwa [ha,hb]
  refine Or.inr ⟨σ, ?_⟩
  ext ⟨i,j⟩
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_weak_iff fy, Finset.mem_singleton]
  constructor
  · rintro ⟨hij,w⟩
    by_contra hn
    linarith [(_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_narrow fy ey wy i j hij hn).1]
  · rintro h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    exact ⟨by decide,wy⟩

theorem lj4_candidate (X : Config 2 4) (h : GlobalMinimizer (ljEnergy 2 4) X) :
    ∃ σ : Equiv.Perm (Fin 4), GlobalMinimizer (ljEnergy 2 4) (X ∘ σ) ∧
      weakPairs (fun r => ljPair (r^2)) (X ∘ σ) (1/10) = {(0,1)} := by
  have he := (h.2 _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.1).trans _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.2
  rcases lj4_sublevel_census X h.1 he with hm|⟨σ,hm⟩
  · exact (lj4_pilot_graph_excluded X h.1 he (fun i j hij =>
      (lj4_sublevel_bounds X h.1 he i j hij).1) (lj4_global_minimizer_stationary X h) hm).elim
  · exact ⟨σ, ⟨fun i j hij => h.1 _ _ (σ.injective.ne hij), fun Z hz =>
      (Pilot.invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩, hm⟩

open Curvature Rhombus

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_longEdge {q : ℝ} (h : (2237/2500:ℝ)^2 ≤ q) (w : -(1/10) ≤ ljPair q) :
    26/10 ≤ q := by
  by_contra! hn
  rcases le_total q 1 with l|l
  · have t := ljPair_strictAntiOn.antitoneOn
      (show (2237/2500:ℝ)^2 ∈ Set.Ioc 0 1 by norm_num) ⟨by linarith,l⟩ h
    linarith [show ljPair ((2237/2500)^2) < -(1/10) by norm_num [ljPair]]
  · have t := ljPair_strictMonoOn l (show (1:ℝ) ≤ 26/10 by norm_num) hn
    linarith [show ljPair (26/10) < -(1/10) by norm_num [ljPair]]

set_option maxHeartbeats 1000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_labeled (Y : Config 2 4) (hm : GlobalMinimizer (ljEnergy 2 4) Y)
    (mask : weakPairs (fun r => ljPair (r^2)) Y (1/10) = {(0,1)}) :
    let a := sqDist Y 0 1
    let b := sqDist Y 2 3
    26/10 ≤ a ∧ b ∈ band ∧ (a+b)/4 ∈ band ∧ ljEnergy 2 4 Y = value a b ∧
      sqDist Y 0 2 = (a+b)/4 ∧ sqDist Y 0 3 = (a+b)/4 ∧
      sqDist Y 1 2 = (a+b)/4 ∧ sqDist Y 1 3 = (a+b)/4 := by
  have he : ljEnergy 2 4 Y ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_U := (hm.2 _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_witness _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.1).trans _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_upper.2
  have hw := ((_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_weak_iff hm.1 0 1).mp (by rw [mask]; decide)).2
  have r := lj4_sublevel_bounds Y hm.1 he 0 1 (by decide)
  have ha := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_longEdge r.1 hw
  have n (i j : Fin 4) (hij : i < j) (ne : (i,j) ≠ (0,1)) : sqDist Y i j ∈ band :=
    (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_narrow hm.1 he hw i j hij ne).2
  have hb := n 2 3 (by decide) (by decide)
  have hx := n 0 2 (by decide) (by decide)
  have hy := n 0 3 (by decide) (by decide)
  have hz := n 1 2 (by decide) (by decide)
  have ht := n 1 3 (by decide) (by decide)
  have f := Frame.defect Y _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    ⟨ha,by linarith [r.2]⟩ hb hx hy hz ht
  have e := Rhombus.compare Y hm
    (a := sqDist Y 0 2 + sqDist Y 0 3 + sqDist Y 1 2 + sqDist Y 1 3 - sqDist Y 2 3)
    (by linarith [f.1]) (hm.1 2 3 (by decide))
  norm_num [ljEnergy,Pilot.pairs4] at e
  obtain ⟨ex,ey,ez,et⟩ := equal_sides ha hx hy hz ht f (by linarith only [e])
  refine ⟨ha,hb,ex ▸ hx,?_,ex,ey,ez,et⟩
  norm_num [ljEnergy,Pilot.pairs4,value,ex,ey,ez,et]
  ring

theorem lj4_candidate_localization (X : Config 2 4) (h : GlobalMinimizer (ljEnergy 2 4) X)
    (mask : weakPairs (fun r => ljPair (r^2)) X (1/10) = {(0,1)}) :
    Reduced.path26 X ∧ distanceError X Reduced.reference ≤ 3/10^17 := by
  obtain ⟨ha,hb,hs,he,x,y,z,w⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_labeled X h mask
  exact Reduced.localize X h _ _ ha hb hs he rfl rfl x y z w

theorem lj4_global_minimizer_shape (X : Config 2 4) (h : GlobalMinimizer (ljEnergy 2 4) X) :
    ∃ a b : ℝ, 26/10 ≤ a ∧ b ∈ band ∧ (a+b)/4 ∈ band ∧
      ljEnergy 2 4 X = value a b ∧ congruent X (diamond a b) := by
  obtain ⟨σ,hm,mask⟩ := lj4_candidate X h
  let Y := X ∘ σ
  obtain ⟨ha,hb,hs,he,ex,ey,ez,et⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_labeled Y hm mask
  refine ⟨sqDist Y 0 1,sqDist Y 2 3,ha,hb,hs,?_,?_⟩
  · exact (Pilot.invariant X σ ljPair (by norm_num [ljPair])).symm.trans he
  · apply align X σ ha hb.1
    obtain ⟨d01,d23,d02,d03,d12,d13⟩ := distances (show 0 < sqDist Y 0 1 by linarith)
      (show 0 < sqDist Y 2 3 by linarith [hb.1])
    change distanceError Y _ = 0
    norm_num [distanceError,Pilot.pairs4,d01,d23,d02,d03,d12,d13,ex,ey,ez,et]

theorem lj4_global_minimizer_unique (X Y : Config 2 4)
    (hx : GlobalMinimizer (ljEnergy 2 4) X) (hy : GlobalMinimizer (ljEnergy 2 4) Y) :
    congruent X Y := by
  obtain ⟨a,b,ha,hb,hu,ex,cx⟩ := lj4_global_minimizer_shape X hx
  obtain ⟨c,d,hc,hd,hv,ey,cy⟩ := lj4_global_minimizer_shape Y hy
  have hp : 0 < (a+c)/2 := by linarith
  have hq : 0 < (b+d)/2 := by linarith [hb.1,hd.1]
  obtain ⟨rfl,rfl⟩ := parameters ha hc hb hd hu hv (by
    linarith only [ex,ey,Rhombus.compare X hx hp hq,Rhombus.compare Y hy hp hq])
  exact common cx cy

/-- The canonical diamond is an actual minimizer. Its two squared-distance parameters
solve the reduced system and its radial second variation is positive on the rigid slice. -/
theorem lj4_rigid_reference_exists :
    ∃ a b : ℝ, Slice.box a b ∧ GlobalMinimizer (ljEnergy 2 4) (diamond a b) ∧
      Reduced.sideStep ((a+b)/4) b = (a+b)/4 ∧ Reduced.baseStep ((a+b)/4) b = b ∧
      (∀ D : Points 2 4, rigidSlice (diamond a b) D → 0 < frobSq D → frobSq D ≤ 1/10^8 →
        ljEnergy 2 4 (diamond a b) < ljEnergy 2 4 (Slice.along (diamond a b) D 1)) := by
  obtain ⟨X,h,_⟩ := lj4_global_minimizer_exists
  obtain ⟨a,b,ha,hb,hs,he,c⟩ := lj4_global_minimizer_shape X h
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith [hb.1]
  obtain ⟨u,v⟩ := Reduced.critical h pa pb he
  obtain ⟨ds,db⟩ := Reduced.locate hs hb u v
  have box : Slice.box a b := by
    rw [abs_le] at ds db
    unfold Reduced.side at ds
    unfold Reduced.base at db
    unfold Slice.box
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  refine ⟨a,b,box,⟨(congruent_collisionFree c).mp h.1,?_⟩,u,v,?_⟩
  · intro Z hz
    refine le_trans (le_of_eq ?_) (h.2 Z hz)
    obtain ⟨d01,d23,d02,d03,d12,d13⟩ := distances pa pb
    rw [he]
    norm_num [ljEnergy,Pilot.pairs4,value,d01,d23,d02,d03,d12,d13]
    ring
  · unfold Reduced.sideStep at u
    unfold Reduced.baseStep at v
    rw [show 4*((a+b)/4)-b = a by ring] at u v
    exact Slice.strict box (by linarith) (by linarith)

open scoped Matrix.Norms.Frobenius in
theorem lj4_slice_stationary_unique {a b : ℝ} (box : Slice.box a b)
    (hm : GlobalMinimizer (ljEnergy 2 4) (diamond a b))
    (D : Points 2 4) (hs : rigidSlice (diamond a b) D) (hr : frobSq D ≤ 1/10^8)
    (h : Stationary (ljEnergy 2 4) (Slice.along (diamond a b) D 1)) : D = 0 := by
  let Y : Points 2 4 := diamond a b
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := Slice.radial_hessian box D hs hr t ht
  have van (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (st : Stationary (ljEnergy 2 4) (Slice.along Y D t)) : Slice.total Slice.slope Y D t = 0 := by
    have line := ((hasDerivAt_id' t).smul_const D).const_add Y
    have hd := st.1.hasFDerivAt
    rw [st.2] at hd
    exact (der t ht).1.unique (hd.comp_hasDerivAt_of_eq t line rfl)
  have z : Slice.total Slice.slope Y D 0 = 0 := by
    apply van 0 (by norm_num)
    rw [show Slice.along Y D 0 = diamond a b by funext i j; simp [Slice.along,Y]]
    exact lj4_global_minimizer_stationary _ hm
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (Slice.total Slice.slope Y D)
    (Slice.total Slice.hess Y D) zero_lt_one
    (fun t ht => (der t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (der t (Set.Ioo_subset_Icc_self ht)).2.1)
  rw [z,van 1 (by norm_num) h,sub_self,zero_div] at e
  have bound : 2*frobSq D ≤ 0 := (der x (Set.Ioo_subset_Icc_self hx)).2.2.trans_eq e
  apply Matrix.ext
  intro i j
  have le : (D i j)^2 ≤ frobSq D := by
    refine (Finset.single_le_sum (f := fun k => (D i k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun k => ∑ l, (D k l)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change D i j = 0
  nlinarith
end
end MorseAnd2DLJ
