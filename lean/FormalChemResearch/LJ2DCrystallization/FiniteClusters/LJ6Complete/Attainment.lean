module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.FiveBound

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section

abbrev U6 : ℝ := -935827434899/100000000000

/-- The archive witness in a frame centered at particle 5, with particle 4
on the positive horizontal axis. Coordinates rounded to nine decimal places. -/
def Six.fan : Config 2 6 :=
  ![![-503810956/10^9,855565052/10^9],![-503810956/10^9,-855565052/10^9],
    ![496331258/10^9,864210702/10^9],![496331258/10^9,-864210702/10^9],
    ![995908155/10^9,0],![0,0]]

namespace Six
theorem pairs6 : unorderedPairs 6 =
    {(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)} := by
  decide +kernel

theorem sym (X : Config 2 6) (i j : Fin 6) : sqDist X j i = sqDist X i j := by
  simp only [sqDist,Fin.sum_univ_two]; ring

abbrev Perm := Equiv.Perm (Fin 6)
set_option maxHeartbeats 1000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_doubleSum (X : Config 2 6) (f : ℝ → ℝ) (hf : f 0 = 0) :
    2 * (∑ p ∈ unorderedPairs 6, f (sqDist X p.1 p.2)) =
    ∑ i, ∑ j, f (sqDist X i j) := by
  have hd (i : Fin 6) : sqDist X i i = 0 := by simp [sqDist]
  norm_num [pairs6,Fin.sum_univ_succ,hd,hf]
  simp only [sym X 0 1,sym X 0 2,sym X 0 3,sym X 1 2,sym X 1 3,sym X 2 3,
    sym X 0 4,sym X 1 4,sym X 2 4,sym X 3 4,
    sym X 0 5,sym X 1 5,sym X 2 5,sym X 3 5,sym X 4 5]
  ring

theorem invariant (X : Config 2 6) (σ : Perm) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ p ∈ unorderedPairs 6, f (sqDist (X ∘ σ) p.1 p.2)) =
      ∑ p ∈ unorderedPairs 6, f (sqDist X p.1 p.2) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_doubleSum _ _ hf, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_doubleSum _ _ hf]
  change (∑ i, ∑ j, f (sqDist X (σ i) (σ j))) = _
  trans ∑ i, ∑ j, f (sqDist X (σ i) j)
  · exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => f (sqDist X (σ i) j))
  exact Equiv.sum_comp σ (fun i => ∑ j, f (sqDist X i j))

theorem relabel (a b : Fin 6) (hij : a ≠ b) :
    ∃ σ : Perm, σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Fin 6) a
  refine ⟨(Equiv.swap 1 (τ b)).trans τ, ?_, ?_⟩
  · have hn : 0 ≠ τ b := by
      intro ht
      have := congrArg τ ht
      simp [τ] at this
      exact hij this
    simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 6) ≠ 1) hn, τ]
  · simp [τ]

end Six
open Six
open Six in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_upper : CollisionFree fan ∧ ljEnergy 2 6 fan ≤ U6 := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      norm_num [sqDist, fan, Fin.sum_univ_two]
  · norm_num [ljEnergy, pairs6, ljPair, sqDist, fan, Fin.sum_univ_two, U6]


theorem lj6_star_bound (X : Config 2 6) (hf : CollisionFree X)
    (he : ljEnergy 2 6 X ≤ U6)
    (i j : Fin 6) (hne : i ≠ j) : (21/25:ℝ)^2 ≤ sqDist X i j := by
  have b := lj2d_sublevel_star_budget_rmin (by decide : 2 ≤ 6) X U6
    (-1435604751/200000000) he (fun f => lj5_subcluster_lower _
      (fun a b h => hf _ _ (f.injective.ne h))) i j hne
  by_contra! h
  have t := ljPair_strictAntiOn (show sqDist X i j ∈ Set.Ioc (0:ℝ) 1 from
    ⟨hf i j hne, by linarith⟩) (show (21/25:ℝ)^2 ∈ Set.Ioc 0 1 by norm_num) h
  norm_num [U6] at b
  linarith [show (2:ℝ) < ljPair ((21/25)^2) by norm_num [ljPair]]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_far (x y : ℝ) (h : 9/2 ≤ x+y) :
    -1065/1000 ≤ ljPair x + ljPair y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this y x (by linarith) (by linarith)
  have mono (a b : ℝ) (l : 1 ≤ a) (t : a ≤ b) :=
    ljPair_strictMonoOn.monotoneOn l (l.trans t) t
  by_cases t : x ≤ 13/10
  · refine le_trans ?_ (add_le_add (ljPair_ge_neg_one x)
      (mono (32/10) y (by norm_num) (by linarith)))
    norm_num [ljPair]
  refine le_trans ?_ (add_le_add (mono (13/10) x (by norm_num) (by linarith))
    (mono (9/4) y (by norm_num) (by linarith)))
  norm_num [ljPair]

theorem Six.tail4 (X : Config 2 6) (hf : CollisionFree X) :
    -5073420859/1000000000 ≤ ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) +
      (ljPair (sqDist X 2 5) + (ljPair (sqDist X 3 4) +
        (ljPair (sqDist X 3 5) + ljPair (sqDist X 4 5))))) := by
  have t := lj4_subcluster_lower (fun i => X i.succ.succ)
    (fun _ _ h => hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne h)))
  norm_num [ljEnergy,Pilot.pairs4] at t
  rw [neg_div]
  exact t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_diameter (X : Config 2 6) (hf : CollisionFree X) (he : ljEnergy 2 6 X ≤ U6) :
    sqDist X 0 1 < 9 := by
  by_contra! h
  have t (i : Fin 6) : -1065/1000 ≤ ljPair (sqDist X 0 i) + ljPair (sqDist X 1 i) := by
    apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_far
    simp only [sqDist,Fin.sum_univ_two] at h ⊢
    linarith [sq_nonneg (X 0 0 + X 1 0 - 2*X i 0),sq_nonneg (X 0 1 + X 1 1 - 2*X i 1)]
  have u := ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 9 by norm_num)
    (show 1 ≤ sqDist X 0 1 by linarith) h
  norm_num [ljEnergy,pairs6,U6] at he
  linarith only [he,u,show -(1:ℝ)/100 ≤ ljPair 9 by norm_num [ljPair],
    tail4 X hf,t 2,t 3,t 4,t 5]

theorem lj6_sublevel_bounds (X : Config 2 6) (hf : CollisionFree X)
    (he : ljEnergy 2 6 X ≤ U6) (i j : Fin 6) (hne : i ≠ j) :
    (21/25:ℝ)^2 ≤ sqDist X i j ∧ sqDist X i j < 9 := by
  obtain ⟨σ,ha,hb⟩ := relabel i j hne
  have e : ljEnergy 2 6 (X ∘ σ) = ljEnergy 2 6 X := invariant X σ ljPair (by norm_num [ljPair])
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_diameter (X ∘ σ) (fun _ _ h => hf _ _ (σ.injective.ne h)) (e.le.trans he)
  change sqDist X (σ 0) (σ 1) < _ at t
  rw [ha,hb] at t
  exact ⟨lj6_star_bound X hf he i j hne,by linarith⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_diff (X : Config 2 6) (hf : CollisionFree X) :
    DifferentiableAt ℝ (ljEnergy 2 6) X := by
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have h := (hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  have hd : DifferentiableAt ℝ (fun Z : Config 2 6 => sqDist Z p.1 p.2) X := by
    simp only [sqDist, Fin.sum_univ_two]
    fun_prop
  exact ((hd.inv h).pow 6).sub (differentiableAt_const _ |>.mul ((hd.inv h).pow 3))

theorem lj6_global_minimizer_stationary (X : Config 2 6)
    (h : GlobalMinimizer (ljEnergy 2 6) X) : Stationary (ljEnergy 2 6) X :=
  global_minimizer_stationary h (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_diff X h.1)

def _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_domain : Set (Config 2 6) :=
  Set.Icc (fun _ _ => -3) (fun _ _ => 3) ∩
    {X | ∀ i j, i ≠ j → (21 / 25 : ℝ)^2 ≤ sqDist X i j}

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_compact_domain : IsCompact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_domain := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  unfold sqDist
  fun_prop

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_free_domain {X : Config 2 6} (h : X ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_domain) : CollisionFree X :=
  fun i j hij => lt_of_lt_of_le (by norm_num) (h.2 i j hij)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_normalize (X : Config 2 6) (hf : CollisionFree X) (he : ljEnergy 2 6 X ≤ U6) :
    ∃ Y ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_domain, ljEnergy 2 6 Y = ljEnergy 2 6 X := by
  let Y : Config 2 6 := fun i k => X i k - X 0 k
  have dist (i j : Fin 6) : sqDist Y i j = sqDist X i j := by
    simp [sqDist, Y]
  have b := lj6_sublevel_bounds X hf he
  have cube (i : Fin 6) (k : Fin 2) : -3 ≤ Y i k ∧ Y i k ≤ 3 := by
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

theorem lj6_global_minimizer_exists :
    ∃ X : Config 2 6, GlobalMinimizer (ljEnergy 2 6) X ∧
      ljEnergy 2 6 X ≤ U6 := by
  obtain ⟨W, hw, ew⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_normalize fan _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_upper.1 _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_upper.2
  have hc : ContinuousOn (ljEnergy 2 6) _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_domain :=
    fun X hx => (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_diff X (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_free_domain hx)).continuousAt.continuousWithinAt
  obtain ⟨X,hx,hmin⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_compact_domain.exists_isMinOn ⟨W,hw⟩ hc
  have e : ljEnergy 2 6 X ≤ U6 := (hmin hw).trans (ew.le.trans _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_upper.2)
  refine ⟨X, ⟨_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_free_domain hx, ?_⟩, e⟩
  intro Z hz
  rcases le_total (ljEnergy 2 6 Z) U6 with h|h
  · obtain ⟨Y,hy,ey⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_normalize Z hz h
    exact (hmin hy).trans ey.le
  · exact e.trans h

theorem lj6_minimum_upper (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X) :
    ljEnergy 2 6 X ≤ U6 :=
  (h.2 fan _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_upper.1).trans _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Attainment_upper.2

end
end MorseAnd2DLJ
