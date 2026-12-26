module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section

open Reduced Curvature Rhombus in
set_option maxHeartbeats 2000000 in
theorem lj4_subcluster_lower (Y : Config 2 4) (hf : CollisionFree Y) :
    -5073420859/1000000000 ≤ ljEnergy 2 4 Y := by
  obtain ⟨X,h,_⟩ := lj4_global_minimizer_exists
  refine le_trans ?_ (h.2 Y hf)
  obtain ⟨a,b,ha,hb,hs,he,_⟩ := lj4_global_minimizer_shape X h
  obtain ⟨u,v⟩ := critical h (by linarith) (by linarith [hb.1]) he
  have e := contraction hs hb (show side ∈ band by norm_num [side,band])
    (show base ∈ band by norm_num [base,band]) (le_max_left _ _) (le_max_right _ _)
  rw [u,v] at e
  have ds : |sideStep side base - side| ≤ 1/100000000000 := by
    norm_num [sideStep,side,base,g]
  have db : |baseStep side base - base| ≤ 1/100000000000 := by
    norm_num [baseStep,side,base,g]
  have close : max (|((a+b)/4)-side|) (|b-base|) ≤ 6/100000000000 := by
    have t := max_le ((abs_sub_le ((a+b)/4) (sideStep side base) side).trans
      (add_le_add e.1 ds)) ((abs_sub_le b (baseStep side base) base).trans (add_le_add e.2 db))
    linarith only [t]
  rw [max_le_iff,abs_le,abs_le] at close
  unfold side base at close
  obtain ⟨⟨l,r⟩,⟨m,n⟩⟩ := close
  have A := ljPair_strictMonoOn.monotoneOn
    (show (1:ℝ) ≤ 29799441534/10000000000 by norm_num)
    (show 1 ≤ a by linarith) (by linarith)
  have B := ljPair_strictMonoOn.monotoneOn
    (show (1:ℝ) ≤ 10041702072/10000000000 by norm_num)
    (show 1 ≤ b by linarith) (by linarith)
  have S := ljPair_strictAntiOn.antitoneOn
    (show (a+b)/4 ∈ Set.Ioc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show (9960285904/10000000000:ℝ) ∈ Set.Ioc 0 1 by norm_num) (by linarith)
  rw [he,value]
  refine le_trans ?_ (add_le_add (add_le_add A B) (mul_le_mul_of_nonneg_left S (by norm_num : (0:ℝ) ≤ 4)))
  norm_num [ljPair]

abbrev _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U : ℝ := -717802375449/100000000000

def Five.trapezoid : Config 2 5 :=
  ![![996780758/10^9,0],![-996780758/10^9,0],![498053994/10^9,864459257/10^9],
    ![-498053994/10^9,864459257/10^9],![0,-2698740/10^9]]

open Five in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_upper : CollisionFree trapezoid ∧ ljEnergy 2 5 trapezoid ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      norm_num [sqDist, trapezoid, Fin.sum_univ_two]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, trapezoid, Fin.sum_univ_two, Fin.lt_def, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U]

theorem lj5_star_bound (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000)
    (i j : Fin 5) (hne : i ≠ j) : (541/625:ℝ)^2 ≤ sqDist X i j := by
  have b := lj2d_sublevel_star_budget_rmin (by decide : 2 ≤ 5) X _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U
    (-5073420859/1000000000) he (fun f => lj4_subcluster_lower _
      (fun a b h => hf _ _ (f.injective.ne h))) i j hne
  by_contra! h
  have t := ljPair_strictAntiOn (show sqDist X i j ∈ Set.Ioc (0:ℝ) 1 from
    ⟨hf i j hne, by linarith⟩) (show (541/625:ℝ)^2 ∈ Set.Ioc 0 1 by norm_num) h
  norm_num [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U] at b
  linarith [show (896:ℝ)/1000 < ljPair ((541/625)^2) by norm_num [ljPair]]

namespace Five
theorem pairs5 : unorderedPairs 5 =
    {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} := by
  decide +kernel

theorem sym (X : Config 2 5) (i j : Fin 5) : sqDist X j i = sqDist X i j := by
  simp only [sqDist,Fin.sum_univ_two]; ring

abbrev Perm := Equiv.Perm (Fin 5)
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_doubleSum (X : Config 2 5) (f : ℝ → ℝ) (hf : f 0 = 0) :
    2 * (∑ p ∈ unorderedPairs 5, f (sqDist X p.1 p.2)) =
    ∑ i, ∑ j, f (sqDist X i j) := by
  have hd (i : Fin 5) : sqDist X i i = 0 := by simp [sqDist]
  norm_num [pairs5,Fin.sum_univ_succ,hd,hf]
  simp only [sym X 0 1,sym X 0 2,sym X 0 3,sym X 1 2,sym X 1 3,sym X 2 3,
    sym X 0 4,sym X 1 4,sym X 2 4,sym X 3 4]
  ring

theorem invariant (X : Config 2 5) (σ : Perm) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ p ∈ unorderedPairs 5, f (sqDist (X ∘ σ) p.1 p.2)) =
      ∑ p ∈ unorderedPairs 5, f (sqDist X p.1 p.2) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_doubleSum _ _ hf, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_doubleSum _ _ hf]
  change (∑ i, ∑ j, f (sqDist X (σ i) (σ j))) = _
  trans ∑ i, ∑ j, f (sqDist X (σ i) j)
  · exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => f (sqDist X (σ i) j))
  exact Equiv.sum_comp σ (fun i => ∑ j, f (sqDist X i j))

theorem relabel (a b : Fin 5) (hij : a ≠ b) :
    ∃ σ : Perm, σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Fin 5) a
  refine ⟨(Equiv.swap 1 (τ b)).trans τ, ?_, ?_⟩
  · have hn : 0 ≠ τ b := by
      intro ht
      have := congrArg τ ht
      simp [τ] at this
      exact hij this
    simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) hn, τ]
  · simp [τ]

end Five
open Five
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_cell {x y : ℝ} (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) (e : c ≤ ljPair a + ljPair b) :
    c ≤ ljPair x + ljPair y :=
  e.trans (add_le_add (ljPair_strictMonoOn.monotoneOn ha (ha.trans hx) hx)
    (ljPair_strictMonoOn.monotoneOn hb (hb.trans hy) hy))

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_near (x y : ℝ) (h : 2645/1000 ≤ x+y) :
    -1470/1000 ≤ ljPair x + ljPair y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this y x (by linarith) (by linarith)
  by_cases h₁ : x ≤ 1101/1000
  · refine le_trans ?_ (add_le_add (ljPair_ge_neg_one x)
      (ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 1544/1000 by norm_num)
        (show 1 ≤ y by linarith) (by linarith)))
    norm_num [ljPair]
  by_cases h0 : x ≤ 1177/1000
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_cell (1101/1000) (1468/1000) <;> first | linarith | norm_num [ljPair]
  by_cases h1 : x ≤ 1268/1000
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_cell (1177/1000) (1377/1000) <;> first | linarith | norm_num [ljPair]
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_cell (1268/1000) (1322/1000) <;> first | linarith | norm_num [ljPair]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_far (x y : ℝ) (h : 3140/1000 ≤ x+y) :
    -1220/1000 ≤ ljPair x + ljPair y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this y x (by linarith) (by linarith)
  by_cases h₁ : x ≤ 1094/1000
  · refine le_trans ?_ (add_le_add (ljPair_ge_neg_one x)
      (ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 2046/1000 by norm_num)
        (show 1 ≤ y by linarith) (by linarith)))
    norm_num [ljPair]
  by_cases h0 : x ≤ 1253/1000
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_cell (1094/1000) (1887/1000) <;> first | linarith | norm_num [ljPair]
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_cell (1253/1000) (1569/1000) <;> first | linarith | norm_num [ljPair]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_diameter (X : Config 2 5) (hf : CollisionFree X) (he : ljEnergy 2 5 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U) :
    sqDist X 0 1 < 529/100 := by
  by_contra! h
  have t (i : Fin 5) : 2645/1000 ≤ sqDist X 0 i + sqDist X 1 i := by
    simp only [sqDist,Fin.sum_univ_two] at h ⊢
    linarith [sq_nonneg (X 0 0 + X 1 0 - 2*X i 0),sq_nonneg (X 0 1 + X 1 1 - 2*X i 1)]
  have spread : 3*(3140/1000) ≤ sqDist X 0 2 + sqDist X 1 2 +
      (sqDist X 0 3 + sqDist X 1 3) + (sqDist X 0 4 + sqDist X 1 4) := by
    have a := lj5_star_bound X hf he 2 3 (by decide)
    have b := lj5_star_bound X hf he 2 4 (by decide)
    have c := lj5_star_bound X hf he 3 4 (by decide)
    simp only [sqDist,Fin.sum_univ_two] at a b c h ⊢
    linarith [sq_nonneg (3*(X 0 0+X 1 0)-2*(X 2 0+X 3 0+X 4 0)),
      sq_nonneg (3*(X 0 1+X 1 1)-2*(X 2 1+X 3 1+X 4 1))]
  have long : -14/1000 ≤ ljPair (sqDist X 0 1) :=
    le_trans (by norm_num [ljPair] : (-14:ℝ)/1000 ≤ ljPair (529/100))
      (ljPair_strictMonoOn.monotoneOn (by norm_num : (1:ℝ) ≤ 529/100)
        (show 1 ≤ sqDist X 0 1 by linarith) h)
  have u := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_near _ _ (t 2)
  have v := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_near _ _ (t 3)
  have w := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_near _ _ (t 4)
  have p := ljPair_ge_neg_one (sqDist X 2 3)
  have q := ljPair_ge_neg_one (sqDist X 2 4)
  have r := ljPair_ge_neg_one (sqDist X 3 4)
  norm_num [ljEnergy,pairs5,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U] at he
  by_cases a : 3140/1000 ≤ sqDist X 0 2 + sqDist X 1 2
  · linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_far _ _ a]
  by_cases b : 3140/1000 ≤ sqDist X 0 3 + sqDist X 1 3
  · linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_far _ _ b]
  linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_far _ _ (show 3140/1000 ≤ sqDist X 0 4 + sqDist X 1 4 by linarith)]

theorem lj5_sublevel_bounds (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000) (i j : Fin 5) (hne : i ≠ j) :
    (541/625:ℝ)^2 ≤ sqDist X i j ∧ sqDist X i j < (23/10:ℝ)^2 := by
  obtain ⟨σ,ha,hb⟩ := relabel i j hne
  have e : ljEnergy 2 5 (X ∘ σ) = ljEnergy 2 5 X := invariant X σ ljPair (by norm_num [ljPair])
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_diameter (X ∘ σ) (fun _ _ h => hf _ _ (σ.injective.ne h)) (e.le.trans he)
  change sqDist X (σ 0) (σ 1) < _ at t
  rw [ha,hb] at t
  exact ⟨lj5_star_bound X hf he i j hne,by linarith⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_diff (X : Config 2 5) (hf : CollisionFree X) :
    DifferentiableAt ℝ (ljEnergy 2 5) X := by
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have h := (hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  have hd : DifferentiableAt ℝ (fun Z : Config 2 5 => sqDist Z p.1 p.2) X := by
    simp only [sqDist, Fin.sum_univ_two]
    fun_prop
  exact ((hd.inv h).pow 6).sub (differentiableAt_const _ |>.mul ((hd.inv h).pow 3))

theorem lj5_global_minimizer_stationary (X : Config 2 5)
    (h : GlobalMinimizer (ljEnergy 2 5) X) : Stationary (ljEnergy 2 5) X :=
  global_minimizer_stationary h (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_diff X h.1)

def _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_domain : Set (Config 2 5) :=
  Set.Icc (fun _ _ => -3) (fun _ _ => 3) ∩
    {X | ∀ i j, i ≠ j → (541 / 625 : ℝ)^2 ≤ sqDist X i j}

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_compact_domain : IsCompact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_domain := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  unfold sqDist
  fun_prop

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_free_domain {X : Config 2 5} (h : X ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_domain) : CollisionFree X :=
  fun i j hij => lt_of_lt_of_le (by norm_num) (h.2 i j hij)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_normalize (X : Config 2 5) (hf : CollisionFree X) (he : ljEnergy 2 5 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U) :
    ∃ Y ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_domain, ljEnergy 2 5 Y = ljEnergy 2 5 X := by
  let Y : Config 2 5 := fun i k => X i k - X 0 k
  have dist (i j : Fin 5) : sqDist Y i j = sqDist X i j := by
    simp [sqDist, Y]
  have b := lj5_sublevel_bounds X hf he
  have cube (i : Fin 5) (k : Fin 2) : -3 ≤ Y i k ∧ Y i k ≤ 3 := by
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

theorem lj5_global_minimizer_exists :
    ∃ X : Config 2 5, GlobalMinimizer (ljEnergy 2 5) X ∧
      ljEnergy 2 5 X ≤ -717802375449 / 100000000000 := by
  obtain ⟨W, hw, ew⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_normalize trapezoid _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_upper.1 _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_upper.2
  have hc : ContinuousOn (ljEnergy 2 5) _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_domain :=
    fun X hx => (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_diff X (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_free_domain hx)).continuousAt.continuousWithinAt
  obtain ⟨X,hx,hmin⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_compact_domain.exists_isMinOn ⟨W,hw⟩ hc
  have e : ljEnergy 2 5 X ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U := (hmin hw).trans (ew.le.trans _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_upper.2)
  refine ⟨X, ⟨_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_free_domain hx, ?_⟩, e⟩
  intro Z hz
  rcases le_total (ljEnergy 2 5 Z) _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_U with h|h
  · obtain ⟨Y,hy,ey⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_normalize Z hz h
    exact (hmin hy).trans ey.le
  · exact e.trans h

theorem lj5_minimum_upper (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X) :
    ljEnergy 2 5 X ≤ -717802375449/100000000000 :=
  (h.2 trapezoid _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_upper.1).trans _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Attainment_upper.2

end
end MorseAnd2DLJ
