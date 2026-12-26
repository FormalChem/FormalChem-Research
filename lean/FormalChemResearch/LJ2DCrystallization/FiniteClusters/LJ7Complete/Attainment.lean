module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
set_option maxHeartbeats 4000000
noncomputable section

abbrev U7 : ℝ := -1253486651767/100000000000

theorem lj7_subcluster_lower (X : Config 2 7) (hf : CollisionFree X)
    (f : Fin 6 ↪ Fin 7) : -187165487/20000000 ≤ ljEnergy 2 6 (X ∘ f) :=
  lj6_subcluster_lower _ (fun _ _ h => hf _ _ (f.injective.ne h))

namespace Seven
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Equilibrium squared radius of the regular hexagon. -/
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_radius_exists : ∃ q : ℝ, q ∈ Set.Icc (992/1000:ℝ) (993/1000) ∧
    q^3 = 11952857/12211776 := by
  exact intermediate_value_Icc (by norm_num : (992/1000:ℝ) ≤ 993/1000)
    (show ContinuousOn (fun x : ℝ => x^3) _ by fun_prop)
    (show (11952857/12211776:ℝ) ∈ Set.Icc ((992/1000:ℝ)^3) ((993/1000:ℝ)^3) by
      constructor <;> norm_num)

def radiusSq := Classical.choose _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_radius_exists
theorem radius_spec : radiusSq ∈ Set.Icc (992/1000:ℝ) (993/1000) ∧
    radiusSq^3 = 11952857/12211776 := Classical.choose_spec _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_radius_exists

theorem radius_pos : 0 < radiusSq := by linarith [radius_spec.1.1]

/-- Outer cyclic order 0,1,3,5,4,2 and center 6. -/
def hexagon : Config 2 7 :=
  let a := Real.sqrt radiusSq
  let b := Real.sqrt (3*radiusSq)
  ![![a,0],![a/2,b/2],![a/2,-b/2],![-a/2,b/2],![-a/2,-b/2],![-a,0],![0,0]]

theorem pairs7 : unorderedPairs 7 =
    {(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)} := by
  decide +kernel

theorem sym (X : Config 2 7) (i j : Fin 7) : sqDist X j i = sqDist X i j := by
  simp only [sqDist,Fin.sum_univ_two]; ring

abbrev Perm := Equiv.Perm (Fin 7)
set_option maxHeartbeats 4000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_doubleSum (X : Config 2 7) (f : ℝ → ℝ) (hf : f 0 = 0) :
    2 * (∑ p ∈ unorderedPairs 7, f (sqDist X p.1 p.2)) =
    ∑ i, ∑ j, f (sqDist X i j) := by
  have hd (i : Fin 7) : sqDist X i i = 0 := by simp [sqDist]
  norm_num [pairs7,Fin.sum_univ_succ,hd,hf]
  simp only [sym X 0 1,sym X 0 2,sym X 0 3,sym X 1 2,sym X 1 3,sym X 2 3,
    sym X 0 4,sym X 1 4,sym X 2 4,sym X 3 4,
    sym X 0 5,sym X 1 5,sym X 2 5,sym X 3 5,sym X 4 5,
    sym X 0 6,sym X 1 6,sym X 2 6,sym X 3 6,sym X 4 6,sym X 5 6]
  ring

theorem invariant (X : Config 2 7) (σ : Perm) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ p ∈ unorderedPairs 7, f (sqDist (X ∘ σ) p.1 p.2)) =
      ∑ p ∈ unorderedPairs 7, f (sqDist X p.1 p.2) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_doubleSum _ _ hf, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_doubleSum _ _ hf]
  change (∑ i, ∑ j, f (sqDist X (σ i) (σ j))) = _
  trans ∑ i, ∑ j, f (sqDist X (σ i) j)
  · exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => f (sqDist X (σ i) j))
  exact Equiv.sum_comp σ (fun i => ∑ j, f (sqDist X i j))

theorem relabel (a b : Fin 7) (hij : a ≠ b) :
    ∃ σ : Perm, σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Fin 7) a
  refine ⟨(Equiv.swap 1 (τ b)).trans τ, ?_, ?_⟩
  · have hn : 0 ≠ τ b := by
      intro ht
      have := congrArg τ ht
      simp [τ] at this
      exact hij this
    simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 7) ≠ 1) hn, τ]
  · simp [τ]

theorem distances :
    sqDist hexagon 0 1 = 1*radiusSq ∧
    sqDist hexagon 0 2 = 1*radiusSq ∧
    sqDist hexagon 0 3 = 3*radiusSq ∧
    sqDist hexagon 0 4 = 3*radiusSq ∧
    sqDist hexagon 0 5 = 4*radiusSq ∧
    sqDist hexagon 0 6 = 1*radiusSq ∧
    sqDist hexagon 1 2 = 3*radiusSq ∧
    sqDist hexagon 1 3 = 1*radiusSq ∧
    sqDist hexagon 1 4 = 4*radiusSq ∧
    sqDist hexagon 1 5 = 3*radiusSq ∧
    sqDist hexagon 1 6 = 1*radiusSq ∧
    sqDist hexagon 2 3 = 4*radiusSq ∧
    sqDist hexagon 2 4 = 1*radiusSq ∧
    sqDist hexagon 2 5 = 3*radiusSq ∧
    sqDist hexagon 2 6 = 1*radiusSq ∧
    sqDist hexagon 3 4 = 3*radiusSq ∧
    sqDist hexagon 3 5 = 1*radiusSq ∧
    sqDist hexagon 3 6 = 1*radiusSq ∧
    sqDist hexagon 4 5 = 1*radiusSq ∧
    sqDist hexagon 4 6 = 1*radiusSq ∧
    sqDist hexagon 5 6 = 1*radiusSq := by
  have a := Real.sq_sqrt radius_pos.le
  have b := Real.sq_sqrt (show 0 ≤ 3*radiusSq by linarith [radius_pos])
  simp [sqDist, hexagon, Fin.sum_univ_two, -Real.sqrt_mul]
  repeat' apply And.intro
  all_goals linarith only [a,b]

theorem hexagon_free : CollisionFree hexagon := by
  obtain ⟨d01,d02,d03,d04,d05,d06,d12,d13,d14,d15,d16,d23,d24,d25,d26,d34,d35,d36,d45,d46,d56⟩ := distances
  intro i j h
  have t : ∀ i j : Fin 7, i < j → 0 < sqDist hexagon i j := by
    intro u v uv
    fin_cases u <;> fin_cases v <;> try (exfalso; revert uv; decide)
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d01.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d02.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d03.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d04.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d05.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d06.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d12.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d13.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d14.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d15.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d16.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d23.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d24.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d25.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d26.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d34.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d35.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d36.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d45.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d46.symm
    · exact lt_of_lt_of_eq (mul_pos (by norm_num) radius_pos) d56.symm
  rcases lt_or_gt_of_ne h with a|a
  · exact t _ _ a
  rw [sym hexagon j i]
  exact t _ _ a

theorem hexagon_energy : ljEnergy 2 7 hexagon =
    12*ljPair radiusSq + 6*ljPair (3*radiusSq) + 3*ljPair (4*radiusSq) := by
  obtain ⟨d01,d02,d03,d04,d05,d06,d12,d13,d14,d15,d16,d23,d24,d25,d26,d34,d35,d36,d45,d46,d56⟩ := distances
  norm_num [ljEnergy, pairs7,d01,d02,d03,d04,d05,d06,d12,d13,d14,d15,d16,d23,d24,d25,d26,d34,d35,d36,d45,d46,d56]
  ring

theorem upper : ljEnergy 2 7 hexagon ≤ U7 := by
  rw [hexagon_energy]
  have h (x : ℝ) : ljPair x = (x^3)⁻¹^2-2*(x^3)⁻¹ := by
    unfold ljPair
    rw [← inv_pow]
    ring
  simp only [h,mul_pow,radius_spec.2]
  norm_num [U7]

end Seven
open Seven

theorem lj7_star_bound (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7)
    (i j : Fin 7) (hne : i ≠ j) : (21/25:ℝ)^2 ≤ sqDist X i j := by
  have b := lj2d_sublevel_star_budget_rmin (by decide : 2 ≤ 7) X U7
    (-187165487/20000000) he (fun f => lj6_subcluster_lower _
      (fun a b h => hf _ _ (f.injective.ne h))) i j hne
  by_contra! h
  have t := ljPair_strictAntiOn (show sqDist X i j ∈ Set.Ioc (0:ℝ) 1 from
    ⟨hf i j hne, by linarith⟩) (show (21/25:ℝ)^2 ∈ Set.Ioc 0 1 by norm_num) h
  norm_num [U7] at b
  linarith [show (2:ℝ) < ljPair ((21/25)^2) by norm_num [ljPair]]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_far (x y : ℝ) (h : 9/2 ≤ x+y) :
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

theorem Seven.tail5 (X : Config 2 7) (hf : CollisionFree X) :
    -1435604751/200000000 ≤ ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 2 6) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 3 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6)))))))))) := by
  have t := lj5_subcluster_lower (fun i => X i.succ.succ)
    (fun _ _ h => hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne h)))
  norm_num [ljEnergy,Five.pairs5] at t
  rw [neg_div]
  exact t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_diameter (X : Config 2 7) (hf : CollisionFree X) (he : ljEnergy 2 7 X ≤ U7) :
    sqDist X 0 1 < 9 := by
  by_contra! h
  have t (i : Fin 7) : -1065/1000 ≤ ljPair (sqDist X 0 i) + ljPair (sqDist X 1 i) := by
    apply _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_far
    simp only [sqDist,Fin.sum_univ_two] at h ⊢
    linarith [sq_nonneg (X 0 0 + X 1 0 - 2*X i 0),sq_nonneg (X 0 1 + X 1 1 - 2*X i 1)]
  have u := ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 9 by norm_num)
    (show 1 ≤ sqDist X 0 1 by linarith) h
  norm_num [ljEnergy,pairs7,U7] at he
  linarith only [he,u,show -(1:ℝ)/100 ≤ ljPair 9 by norm_num [ljPair],
    tail5 X hf,t 2,t 3,t 4,t 5,t 6]

theorem lj7_sublevel_bounds (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7) (i j : Fin 7) (hne : i ≠ j) :
    (21/25:ℝ)^2 ≤ sqDist X i j ∧ sqDist X i j < 9 := by
  obtain ⟨σ,ha,hb⟩ := relabel i j hne
  have e : ljEnergy 2 7 (X ∘ σ) = ljEnergy 2 7 X := invariant X σ ljPair (by norm_num [ljPair])
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_diameter (X ∘ σ) (fun _ _ h => hf _ _ (σ.injective.ne h)) (e.le.trans he)
  change sqDist X (σ 0) (σ 1) < _ at t
  rw [ha,hb] at t
  exact ⟨lj7_star_bound X hf he i j hne,by linarith⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_diff (X : Config 2 7) (hf : CollisionFree X) :
    DifferentiableAt ℝ (ljEnergy 2 7) X := by
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have h := (hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  have hd : DifferentiableAt ℝ (fun Z : Config 2 7 => sqDist Z p.1 p.2) X := by
    simp only [sqDist, Fin.sum_univ_two]
    fun_prop
  exact ((hd.inv h).pow 6).sub (differentiableAt_const _ |>.mul ((hd.inv h).pow 3))

theorem lj7_global_minimizer_stationary (X : Config 2 7)
    (h : GlobalMinimizer (ljEnergy 2 7) X) : Stationary (ljEnergy 2 7) X :=
  global_minimizer_stationary h (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_diff X h.1)

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_domain : Set (Config 2 7) :=
  Set.Icc (fun _ _ => -3) (fun _ _ => 3) ∩
    {X | ∀ i j, i ≠ j → (21 / 25 : ℝ)^2 ≤ sqDist X i j}

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_compact_domain : IsCompact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_domain := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  unfold sqDist
  fun_prop

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_free_domain {X : Config 2 7} (h : X ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_domain) : CollisionFree X :=
  fun i j hij => lt_of_lt_of_le (by norm_num) (h.2 i j hij)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_normalize (X : Config 2 7) (hf : CollisionFree X) (he : ljEnergy 2 7 X ≤ U7) :
    ∃ Y ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_domain, ljEnergy 2 7 Y = ljEnergy 2 7 X := by
  let Y : Config 2 7 := fun i k => X i k - X 0 k
  have dist (i j : Fin 7) : sqDist Y i j = sqDist X i j := by
    simp [sqDist, Y]
  have b := lj7_sublevel_bounds X hf he
  have cube (i : Fin 7) (k : Fin 2) : -3 ≤ Y i k ∧ Y i k ≤ 3 := by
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

theorem lj7_global_minimizer_exists :
    ∃ X : Config 2 7, GlobalMinimizer (ljEnergy 2 7) X ∧
      ljEnergy 2 7 X ≤ U7 := by
  obtain ⟨W, hw, ew⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_normalize hexagon hexagon_free upper
  have hc : ContinuousOn (ljEnergy 2 7) _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_domain :=
    fun X hx => (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_diff X (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_free_domain hx)).continuousAt.continuousWithinAt
  obtain ⟨X,hx,hmin⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_compact_domain.exists_isMinOn ⟨W,hw⟩ hc
  have e : ljEnergy 2 7 X ≤ U7 := (hmin hw).trans (ew.le.trans upper)
  refine ⟨X, ⟨_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_free_domain hx, ?_⟩, e⟩
  intro Z hz
  rcases le_total (ljEnergy 2 7 Z) U7 with h|h
  · obtain ⟨Y,hy,ey⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Attainment_normalize Z hz h
    exact (hmin hy).trans ey.le
  · exact e.trans h

theorem lj7_minimum_upper (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljEnergy 2 7 X ≤ U7 :=
  (h.2 hexagon hexagon_free).trans upper

end
end MorseAnd2DLJ
