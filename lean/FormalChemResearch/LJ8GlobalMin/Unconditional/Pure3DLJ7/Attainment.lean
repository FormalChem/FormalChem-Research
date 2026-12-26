module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Witness

@[expose] public section
set_option warningAsError false

/-! The six-point bound controls the incident losses. The five-point bound
excludes large diameters. Translation then reduces attainment to compactness. -/

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ7
noncomputable section

abbrev Pair := Fin 7 × Fin 7
def star (i : Fin 7) := (unorderedPairs 7).filter fun p => p.1 = i ∨ p.2 = i

theorem star_loss (X : Config 7) (hf : CollisionFree X) (he : ljEnergy X ≤ upper) (i : Fin 7) :
    ∑ p ∈ star i, loss (sqDist X p.1 p.2) ≤ 221/100 := by
  let Y : Config 6 := X ∘ i.succAbove
  have hy : CollisionFree Y := fun _ _ hn => hf _ _ ((Fin.strictMono_succAbove i).injective.ne hn)
  have ht : ∑ p ∈ unorderedPairs 7, loss (sqDist X p.1 p.2) = ljEnergy X + 21 := by
    have h (x : ℝ) : loss x = ljPair x + 1 := by rw [ljPair_eq_square]; unfold loss; ring
    simp [h, sum_add_distrib, ljEnergy, show (unorderedPairs 7).card = 21 by decide]
  let f : Pure3DLJ6.Pair ↪ Pair :=
    ⟨fun p => (i.succAbove p.1, i.succAbove p.2), fun _ _ e => Prod.ext
      ((Fin.strictMono_succAbove i).injective (congrArg Prod.fst e))
      ((Fin.strictMono_succAbove i).injective (congrArg Prod.snd e))⟩
  let S := (unorderedPairs 6).map f
  have hn : Disjoint (star i) S := by
    apply disjoint_left.mpr
    intro p hp h'
    obtain ⟨r,_,rfl⟩ := mem_map.mp h'
    exact (mem_filter.mp hp).2.elim (i.succAbove_ne r.1) (i.succAbove_ne r.2)
  have hs : star i ∪ S ⊆ unorderedPairs 7 := by
    intro p hp
    rcases mem_union.mp hp with hm|hm
    · exact (mem_filter.mp hm).1
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hm
    exact mem_filter.mpr ⟨mem_univ _,Fin.strictMono_succAbove i (mem_filter.mp hr).2⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun p => loss (sqDist X p.1 p.2)) hs
    (fun _ _ _ => sq_nonneg _))
  rw [sum_union hn, sum_map] at hh
  change (∑ p ∈ star i, loss (sqDist X p.1 p.2)) +
    (∑ p ∈ unorderedPairs 6, loss (Pure3DLJ6.q Y p)) ≤ _ at hh
  rw [Pure3DLJ6.total_loss,ht] at hh
  unfold upper at he
  linarith only [he,hh,Pure3DLJ6.lj3d_n6_energy_lower_bound Y hy]

theorem lower_of_loss {x : ℝ} (hx : 0 < x) (hl : loss x ≤ 221/100) :
    73/100 ≤ x := by
  by_contra! hn
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (73/100)⁻¹) (inv_anti₀ hx hn.le) 3
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (73/100)⁻¹^3 - 1)
    (show (73/100)⁻¹^3 - 1 ≤ x⁻¹^3 - 1 by linarith only [hv]) 2
  unfold loss at hl
  rw [← neg_sub,even_two.neg_pow] at hl
  exact (by norm_num : (221:ℝ)/100 < ((73/100)⁻¹^3-1)^2).not_ge (hs.trans hl)

theorem separated (X : Config 7) (hf : CollisionFree X) (he : ljEnergy X ≤ upper)
    (i j : Fin 7) (hij : i ≠ j) : 73/100 ≤ sqDist X i j := by
  have aux (a b : Fin 7) (h : a < b) : 73/100 ≤ sqDist X a b := by
    have hm : (a,b) ∈ star a := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h⟩,Or.inl rfl⟩
    have hu := (single_le_sum (f := fun p : Pair => loss (sqDist X p.1 p.2))
      (fun _ _ => sq_nonneg _) hm).trans (star_loss X hf he a)
    exact lower_of_loss (hf a b h.ne) hu
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux i j h
  · rw [sq_symm]; exact aux j i h

theorem far (x y : ℝ) (h : 3 ≤ x+y) : -7/5 ≤ ljPair x + ljPair y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]; exact this y x (by linarith) (by linarith)
  have mono (a b : ℝ) (l : 1 ≤ a) (t : a ≤ b) :=
    LJ8UpperAndSeparation.ljPair_strictMonoOn.monotoneOn l (l.trans t) t
  by_cases t : x ≤ 13/10
  · refine le_trans ?_ (add_le_add (ljPair_ge_neg_one x)
      (mono (17/10) y (by norm_num) (by linarith)))
    norm_num [ljPair]
  refine le_trans ?_ (add_le_add (mono (13/10) x (by norm_num) (by linarith))
    (mono (3/2) y (by norm_num) (by linarith)))
  norm_num [ljPair]

set_option maxHeartbeats 1500000 in
theorem diameter (X : Config 7) (hf : CollisionFree X) (he : ljEnergy X ≤ upper) :
    sqDist X 0 1 < 6 := by
  by_contra! h
  have t (i : Fin 7) : -7/5 ≤ ljPair (sqDist X 0 i) + ljPair (sqDist X 1 i) := by
    apply far
    simp only [sqDist,Fin.sum_univ_three] at h ⊢
    linarith [sq_nonneg (X 0 0 + X 1 0 - 2*X i 0),sq_nonneg (X 0 1 + X 1 1 - 2*X i 1),
      sq_nonneg (X 0 2 + X 1 2 - 2*X i 2)]
  have u := LJ8UpperAndSeparation.ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 6 by norm_num)
    (show 1 ≤ sqDist X 0 1 by linarith) h
  have v := lj3d_n5_energy_lower_bound (fun i => X i.succ.succ)
    (fun i j ne => hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne ne)))
  rw [show ljEnergy (fun i : Fin 5 => X i.succ.succ) =
      ∑ p ∈ unorderedPairs 5, ljPair (sqDist X p.1.succ.succ p.2.succ.succ) from rfl] at v
  norm_num [show unorderedPairs 5 = {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)}
    from by decide, Fin.succ] at v
  norm_num [ljEnergy,pairs7,upper] at he
  linarith only [he,u,show -(1:ℝ)/100 ≤ ljPair 6 by norm_num [ljPair],v,t 2,t 3,t 4,t 5,t 6]

theorem sublevel_bounds (X : Config 7) (hf : CollisionFree X) (he : ljEnergy X ≤ upper)
    (i j : Fin 7) (hne : i ≠ j) : 73/100 ≤ sqDist X i j ∧ sqDist X i j < 6 := by
  obtain ⟨σ,ha,hb⟩ := relabel i j hne
  have t := diameter (X ∘ σ) (fun _ _ h => hf _ _ (σ.injective.ne h))
    ((Pure3DLJ6.energy_perm X σ).le.trans he)
  change sqDist X (σ 0) (σ 1) < _ at t
  rw [ha,hb] at t
  exact ⟨separated X hf he i j hne,t⟩

theorem diff (X : Config 7) (hf : CollisionFree X) :
    DifferentiableAt ℝ (@ljEnergy 7) X := by
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have h := (hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  have hd : DifferentiableAt ℝ (fun Z : Config 7 => sqDist Z p.1 p.2) X := by
    simp only [sqDist, Fin.sum_univ_three]
    fun_prop
  exact ((hd.inv h).pow 6).sub (differentiableAt_const _ |>.mul ((hd.inv h).pow 3))

def domain : Set (Config 7) :=
  Set.Icc (fun _ _ => -3) (fun _ _ => 3) ∩
    {X | ∀ i j, i ≠ j → 73/100 ≤ sqDist X i j}

theorem compact_domain : IsCompact domain := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  unfold sqDist
  fun_prop

theorem free_domain {X : Config 7} (h : X ∈ domain) : CollisionFree X :=
  fun i j hij => lt_of_lt_of_le (by norm_num) (h.2 i j hij)

theorem normalize (X : Config 7) (hf : CollisionFree X) (he : ljEnergy X ≤ upper) :
    ∃ Y ∈ domain, ljEnergy Y = ljEnergy X := by
  let Y : Config 7 := fun i k => X i k - X 0 k
  have dist (i j : Fin 7) : sqDist Y i j = sqDist X i j := by
    simp [sqDist, Y]
  have b := sublevel_bounds X hf he
  have cube (i : Fin 7) (k : Fin 3) : -3 ≤ Y i k ∧ Y i k ≤ 3 := by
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

theorem attainment :
    ∃ X : Config 7, Minimizer X ∧
      ljEnergy X ≤ upper := by
  obtain ⟨W, hw, ew⟩ := normalize witness lj3d_n7_witness.1 lj3d_n7_witness.2.2.le
  have hc : ContinuousOn (@ljEnergy 7) domain :=
    fun X hx => (diff X (free_domain hx)).continuousAt.continuousWithinAt
  obtain ⟨X,hx,hmin⟩ := compact_domain.exists_isMinOn ⟨W,hw⟩ hc
  have e : ljEnergy X ≤ upper := (hmin hw).trans (ew.le.trans lj3d_n7_witness.2.2.le)
  refine ⟨X, ⟨free_domain hx, ?_⟩, e⟩
  intro Z hz
  rcases le_total (ljEnergy Z) upper with h|h
  · obtain ⟨Y,hy,ey⟩ := normalize Z hz h
    exact (hmin hy).trans ey.le
  · exact e.trans h

end
end Pure3DLJ7
