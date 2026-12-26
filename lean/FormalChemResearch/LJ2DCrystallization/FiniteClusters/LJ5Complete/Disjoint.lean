module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Reflection

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
open Five

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_orderBound (X : Config 2 5) :
    sqDist X 0 3 + sqDist X 1 2 ≤ sqDist X 0 1 + sqDist X 0 2 + sqDist X 1 3 + sqDist X 2 3 := by
  simp only [sqDist,Fin.sum_univ_two]
  linarith [sq_nonneg (X 0 0+X 3 0-X 1 0-X 2 0),sq_nonneg (X 0 1+X 3 1-X 1 1-X 2 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_diagonal (X : Config 2 5) : 2*(sqDist X 0 4+sqDist X 1 4) ≤
    sqDist X 0 1 + 2*(defect X 0 2 3 + defect X 1 3 2) := by
  simp only [sqDist,defect,Fin.sum_univ_two]
  linarith [sq_nonneg (X 0 0-X 1 0+2*X 3 0-2*X 2 0),
    sq_nonneg (X 0 1-X 1 1+2*X 3 1-2*X 2 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_floorBound {q : ℝ} (hp : 0 < q) : 97/100 - loss q ≤ q := by
  rcases le_total 1 q with h|h
  · linarith [loss_nonneg q]
  have t : 3*(1-q) ≤ q⁻¹^3-1 := by
    field_simp
    linarith [mul_nonneg (sq_nonneg (1-q)) (show 0 ≤ 3*q^2+2*q+1 by positivity)]
  unfold loss ljPair
  linarith [sq_nonneg (q⁻¹^3-1-1/6)]

set_option maxHeartbeats 2500000 in
theorem Five.path_bound (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000)
    (a : 268/100 ≤ sqDist X 0 3) (b : 268/100 ≤ sqDist X 1 2)
    (u : 9/10 ≤ loss (sqDist X 0 3)) (v : 9/10 ≤ loss (sqDist X 1 2))
    (big : 9/5 ≤ sqDist X 0 1) :
    388/100 - 316/100*(1022/1000-loss (sqDist X 0 1)) ≤ sqDist X 0 1 := by
  have cost : loss (sqDist X 0 1) + loss (sqDist X 0 2) + loss (sqDist X 0 4) +
      loss (sqDist X 1 3) + loss (sqDist X 1 4) + loss (sqDist X 2 3) +
      loss (sqDist X 2 4) + loss (sqDist X 3 4) ≤ 1022/1000 := by
    norm_num [ljEnergy,pairs5] at he
    unfold loss at u v ⊢
    linarith only [he,u,v]
  have p02 := loss_nonneg (sqDist X 0 2)
  have p04 := loss_nonneg (sqDist X 0 4)
  have p13 := loss_nonneg (sqDist X 1 3)
  have p14 := loss_nonneg (sqDist X 1 4)
  have p23 := loss_nonneg (sqDist X 2 3)
  have p24 := loss_nonneg (sqDist X 2 4)
  have p34 := loss_nonneg (sqDist X 3 4)
  have lb : 686/1000 ≤ loss (sqDist X 0 1) := by
    unfold loss
    have t := ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 9/5 by norm_num)
      (show 1 ≤ sqDist X 0 1 by linarith) big
    linarith [show -(314:ℝ)/1000 ≤ ljPair (9/5) by norm_num [ljPair]]
  have t02 := Five.short (hf 0 2 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have t04 := Five.short (hf 0 4 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have t13 := Five.short (hf 1 3 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have t14 := Five.short (hf 1 4 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have t23 := Five.short (hf 2 3 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have t24 := Five.short (hf 2 4 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have t34 := Five.short (hf 3 4 (by decide))
    (by linarith only [lb,cost,p02,p04,p13,p14,p23,p24,p34])
  have m := reflect_bound X 0 2 3 t24.1 t04.1 t02.1 t34.1 t23.1 a
  have n := reflect_bound X 1 3 2 t34.1 t14.1 t13.1 t24.1
    (by rw [Five.sym X 2 3]; exact t23.1) b
  rw [Five.sym X 2 3] at n
  linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_diagonal X,m,n,cost,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_floorBound (hf 0 4 (by decide)),_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_floorBound (hf 1 4 (by decide)),
    t02.2,t04.2,t13.2,t14.2,t23.2,t24.2,t34.2,p02,p04,p13,p14,p23,p24,p34]

set_option maxHeartbeats 2500000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_disjoint (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000)
    (a : 268/100 ≤ sqDist X 0 3) (b : 268/100 ≤ sqDist X 1 2)
    (u : 9/10 ≤ loss (sqDist X 0 3)) (v : 9/10 ≤ loss (sqDist X 1 2))
    (c : sqDist X 0 1 ≤ 27/10) (d : sqDist X 0 2 ≤ sqDist X 0 1)
    (e : sqDist X 1 3 ≤ sqDist X 0 1) (f : sqDist X 2 3 ≤ sqDist X 0 1) : False := by
  have cost : loss (sqDist X 0 1) + loss (sqDist X 0 2) + loss (sqDist X 0 4) +
      loss (sqDist X 1 3) + loss (sqDist X 1 4) + loss (sqDist X 2 3) +
      loss (sqDist X 2 4) + loss (sqDist X 3 4) ≤ 1022/1000 := by
    norm_num [ljEnergy,pairs5] at he
    unfold loss at u v ⊢
    linarith only [he,u,v]
  have p02 := loss_nonneg (sqDist X 0 2)
  have p04 := loss_nonneg (sqDist X 0 4)
  have p13 := loss_nonneg (sqDist X 1 3)
  have p14 := loss_nonneg (sqDist X 1 4)
  have p23 := loss_nonneg (sqDist X 2 3)
  have p24 := loss_nonneg (sqDist X 2 4)
  have p34 := loss_nonneg (sqDist X 3 4)
  have big : 9/5 ≤ sqDist X 0 1 := by
    by_contra! t
    linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_orderBound X,a,b,Five.affine t.le,Five.affine (d.trans t.le),
      Five.affine (e.trans t.le),Five.affine (f.trans t.le),cost,p04,p14,p24,p34]
  have lb : 686/1000 ≤ loss (sqDist X 0 1) := by
    unfold loss
    have t := ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 9/5 by norm_num)
      (show 1 ≤ sqDist X 0 1 by linarith) big
    linarith [show -(314:ℝ)/1000 ≤ ljPair (9/5) by norm_num [ljPair]]
  have lower := Five.path_bound X hf he a b u v big
  linarith only [lower,c,lb]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_decode20 : ∀ a b c d e f g h i j : Bool,
    code a b c d e f g h i j = 20 →
    c = true ∧ e = true ∧ a = false ∧ b = false ∧ f = false ∧ h = false := by
  decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_strong {q : ℝ} (h : ljPair q < -1/10) : q ≤ 27/10 := by
  by_contra! t
  have u := ljPair_strictMonoOn (show (1:ℝ) ≤ 27/10 by norm_num) (show 1 ≤ q by linarith) t
  linarith [show -(1:ℝ)/10 ≤ ljPair (27/10) by norm_num [ljPair]]

theorem lj5_exclude_20 (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 20) : False := by
  unfold mask at hm
  obtain ⟨x,y,r,s,t,w⟩ := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_decode20 (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4)
    (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 2 3) (edge X 2 4) (edge X 3 4)) hm
  simp only [edge,decide_eq_true_eq,decide_eq_false_iff_not,not_le] at x y r s t w
  have a := Five.longEdge (lj5_global_minimizer_bounds X h 0 3 (by decide)).1 (by linarith only [x])
  have b := Five.longEdge (lj5_global_minimizer_bounds X h 1 2 (by decide)).1 (by linarith only [y])
  have u : 9/10 ≤ loss (sqDist X 0 3) := by unfold loss; linarith
  have v : 9/10 ≤ loss (sqDist X 1 2) := by unfold loss; linarith
  have ex (σ : Perm) := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_disjoint (X ∘ σ) (fun _ _ ne => h.1 _ _ (σ.injective.ne ne))
    ((invariant X σ ljPair (by norm_num [ljPair])).trans_le (lj5_minimum_upper X h))
  have l (i j : Fin 5) := Five.sym X i j
  have a' := (l 0 3).symm ▸ a
  have b' := (l 1 2).symm ▸ b
  have u' := (l 0 3).symm ▸ u
  have v' := (l 1 2).symm ▸ v
  have p := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_strong r
  have q := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_strong s
  have m := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_strong t
  have z := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_strong w
  let τ := @Equiv.swap (Fin 5) _
  rcases le_total (sqDist X 0 1) (sqDist X 0 2) with A|A <;>
    rcases le_total (sqDist X 1 3) (sqDist X 2 3) with B|B
  · rcases le_total (sqDist X 2 3) (sqDist X 0 2) with C|C
    · exact ex (τ 1 2) a b' u v' q A C (B.trans C)
    · exact ex ((τ 0 3).trans (τ 1 2)) a' b' u' v'
        ((l 2 3).trans_le z) ((l 1 3).trans_le (B.trans (l 2 3).ge))
        ((l 0 2).trans_le (C.trans (l 2 3).ge)) ((l 0 1).trans_le ((A.trans C).trans (l 2 3).ge))
  · rcases le_total (sqDist X 1 3) (sqDist X 0 2) with C|C
    · exact ex (τ 1 2) a b' u v' q A (B.trans C) C
    · exact ex (τ 0 3) a' b u' v
        ((l 1 3).trans_le m) ((l 2 3).trans_le (B.trans (l 1 3).ge))
        ((l 0 1).trans_le ((A.trans C).trans (l 1 3).ge)) ((l 0 2).trans_le (C.trans (l 1 3).ge))
  · rcases le_total (sqDist X 2 3) (sqDist X 0 1) with C|C
    · exact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_disjoint X h.1 (lj5_minimum_upper X h) a b u v p A (B.trans C) C
    · exact ex ((τ 0 3).trans (τ 1 2)) a' b' u' v'
        ((l 2 3).trans_le z) ((l 1 3).trans_le (B.trans (l 2 3).ge))
        ((l 0 2).trans_le ((A.trans C).trans (l 2 3).ge)) ((l 0 1).trans_le (C.trans (l 2 3).ge))
  · rcases le_total (sqDist X 1 3) (sqDist X 0 1) with C|C
    · exact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Disjoint_disjoint X h.1 (lj5_minimum_upper X h) a b u v p A C (B.trans C)
    · exact ex (τ 0 3) a' b u' v
        ((l 1 3).trans_le m) ((l 2 3).trans_le (B.trans (l 1 3).ge))
        ((l 0 1).trans_le (C.trans (l 1 3).ge)) ((l 0 2).trans_le ((A.trans C).trans (l 1 3).ge))

end
end MorseAnd2DLJ
