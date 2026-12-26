module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Separation

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
namespace Seven
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 1)+ljPair (sqDist X 0 2)+ljPair (sqDist X 0 3)+ljPair (sqDist X 0 4)+ljPair (sqDist X 0 5)+ljPair (sqDist X 0 6) ≤ U7 + 187165487/20000000 := by
  have t := lj6_subcluster_lower (fun i => X i.succ)
    (fun _ _ e => h.1 _ _ ((Fin.succ_injective _).ne e))
  have b := lj7_minimum_upper _ h
  norm_num [ljEnergy,pairs7,Six.pairs6] at t b
  change -(187165487/20000000) ≤ ljPair (sqDist X 1 2) + (ljPair (sqDist X 1 3) + (ljPair (sqDist X 1 4) + (ljPair (sqDist X 1 5) + (ljPair (sqDist X 1 6) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 2 6) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 3 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6))))))))))))))) at t
  unfold U7
  linarith only [t,b]

theorem permute (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) (σ : Perm) :
    GlobalMinimizer (ljEnergy 2 7) (X ∘ σ) :=
  ⟨fun _ _ e => h.1 _ _ (σ.injective.ne e),fun Y hy =>
    (invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Y hy)⟩

theorem star0 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 1)+ljPair (sqDist X 0 2)+ljPair (sqDist X 0 3)+ljPair (sqDist X 0 4)+ljPair (sqDist X 0 5)+ljPair (sqDist X 0 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h (Equiv.refl (Fin 7)))
  change ljPair (sqDist X 0 1)+ljPair (sqDist X 0 2)+ljPair (sqDist X 0 3)+ljPair (sqDist X 0 4)+ljPair (sqDist X 0 5)+ljPair (sqDist X 0 6) ≤ U7 + 187165487/20000000 at t
  unfold U7 at t
  linarith only [t]

theorem star1 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 1)+ljPair (sqDist X 1 2)+ljPair (sqDist X 1 3)+ljPair (sqDist X 1 4)+ljPair (sqDist X 1 5)+ljPair (sqDist X 1 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))
  change ljPair (sqDist X 1 0)+ljPair (sqDist X 1 2)+ljPair (sqDist X 1 3)+ljPair (sqDist X 1 4)+ljPair (sqDist X 1 5)+ljPair (sqDist X 1 6) ≤ U7 + 187165487/20000000 at t
  rw [sym X 0 1] at t
  unfold U7 at t
  linarith only [t]

theorem star2 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 2)+ljPair (sqDist X 1 2)+ljPair (sqDist X 2 3)+ljPair (sqDist X 2 4)+ljPair (sqDist X 2 5)+ljPair (sqDist X 2 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))
  change ljPair (sqDist X 2 1)+ljPair (sqDist X 2 0)+ljPair (sqDist X 2 3)+ljPair (sqDist X 2 4)+ljPair (sqDist X 2 5)+ljPair (sqDist X 2 6) ≤ U7 + 187165487/20000000 at t
  rw [sym X 0 2,sym X 1 2] at t
  unfold U7 at t
  linarith only [t]

theorem star3 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 3)+ljPair (sqDist X 1 3)+ljPair (sqDist X 2 3)+ljPair (sqDist X 3 4)+ljPair (sqDist X 3 5)+ljPair (sqDist X 3 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7))))
  change ljPair (sqDist X 3 1)+ljPair (sqDist X 3 2)+ljPair (sqDist X 3 0)+ljPair (sqDist X 3 4)+ljPair (sqDist X 3 5)+ljPair (sqDist X 3 6) ≤ U7 + 187165487/20000000 at t
  rw [sym X 0 3,sym X 1 3,sym X 2 3] at t
  unfold U7 at t
  linarith only [t]

theorem star4 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 4)+ljPair (sqDist X 1 4)+ljPair (sqDist X 2 4)+ljPair (sqDist X 3 4)+ljPair (sqDist X 4 5)+ljPair (sqDist X 4 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h ((Equiv.swap 0 4).trans (Equiv.refl (Fin 7))))
  change ljPair (sqDist X 4 1)+ljPair (sqDist X 4 2)+ljPair (sqDist X 4 3)+ljPair (sqDist X 4 0)+ljPair (sqDist X 4 5)+ljPair (sqDist X 4 6) ≤ U7 + 187165487/20000000 at t
  rw [sym X 0 4,sym X 1 4,sym X 2 4,sym X 3 4] at t
  unfold U7 at t
  linarith only [t]

theorem star5 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 5)+ljPair (sqDist X 1 5)+ljPair (sqDist X 2 5)+ljPair (sqDist X 3 5)+ljPair (sqDist X 4 5)+ljPair (sqDist X 5 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h ((Equiv.swap 0 5).trans (Equiv.refl (Fin 7))))
  change ljPair (sqDist X 5 1)+ljPair (sqDist X 5 2)+ljPair (sqDist X 5 3)+ljPair (sqDist X 5 4)+ljPair (sqDist X 5 0)+ljPair (sqDist X 5 6) ≤ U7 + 187165487/20000000 at t
  rw [sym X 0 5,sym X 1 5,sym X 2 5,sym X 3 5,sym X 4 5] at t
  unfold U7 at t
  linarith only [t]

theorem star6 (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ljPair (sqDist X 0 6)+ljPair (sqDist X 1 6)+ljPair (sqDist X 2 6)+ljPair (sqDist X 3 6)+ljPair (sqDist X 4 6)+ljPair (sqDist X 5 6) ≤ -31765/10000 := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_star _ (permute X h ((Equiv.swap 0 6).trans (Equiv.refl (Fin 7))))
  change ljPair (sqDist X 6 1)+ljPair (sqDist X 6 2)+ljPair (sqDist X 6 3)+ljPair (sqDist X 6 4)+ljPair (sqDist X 6 5)+ljPair (sqDist X 6 0) ≤ U7 + 187165487/20000000 at t
  rw [sym X 0 6,sym X 1 6,sym X 2 6,sym X 3 6,sym X 4 6,sym X 5 6] at t
  unfold U7 at t
  linarith only [t]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_profile (x y : ℝ) (hxy : x ≤ y)
    (gap : ∀ a b : ℝ, 0 < a → 0 < b → a+b = 12/5 → x ≤ a^2 → b^2 ≤ y) :
    -1266/1000 ≤ ljPair x + ljPair y := by
  have bound (a b : ℝ) (l : 1 ≤ a) (r : 1 ≤ b)
      (hx : a^2 ≤ x) (hy : b^2 ≤ y)
      (cost : -1266/1000 ≤ ljPair (a^2) + ljPair (b^2)) :
      -1266/1000 ≤ ljPair x + ljPair y :=
    cost.trans (add_le_add
      (ljPair_strictMonoOn.monotoneOn (by nlinarith : 1 ≤ a^2) (show 1 ≤ x by nlinarith) hx)
      (ljPair_strictMonoOn.monotoneOn (by nlinarith : 1 ≤ b^2) (show 1 ≤ y by nlinarith) hy))
  rcases le_total x ((1017/1000)^2) with t|l1017
  · have yb := gap (1017/1000) (1383/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact le_trans (by norm_num [ljPair] : -(1266:ℝ)/1000 ≤ -1 + ljPair ((1383/1000)^2))
      (add_le_add (ljPair_ge_neg_one _) (ljPair_strictMonoOn.monotoneOn
        (by norm_num : (1:ℝ) ≤ (1383/1000)^2) (show 1 ≤ y by linarith) yb))
  rcases le_total x ((1026/1000)^2) with t|l1026
  · have yb := gap (1026/1000) (1374/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1017/1000) (1374/1000) (by norm_num) (by norm_num) l1017 yb (by norm_num [ljPair])
  rcases le_total x ((1035/1000)^2) with t|l1035
  · have yb := gap (1035/1000) (1365/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1026/1000) (1365/1000) (by norm_num) (by norm_num) l1026 yb (by norm_num [ljPair])
  rcases le_total x ((1048/1000)^2) with t|l1048
  · have yb := gap (1048/1000) (1352/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1035/1000) (1352/1000) (by norm_num) (by norm_num) l1035 yb (by norm_num [ljPair])
  rcases le_total x ((1068/1000)^2) with t|l1068
  · have yb := gap (1068/1000) (1332/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1048/1000) (1332/1000) (by norm_num) (by norm_num) l1048 yb (by norm_num [ljPair])
  rcases le_total x ((1100/1000)^2) with t|l1100
  · have yb := gap (1100/1000) (1300/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1068/1000) (1300/1000) (by norm_num) (by norm_num) l1068 yb (by norm_num [ljPair])
  rcases le_total x ((1150/1000)^2) with t|l1150
  · have yb := gap (1150/1000) (1250/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1100/1000) (1250/1000) (by norm_num) (by norm_num) l1100 yb (by norm_num [ljPair])
  rcases le_total x ((1200/1000)^2) with t|l1200
  · have yb := gap (1200/1000) (1200/1000) (by norm_num) (by norm_num) (by norm_num) t
    exact bound (1150/1000) (1200/1000) (by norm_num) (by norm_num) l1150 yb (by norm_num [ljPair])
  exact bound (1200/1000) (1200/1000) (by norm_num) (by norm_num) l1200
    (l1200.trans hxy) (by norm_num [ljPair])

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_separated (X : Config 2 7) (i j k : Fin 7)
    (h : (12/5:ℝ)^2 ≤ sqDist X i j) (hxy : sqDist X i k ≤ sqDist X j k) :
    -1266/1000 ≤ ljPair (sqDist X i k) + ljPair (sqDist X j k) := by
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_profile _ _ hxy
  intro a b ha hb he hx
  rw [← he] at h
  apply le_of_mul_le_mul_left _ (show 0 < a*(a+b) by positivity)
  simp only [sqDist,Fin.sum_univ_two] at h hx ⊢
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha.le hb.le),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ b*(a+b) by positivity),
    sq_nonneg (b*(X i 0-X k 0)+a*(X j 0-X k 0)),
    sq_nonneg (b*(X i 1-X k 1)+a*(X j 1-X k 1))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_diameter (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    sqDist X 0 1 ≤ (12/5:ℝ)^2 := by
  by_contra! t
  have p (k : Fin 7) : -1266/1000 ≤ ljPair (sqDist X 0 k) + ljPair (sqDist X 1 k) := by
    rcases le_total (sqDist X 0 k) (sqDist X 1 k) with a|a
    · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_separated _ _ _ _ t.le a
    rw [add_comm]
    exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_separated X 1 0 k (by rw [sym X 0 1]; exact t.le) a
  have w := ljPair_strictMonoOn (show (1:ℝ) ≤ (12/5)^2 by norm_num)
    (show (1:ℝ) ≤ sqDist X 0 1 by linarith) t
  linarith only [star0 X h,star1 X h,p 2,p 3,p 4,p 5,p 6,w,
    show -(107:ℝ)/10000 ≤ ljPair ((12/5)^2) by norm_num [ljPair]]

theorem diameter_bound (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X)
    (i j : Fin 7) (ne : i ≠ j) : sqDist X i j ≤ (12/5:ℝ)^2 := by
  obtain ⟨σ,a,b⟩ := relabel i j ne
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Diameter_diameter _ (permute X h σ)
  change sqDist X (σ 0) (σ 1) ≤ _ at t
  rwa [a,b] at t

end Seven
end
end MorseAnd2DLJ
