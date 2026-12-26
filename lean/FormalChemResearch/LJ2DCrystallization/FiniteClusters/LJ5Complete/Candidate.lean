module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Disjoint

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
open Five

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Candidate_decode21 : ∀ a b c d e f g h i j : Bool,
    code a b c d e f g h i j = 21 → a = true ∧ c = true ∧ e = true := by
  decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Candidate_narrow {q : ℝ} (hp : 0 < q) (h : loss q ≤ 65/1000) :
    q ∈ Set.Icc (925/1000:ℝ) (111/100) := by
  unfold loss at h
  constructor
  · by_contra! t
    have u := ljPair_strictAntiOn (show q ∈ Set.Ioc (0:ℝ) 1 from ⟨hp,by linarith⟩)
      (show (925/1000:ℝ) ∈ Set.Ioc 0 1 by norm_num) t
    linarith [show -(935:ℝ)/1000 ≤ ljPair (925/1000) by norm_num [ljPair]]
  · by_contra! t
    have u := ljPair_strictMonoOn (show (1:ℝ) ≤ 111/100 by norm_num) (show 1 ≤ q by linarith) t
    linarith [show -(935:ℝ)/1000 ≤ ljPair (111/100) by norm_num [ljPair]]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Candidate_boost {q : ℝ}
    (h : 388/100 - 316/100*(1022/1000-loss q) ≤ q) (e : 9/10 ≤ loss q) :
    367/100 ≤ q ∧ 957/1000 ≤ loss q := by
  have t (a : ℝ) (ha : 1 ≤ a) (w : a ≤ q) : ljPair a+1 ≤ loss q :=
    add_le_add_left (ljPair_strictMonoOn.monotoneOn ha (ha.trans w) w) _
  have p : 349/100 ≤ q := by linarith
  have i := t _ (show (1:ℝ) ≤ 349/100 by norm_num) p
  have j : 366/100 ≤ q := by
    linarith [show -(47:ℝ)/1000 ≤ ljPair (349/100) by norm_num [ljPair]]
  have k := t _ (show (1:ℝ) ≤ 366/100 by norm_num) j
  have r : 959/1000 ≤ loss q := by
    linarith [show -(41:ℝ)/1000 ≤ ljPair (366/100) by norm_num [ljPair]]
  constructor <;> linarith

theorem lj5_candidate_bounds (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 21) :
    367/100 ≤ sqDist X 0 1 ∧ 268/100 ≤ sqDist X 0 3 ∧ 268/100 ≤ sqDist X 1 2 ∧
    (∀ p ∈ ({(0,2),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4)} : Finset (Fin 5 × Fin 5)),
      sqDist X p.1 p.2 ∈ Set.Icc (925/1000:ℝ) (111/100)) ∧
    -7243/1000 ≤ ljEnergy 2 5 X := by
  unfold mask at hm
  obtain ⟨x,y,z⟩ := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Candidate_decode21 (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4)
    (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 2 3) (edge X 2 4) (edge X 3 4)) hm
  simp only [edge,decide_eq_true_eq] at x y z
  have r := longEdge (lj5_global_minimizer_bounds X h 0 1 (by decide)).1 (by linarith only [x])
  have a := longEdge (lj5_global_minimizer_bounds X h 0 3 (by decide)).1 (by linarith only [y])
  have b := longEdge (lj5_global_minimizer_bounds X h 1 2 (by decide)).1 (by linarith only [z])
  have e := lj5_minimum_upper X h
  have t := path_bound X h.1 e a b (by unfold loss; linarith) (by unfold loss; linarith)
    (by linarith)
  obtain ⟨d,u⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Candidate_boost t (by unfold loss; linarith)
  have p02 := ljPair_ge_neg_one (sqDist X 0 2)
  have p04 := ljPair_ge_neg_one (sqDist X 0 4)
  have p13 := ljPair_ge_neg_one (sqDist X 1 3)
  have p14 := ljPair_ge_neg_one (sqDist X 1 4)
  have p23 := ljPair_ge_neg_one (sqDist X 2 3)
  have p24 := ljPair_ge_neg_one (sqDist X 2 4)
  have p34 := ljPair_ge_neg_one (sqDist X 3 4)
  unfold loss at u
  norm_num [ljEnergy,pairs5] at e
  refine ⟨d,a,b,?_,?_⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Candidate_narrow (h.1 _ _ (by decide)) <;> unfold loss <;> dsimp only <;>
      linarith only [e,u,y,z,p02,p04,p13,p14,p23,p24,p34]
  · norm_num [ljEnergy,pairs5]
    linarith only [u,y,z,p02,p04,p13,p14,p23,p24,p34]

theorem lj5_global_minimizer_census (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X) :
    ∃ σ : Equiv.Perm (Fin 5), GlobalMinimizer (ljEnergy 2 5) (X ∘ σ) ∧
      Five.mask (X ∘ σ) ∈ ([0,1,3,21] : List Nat) := by
  obtain ⟨σ,hm⟩ := lj5_sublevel_census X h.1 (lj5_minimum_upper X h)
  have hy : GlobalMinimizer (ljEnergy 2 5) (X ∘ σ) :=
    ⟨fun _ _ ne => h.1 _ _ (σ.injective.ne ne),fun Z hz =>
      (Five.invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  refine ⟨σ,hy,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
  exact hm.imp_right fun m => m.imp_right fun n => n.imp_right fun p => by
    rcases p with r|r|r|r
    · exact (lj5_exclude_19 _ hy r).elim
    · exact (lj5_exclude_20 _ hy r).elim
    · exact r
    · exact (lj5_exclude_28 _ hy r).elim

end
end MorseAnd2DLJ
