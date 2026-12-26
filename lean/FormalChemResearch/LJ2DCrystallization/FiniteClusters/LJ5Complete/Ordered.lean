module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Graph0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Graph1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Graph3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Check

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000


theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small {q : ℝ} (l : (2237/2500:ℝ)^2 ≤ q) (h : ljPair q < -1/10) :
    Range 80066 269101 q := by
  have u : q ≤ 269101/100000 := by
    by_contra! t
    have v := ljPair_strictMonoOn (show (1:ℝ) ≤ 269101/100000 by norm_num)
      (show 1 ≤ q by linarith) t
    linarith [show (-1:ℝ)/10 ≤ ljPair (269101/100000) by norm_num [ljPair]]
  unfold Range
  push_cast
  constructor <;> linarith

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_big {q : ℝ} (l : (2237/2500:ℝ)^2 ≤ q ∧ q ≤ (589/256:ℝ)^2)
    (h : -1/10 ≤ ljPair q) : Range 269100 529400 q := by
  have u := Five.longEdge l.1 (by linarith only [h])
  have v : 2691/1000 ≤ q := by
    by_contra! t
    have w := ljPair_strictMonoOn (show 1 ≤ q by linarith)
      (show (1:ℝ) ≤ 2691/1000 by norm_num) t
    linarith [show ljPair (2691/1000) < (-1:ℝ)/10 by norm_num [ljPair]]
  unfold Range
  push_cast
  constructor <;> linarith [l.2]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip (X : Config 2 5) (i j : Fin 5) : edge X j i = edge X i j := by
  unfold edge
  rw [Five.sym X i j]

-- Maximize the first three distances successively within the prescribed mask.
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_choose (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (m : Nat) (hm : mask X = m) :
    ∃ Y : Config 2 5, GlobalMinimizer (ljEnergy 2 5) Y ∧ mask Y = m ∧
    (∀ π : Five.Perm, mask (Y ∘ π) = m → sqDist Y (π 0) (π 1) ≤ sqDist Y 0 1) ∧
    (∀ π : Five.Perm, mask (Y ∘ π) = m → sqDist Y (π 0) (π 1) = sqDist Y 0 1 →
      sqDist Y (π 0) (π 2) ≤ sqDist Y 0 2) ∧
    (∀ π : Five.Perm, mask (Y ∘ π) = m → sqDist Y (π 0) (π 1) = sqDist Y 0 1 →
      sqDist Y (π 0) (π 2) = sqDist Y 0 2 → sqDist Y (π 0) (π 3) ≤ sqDist Y 0 3) := by
  classical
  let s := Finset.univ.filter fun σ : Five.Perm => mask (X ∘ σ) = m
  let a (σ : Five.Perm) := sqDist (X ∘ σ) 0 1
  let b (σ : Five.Perm) := sqDist (X ∘ σ) 0 2
  let c (σ : Five.Perm) := sqDist (X ∘ σ) 0 3
  obtain ⟨ρ,hr,ma⟩ := Finset.exists_max_image s a
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  let t := s.filter fun σ => a σ = a ρ
  obtain ⟨τ,ht,mb⟩ := Finset.exists_max_image t b ⟨ρ,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨σ,hs,mc⟩ := Finset.exists_max_image (t.filter fun σ => b σ = b τ) c
    ⟨τ,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨hσ,hb⟩ := Finset.mem_filter.mp hs
  obtain ⟨hσ',ha⟩ := Finset.mem_filter.mp hσ
  have hy : GlobalMinimizer (ljEnergy 2 5) (X ∘ σ) :=
    ⟨fun _ _ hab => h.1 _ _ (σ.injective.ne hab), fun Z hz =>
      (Five.invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  refine ⟨X ∘ σ,hy,(Finset.mem_filter.mp hσ').2,?_,?_,?_⟩
  · intro π p
    exact (ma (π.trans σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)).trans_eq ha.symm
  · intro π p e
    exact (mb (π.trans σ) (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,e.trans ha⟩)).trans_eq hb.symm
  · intro π p e f
    exact mc (π.trans σ) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,e.trans ha⟩,f.trans hb⟩)

set_option synthInstance.maxSize 4096 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_read0 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = 0 → a0 = false ∧ a1 = false ∧ a2 = false ∧ a3 = false ∧ a4 = false ∧ a5 = false ∧ a6 = false ∧ a7 = false ∧ a8 = false ∧ a9 = false := by
  decide +kernel

theorem exclude0 (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 0) : False := by
  obtain ⟨Y,hy,p,first,second,third⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_choose X h 0 hm
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_read0 _ _ _ _ _ _ _ _ _ _ p
  let sw := @Equiv.swap (Fin 5) _
  have o01 : (sqDist Y 0 2) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 2)) ?_
    change code (edge Y 0 2) (edge Y 0 1) (edge Y 0 3) (edge Y 0 4) (edge Y 2 1) (edge Y 2 3) (edge Y 2 4) (edge Y 1 3) (edge Y 1 4) (edge Y 3 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o02 : (sqDist Y 0 3) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 3)) ?_
    change code (edge Y 0 3) (edge Y 0 2) (edge Y 0 1) (edge Y 0 4) (edge Y 3 2) (edge Y 3 1) (edge Y 3 4) (edge Y 2 1) (edge Y 2 4) (edge Y 1 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o03 : (sqDist Y 0 4) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 4)) ?_
    change code (edge Y 0 4) (edge Y 0 2) (edge Y 0 3) (edge Y 0 1) (edge Y 4 2) (edge Y 4 3) (edge Y 4 1) (edge Y 2 3) (edge Y 2 1) (edge Y 3 1) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o04 : (sqDist Y 1 2) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 2).trans (sw 0 1)) ?_
    change code (edge Y 1 2) (edge Y 1 0) (edge Y 1 3) (edge Y 1 4) (edge Y 2 0) (edge Y 2 3) (edge Y 2 4) (edge Y 0 3) (edge Y 0 4) (edge Y 3 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 2, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o05 : (sqDist Y 1 3) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 3).trans (sw 0 1)) ?_
    change code (edge Y 1 3) (edge Y 1 2) (edge Y 1 0) (edge Y 1 4) (edge Y 3 2) (edge Y 3 0) (edge Y 3 4) (edge Y 2 0) (edge Y 2 4) (edge Y 0 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 2, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o06 : (sqDist Y 1 4) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 4).trans (sw 0 1)) ?_
    change code (edge Y 1 4) (edge Y 1 2) (edge Y 1 3) (edge Y 1 0) (edge Y 4 2) (edge Y 4 3) (edge Y 4 0) (edge Y 2 3) (edge Y 2 0) (edge Y 3 0) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o07 : (sqDist Y 2 3) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 3).trans (sw 0 2)) ?_
    change code (edge Y 2 3) (edge Y 2 0) (edge Y 2 1) (edge Y 2 4) (edge Y 3 0) (edge Y 3 1) (edge Y 3 4) (edge Y 0 1) (edge Y 0 4) (edge Y 1 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o08 : (sqDist Y 2 4) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 4).trans (sw 0 2)) ?_
    change code (edge Y 2 4) (edge Y 2 0) (edge Y 2 3) (edge Y 2 1) (edge Y 4 0) (edge Y 4 3) (edge Y 4 1) (edge Y 0 3) (edge Y 0 1) (edge Y 3 1) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o09 : (sqDist Y 3 4) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 4).trans (sw 0 3)) ?_
    change code (edge Y 3 4) (edge Y 3 2) (edge Y 3 0) (edge Y 3 1) (edge Y 4 2) (edge Y 4 0) (edge Y 4 1) (edge Y 2 0) (edge Y 2 1) (edge Y 0 1) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o12 : (sqDist Y 0 3) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 3)) ?_ rfl
    change code (edge Y 0 1) (edge Y 0 3) (edge Y 0 2) (edge Y 0 4) (edge Y 1 3) (edge Y 1 2) (edge Y 1 4) (edge Y 3 2) (edge Y 3 4) (edge Y 2 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o13 : (sqDist Y 0 4) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 4)) ?_ rfl
    change code (edge Y 0 1) (edge Y 0 4) (edge Y 0 3) (edge Y 0 2) (edge Y 1 4) (edge Y 1 3) (edge Y 1 2) (edge Y 4 3) (edge Y 4 2) (edge Y 3 2) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o14 : (sqDist Y 1 2) ≤ (sqDist Y 0 2) := by
    refine second ((sw 0 1)) ?_ (Five.sym Y 0 1)
    change code (edge Y 1 0) (edge Y 1 2) (edge Y 1 3) (edge Y 1 4) (edge Y 0 2) (edge Y 0 3) (edge Y 0 4) (edge Y 2 3) (edge Y 2 4) (edge Y 3 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o15 : (sqDist Y 1 3) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 3).trans (sw 0 1)) ?_ (Five.sym Y 0 1)
    change code (edge Y 1 0) (edge Y 1 3) (edge Y 1 2) (edge Y 1 4) (edge Y 0 3) (edge Y 0 2) (edge Y 0 4) (edge Y 3 2) (edge Y 3 4) (edge Y 2 4) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o16 : (sqDist Y 1 4) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 4).trans (sw 0 1)) ?_ (Five.sym Y 0 1)
    change code (edge Y 1 0) (edge Y 1 4) (edge Y 1 3) (edge Y 1 2) (edge Y 0 4) (edge Y 0 3) (edge Y 0 2) (edge Y 4 3) (edge Y 4 2) (edge Y 3 2) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o23 : (sqDist Y 0 4) ≤ (sqDist Y 0 3) := by
    refine third ((sw 3 4)) ?_ rfl rfl
    change code (edge Y 0 1) (edge Y 0 2) (edge Y 0 4) (edge Y 0 3) (edge Y 1 2) (edge Y 1 4) (edge Y 1 3) (edge Y 2 4) (edge Y 2 3) (edge Y 4 3) = 0
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  simp only [edge,decide_eq_false_iff_not,not_le] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 1 (by decide)).1 a0
  have b1 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 2 (by decide)).1 a1
  have b2 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 3 (by decide)).1 a2
  have b3 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 4 (by decide)).1 a3
  have b4 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 2 (by decide)).1 a4
  have b5 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 3 (by decide)).1 a5
  have b6 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 4 (by decide)).1 a6
  have b7 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 2 3 (by decide)).1 a7
  have b8 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 2 4 (by decide)).1 a8
  have b9 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 3 4 (by decide)).1 a9
  exact graph0 (context Y hy) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o02 o03 o04 o05 o06 o07 o08 o09 o12 o13 o14 o15 o16 o23

set_option synthInstance.maxSize 4096 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_read1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = 1 → a0 = true ∧ a1 = false ∧ a2 = false ∧ a3 = false ∧ a4 = false ∧ a5 = false ∧ a6 = false ∧ a7 = false ∧ a8 = false ∧ a9 = false := by
  decide +kernel

theorem exclude1 (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 1) : False := by
  obtain ⟨Y,hy,p,first,second,third⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_choose X h 1 hm
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_read1 _ _ _ _ _ _ _ _ _ _ p
  let sw := @Equiv.swap (Fin 5) _
  have o12 : (sqDist Y 0 3) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 3)) ?_ rfl
    change code (edge Y 0 1) (edge Y 0 3) (edge Y 0 2) (edge Y 0 4) (edge Y 1 3) (edge Y 1 2) (edge Y 1 4) (edge Y 3 2) (edge Y 3 4) (edge Y 2 4) = 1
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o13 : (sqDist Y 0 4) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 4)) ?_ rfl
    change code (edge Y 0 1) (edge Y 0 4) (edge Y 0 3) (edge Y 0 2) (edge Y 1 4) (edge Y 1 3) (edge Y 1 2) (edge Y 4 3) (edge Y 4 2) (edge Y 3 2) = 1
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o14 : (sqDist Y 1 2) ≤ (sqDist Y 0 2) := by
    refine second ((sw 0 1)) ?_ (Five.sym Y 0 1)
    change code (edge Y 1 0) (edge Y 1 2) (edge Y 1 3) (edge Y 1 4) (edge Y 0 2) (edge Y 0 3) (edge Y 0 4) (edge Y 2 3) (edge Y 2 4) (edge Y 3 4) = 1
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o15 : (sqDist Y 1 3) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 3).trans (sw 0 1)) ?_ (Five.sym Y 0 1)
    change code (edge Y 1 0) (edge Y 1 3) (edge Y 1 2) (edge Y 1 4) (edge Y 0 3) (edge Y 0 2) (edge Y 0 4) (edge Y 3 2) (edge Y 3 4) (edge Y 2 4) = 1
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o16 : (sqDist Y 1 4) ≤ (sqDist Y 0 2) := by
    refine second ((sw 2 4).trans (sw 0 1)) ?_ (Five.sym Y 0 1)
    change code (edge Y 1 0) (edge Y 1 4) (edge Y 1 3) (edge Y 1 2) (edge Y 0 4) (edge Y 0 3) (edge Y 0 2) (edge Y 4 3) (edge Y 4 2) (edge Y 3 2) = 1
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 2 3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o23 : (sqDist Y 0 4) ≤ (sqDist Y 0 3) := by
    refine third ((sw 3 4)) ?_ rfl rfl
    change code (edge Y 0 1) (edge Y 0 2) (edge Y 0 4) (edge Y 0 3) (edge Y 1 2) (edge Y 1 4) (edge Y 1 3) (edge Y 2 4) (edge Y 2 3) (edge Y 4 3) = 1
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  simp only [edge,decide_eq_true_eq,decide_eq_false_iff_not,not_le] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_big (lj5_global_minimizer_bounds Y hy 0 1 (by decide)) a0
  have b1 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 2 (by decide)).1 a1
  have b2 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 3 (by decide)).1 a2
  have b3 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 4 (by decide)).1 a3
  have b4 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 2 (by decide)).1 a4
  have b5 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 3 (by decide)).1 a5
  have b6 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 4 (by decide)).1 a6
  have b7 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 2 3 (by decide)).1 a7
  have b8 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 2 4 (by decide)).1 a8
  have b9 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 3 4 (by decide)).1 a9
  exact graph1 (context Y hy) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o13 o14 o15 o16 o23

set_option synthInstance.maxSize 4096 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_read3 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = 3 → a0 = true ∧ a1 = true ∧ a2 = false ∧ a3 = false ∧ a4 = false ∧ a5 = false ∧ a6 = false ∧ a7 = false ∧ a8 = false ∧ a9 = false := by
  decide +kernel

theorem exclude3 (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 3) : False := by
  obtain ⟨Y,hy,p,first,second,third⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_choose X h 3 hm
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_read3 _ _ _ _ _ _ _ _ _ _ p
  let sw := @Equiv.swap (Fin 5) _
  have o01 : (sqDist Y 0 2) ≤ (sqDist Y 0 1) := by
    refine first ((sw 1 2)) ?_
    change code (edge Y 0 2) (edge Y 0 1) (edge Y 0 3) (edge Y 0 4) (edge Y 2 1) (edge Y 2 3) (edge Y 2 4) (edge Y 1 3) (edge Y 1 4) (edge Y 3 4) = 3
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 1 2, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  have o23 : (sqDist Y 0 4) ≤ (sqDist Y 0 3) := by
    refine third ((sw 3 4)) ?_ rfl rfl
    change code (edge Y 0 1) (edge Y 0 2) (edge Y 0 4) (edge Y 0 3) (edge Y 1 2) (edge Y 1 4) (edge Y 1 3) (edge Y 2 4) (edge Y 2 3) (edge Y 4 3) = 3
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_flip Y 3 4, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    decide
  simp only [edge,decide_eq_true_eq,decide_eq_false_iff_not,not_le] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_big (lj5_global_minimizer_bounds Y hy 0 1 (by decide)) a0
  have b1 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_big (lj5_global_minimizer_bounds Y hy 0 2 (by decide)) a1
  have b2 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 3 (by decide)).1 a2
  have b3 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 0 4 (by decide)).1 a3
  have b4 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 2 (by decide)).1 a4
  have b5 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 3 (by decide)).1 a5
  have b6 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 1 4 (by decide)).1 a6
  have b7 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 2 3 (by decide)).1 a7
  have b8 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 2 4 (by decide)).1 a8
  have b9 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Ordered_small (lj5_global_minimizer_bounds Y hy 3 4 (by decide)).1 a9
  exact graph3 (context Y hy) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23


end
end MorseAnd2DLJ.Five.Replay
