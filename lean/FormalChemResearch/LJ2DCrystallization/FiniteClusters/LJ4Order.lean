module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Cones

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Perm := Equiv.Perm (Fin 4)
def Ordered (X : Config 2 4) : Prop :=
  sqDist X 0 2 ≤ sqDist X 0 1 ∧ sqDist X 0 3 ≤ sqDist X 0 1 ∧
  sqDist X 1 2 ≤ sqDist X 0 1 ∧ sqDist X 1 3 ≤ sqDist X 0 1 ∧
  sqDist X 2 3 ≤ sqDist X 0 1 ∧ sqDist X 0 3 ≤ sqDist X 0 2 ∧
  sqDist X 1 2 ≤ sqDist X 0 2 ∧ sqDist X 1 3 ≤ sqDist X 0 2

theorem sym (X : Config 2 4) (i j : Fin 4) : sqDist X j i = sqDist X i j := by
  simp only [sqDist,Fin.sum_univ_two]; ring

theorem relabel (X : Config 2 4) : ∃ σ : Perm, Ordered (X ∘ σ) := by
  classical
  let a (σ : Perm) := sqDist (X ∘ σ) 0 1
  let b (σ : Perm) := sqDist (X ∘ σ) 0 2
  obtain ⟨ρ,_,hm⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  let s := Finset.univ.filter (fun σ => a σ = a ρ)
  obtain ⟨σ,hσ,hn⟩ := Finset.exists_max_image s b
    (show s.Nonempty from ⟨ρ,by simp [s]⟩)
  have ha := (Finset.mem_filter.mp hσ).2
  let Y := X ∘ σ
  have first (π : Perm) : sqDist Y (π 0) (π 1) ≤ sqDist Y 0 1 := by
    change a (π.trans σ) ≤ a σ
    rw [ha]; exact hm _ (Finset.mem_univ _)
  have second (π : Perm) (hp : sqDist Y (π 0) (π 1) = sqDist Y 0 1) :
      sqDist Y (π 0) (π 2) ≤ sqDist Y 0 2 := by
    exact hn (π.trans σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp.trans ha⟩)
  let sw := @Equiv.swap (Fin 4) _
  refine ⟨σ, first (sw 1 2), first (sw 1 3), ?_, ?_,
    first ((sw 0 2).trans (sw 1 3)), second (sw 2 3) rfl,
    second (sw 0 1) (sym Y 0 1),
    second ((sw 0 1).trans (sw 2 3)) (sym Y 0 1)⟩
  · exact first ((sw 1 2).trans (sw 0 1))
  · exact first ((sw 1 3).trans (sw 0 1))

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Order_doubleSum (X : Config 2 4) (f : ℝ → ℝ) (hf : f 0 = 0) :
    2 * (∑ p ∈ unorderedPairs 4, f (sqDist X p.1 p.2)) =
    ∑ i, ∑ j, f (sqDist X i j) := by
  have hd (i : Fin 4) : sqDist X i i = 0 := by simp [sqDist]
  norm_num [pairs4,Fin.sum_univ_succ,hd,hf]
  simp only [sym X 0 1,sym X 0 2,sym X 0 3,sym X 1 2,sym X 1 3,sym X 2 3]
  ring

theorem invariant (X : Config 2 4) (σ : Perm) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ p ∈ unorderedPairs 4, f (sqDist (X ∘ σ) p.1 p.2)) =
      ∑ p ∈ unorderedPairs 4, f (sqDist X p.1 p.2) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ4Order_doubleSum _ _ hf, _ljp_Conjectures_MorseAnd2DLJ_LJ4Order_doubleSum _ _ hf]
  change (∑ i, ∑ j, f (sqDist X (σ i) (σ j))) = _
  trans ∑ i, ∑ j, f (sqDist X (σ i) j)
  · exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => f (sqDist X (σ i) j))
  exact Equiv.sum_comp σ (fun i => ∑ j, f (sqDist X i j))

end
end MorseAnd2DLJ.Pilot
