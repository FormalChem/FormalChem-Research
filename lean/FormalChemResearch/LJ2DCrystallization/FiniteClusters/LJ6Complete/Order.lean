module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Ranges

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768


def gramRow (a b c d e : ℤ) : Row :=
  let f := -(a+b+c+d+e);
  [0,-a*b,-a*c,-a*d,-a*e,-a*f,-b*c,-b*d,-b*e,-b*f,-c*d,-c*e,-c*f,-d*e,-d*f,-e*f]

theorem gram_ok (X : Config 2 6) (a b c d e : ℤ) : Valid (point X) (gramRow a b c d e) := by
  unfold Valid
  simp only [dot,point,gramRow,sqDist,Fin.sum_univ_two]
  push_cast
  linarith only [sq_nonneg ((a:ℝ)*(X 0 0-X 5 0)+(b:ℝ)*(X 1 0-X 5 0)+(c:ℝ)*(X 2 0-X 5 0)+(d:ℝ)*(X 3 0-X 5 0)+(e:ℝ)*(X 4 0-X 5 0)),sq_nonneg ((a:ℝ)*(X 0 1-X 5 1)+(b:ℝ)*(X 1 1-X 5 1)+(c:ℝ)*(X 2 1-X 5 1)+(d:ℝ)*(X 3 1-X 5 1)+(e:ℝ)*(X 4 1-X 5 1))]

theorem flip (X : Config 2 6) (i j : Fin 6) : edge X j i = edge X i j := by
  unfold edge
  rw [Six.sym X i j]

-- Select successively longest edges inside a fixed labeled mask.
theorem choose (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (m : Nat) (hm : mask X = m) (a b c d e f g i : Fin 6) :
    ∃ Y : Config 2 6, GlobalMinimizer (ljEnergy 2 6) Y ∧ mask Y = m ∧
    (∀ π : Six.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a) (π b) ≤ sqDist Y a b) ∧
    (∀ π : Six.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a) (π b) = sqDist Y a b → sqDist Y (π c) (π d) ≤ sqDist Y c d) ∧
    (∀ π : Six.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a) (π b) = sqDist Y a b → sqDist Y (π c) (π d) = sqDist Y c d → sqDist Y (π e) (π f) ≤ sqDist Y e f) ∧
    (∀ π : Six.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a) (π b) = sqDist Y a b → sqDist Y (π c) (π d) = sqDist Y c d → sqDist Y (π e) (π f) = sqDist Y e f → sqDist Y (π g) (π i) ≤ sqDist Y g i) := by
  classical
  let s0 := Finset.univ.filter fun σ : Six.Perm => mask (X ∘ σ) = m
  let f0 (σ : Six.Perm) := sqDist (X ∘ σ) a b
  obtain ⟨ρ0,h0,m0⟩ := Finset.exists_max_image s0 f0
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  let f1 (σ : Six.Perm) := sqDist (X ∘ σ) c d
  let s1 := s0.filter fun σ => f0 σ = f0 ρ0
  obtain ⟨ρ1,h1,m1⟩ := Finset.exists_max_image s1 f1
    ⟨ρ0,Finset.mem_filter.mpr ⟨h0,rfl⟩⟩
  let f2 (σ : Six.Perm) := sqDist (X ∘ σ) e f
  let s2 := s1.filter fun σ => f1 σ = f1 ρ1
  obtain ⟨ρ2,h2,m2⟩ := Finset.exists_max_image s2 f2
    ⟨ρ1,Finset.mem_filter.mpr ⟨h1,rfl⟩⟩
  let f3 (σ : Six.Perm) := sqDist (X ∘ σ) g i
  let s3 := s2.filter fun σ => f2 σ = f2 ρ2
  obtain ⟨ρ3,h3,m3⟩ := Finset.exists_max_image s3 f3
    ⟨ρ2,Finset.mem_filter.mpr ⟨h2,rfl⟩⟩
  obtain ⟨u2,e2⟩ := Finset.mem_filter.mp h3
  obtain ⟨u1,e1⟩ := Finset.mem_filter.mp u2
  obtain ⟨u0,e0⟩ := Finset.mem_filter.mp u1
  have hy : GlobalMinimizer (ljEnergy 2 6) (X ∘ ρ3) :=
    ⟨fun _ _ hab => h.1 _ _ (ρ3.injective.ne hab), fun Z hz =>
      (Six.invariant X ρ3 ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  refine ⟨X ∘ ρ3,hy,(Finset.mem_filter.mp u0).2,?_,?_,?_,?_⟩
  · intro π p
    exact (m0 (π.trans ρ3) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)).trans_eq e0.symm
  · intro π p l0
    exact (m1 (π.trans ρ3) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩)).trans_eq e1.symm
  · intro π p l0 l1
    exact (m2 (π.trans ρ3) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩,l1.trans e1⟩)).trans_eq e2.symm
  · intro π p l0 l1 l2
    exact (m3 (π.trans ρ3) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩,l1.trans e1⟩,l2.trans e2⟩))

end
end MorseAnd2DLJ.Six.Replay
