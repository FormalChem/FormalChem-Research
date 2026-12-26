module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

def gramRow (a b c d e f : ℤ) : Row :=
  let g := -(a+b+c+d+e+f);
  [
    0, -a*b, -a*c, -a*d, -a*e,
    -a*f, -a*g, -b*c, -b*d, -b*e,
    -b*f, -b*g, -c*d, -c*e, -c*f,
    -c*g, -d*e, -d*f, -d*g, -e*f,
    -e*g, -f*g]

theorem gram_ok (X : Config 2 7) (a b c d e f : ℤ) : Valid (point X) (gramRow a b c d e f) := by
  unfold Valid
  simp only [dot,point,gramRow,sqDist,Fin.sum_univ_two]
  push_cast
  linarith only [sq_nonneg ((a:ℝ)*(X 0 0-X 6 0)+(b:ℝ)*(X 1 0-X 6 0)+(c:ℝ)*(X 2 0-X 6 0)+(d:ℝ)*(X 3 0-X 6 0)+(e:ℝ)*(X 4 0-X 6 0)+(f:ℝ)*(X 5 0-X 6 0)),sq_nonneg ((a:ℝ)*(X 0 1-X 6 1)+(b:ℝ)*(X 1 1-X 6 1)+(c:ℝ)*(X 2 1-X 6 1)+(d:ℝ)*(X 3 1-X 6 1)+(e:ℝ)*(X 4 1-X 6 1)+(f:ℝ)*(X 5 1-X 6 1))]

theorem choose (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X)
    (m : Nat) (hm : mask X = m) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Fin 7) :
    ∃ Y : Config 2 7, GlobalMinimizer (ljEnergy 2 7) Y ∧ mask Y = m ∧
    (∀ π : Seven.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a0) (π b0) ≤ sqDist Y a0 b0) ∧
    (∀ π : Seven.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a0) (π b0) = sqDist Y a0 b0 → sqDist Y (π a1) (π b1) ≤ sqDist Y a1 b1) ∧
    (∀ π : Seven.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a0) (π b0) = sqDist Y a0 b0 → sqDist Y (π a1) (π b1) = sqDist Y a1 b1 → sqDist Y (π a2) (π b2) ≤ sqDist Y a2 b2) ∧
    (∀ π : Seven.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a0) (π b0) = sqDist Y a0 b0 → sqDist Y (π a1) (π b1) = sqDist Y a1 b1 → sqDist Y (π a2) (π b2) = sqDist Y a2 b2 → sqDist Y (π a3) (π b3) ≤ sqDist Y a3 b3) ∧
    (∀ π : Seven.Perm, mask (Y ∘ π) = m →
      sqDist Y (π a0) (π b0) = sqDist Y a0 b0 → sqDist Y (π a1) (π b1) = sqDist Y a1 b1 → sqDist Y (π a2) (π b2) = sqDist Y a2 b2 → sqDist Y (π a3) (π b3) = sqDist Y a3 b3 → sqDist Y (π a4) (π b4) ≤ sqDist Y a4 b4) := by
  classical
  let s0 := Finset.univ.filter fun σ : Seven.Perm => mask (X ∘ σ) = m
  let f0 (σ : Seven.Perm) := sqDist (X ∘ σ) a0 b0
  obtain ⟨ρ0,h0,m0⟩ := Finset.exists_max_image s0 f0
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  let s1 := s0.filter fun σ => f0 σ = f0 ρ0
  let f1 (σ : Seven.Perm) := sqDist (X ∘ σ) a1 b1
  obtain ⟨ρ1,h1,m1⟩ := Finset.exists_max_image s1 f1
    ⟨ρ0,Finset.mem_filter.mpr ⟨h0,rfl⟩⟩
  let s2 := s1.filter fun σ => f1 σ = f1 ρ1
  let f2 (σ : Seven.Perm) := sqDist (X ∘ σ) a2 b2
  obtain ⟨ρ2,h2,m2⟩ := Finset.exists_max_image s2 f2
    ⟨ρ1,Finset.mem_filter.mpr ⟨h1,rfl⟩⟩
  let s3 := s2.filter fun σ => f2 σ = f2 ρ2
  let f3 (σ : Seven.Perm) := sqDist (X ∘ σ) a3 b3
  obtain ⟨ρ3,h3,m3⟩ := Finset.exists_max_image s3 f3
    ⟨ρ2,Finset.mem_filter.mpr ⟨h2,rfl⟩⟩
  let s4 := s3.filter fun σ => f3 σ = f3 ρ3
  let f4 (σ : Seven.Perm) := sqDist (X ∘ σ) a4 b4
  obtain ⟨ρ4,h4,m4⟩ := Finset.exists_max_image s4 f4
    ⟨ρ3,Finset.mem_filter.mpr ⟨h3,rfl⟩⟩
  have u4 := h4
  obtain ⟨u3,e3⟩ := Finset.mem_filter.mp u4
  obtain ⟨u2,e2⟩ := Finset.mem_filter.mp u3
  obtain ⟨u1,e1⟩ := Finset.mem_filter.mp u2
  obtain ⟨u0,e0⟩ := Finset.mem_filter.mp u1
  have hy : GlobalMinimizer (ljEnergy 2 7) (X ∘ ρ4) :=
    ⟨fun _ _ hab => h.1 _ _ (ρ4.injective.ne hab), fun Z hz =>
      (Seven.invariant X ρ4 ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  refine ⟨X ∘ ρ4,hy,(Finset.mem_filter.mp u0).2,?_,?_,?_,?_,?_⟩
  · intro π p
    exact (m0 (π.trans ρ4) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)).trans_eq e0.symm
  · intro π p l0
    exact (m1 (π.trans ρ4) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩)).trans_eq e1.symm
  · intro π p l0 l1
    exact (m2 (π.trans ρ4) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩,l1.trans e1⟩)).trans_eq e2.symm
  · intro π p l0 l1 l2
    exact (m3 (π.trans ρ4) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩,l1.trans e1⟩,l2.trans e2⟩)).trans_eq e3.symm
  · intro π p l0 l1 l2 l3
    exact (m4 (π.trans ρ4) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,l0.trans e0⟩,l1.trans e1⟩,l2.trans e2⟩,l3.trans e3⟩))

end
end MorseAnd2DLJ.Seven.Replay
