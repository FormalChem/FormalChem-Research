module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DRefl.Projection

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
set_option maxHeartbeats 3000000

-- Anchor (5,6) and the three weak pairs on vertices 2,3,4.
-- N7/exclusion/39672.planar.json.gz, one root. The sign contradiction
-- replaces the archived Farkas combination.
theorem planar39672 (X : Config 2 7)
    (energy : ljEnergy 2 7 X ≤ -1253486651767/100000000000)
    (sep : ∀ i j, i ≠ j → (2237/2500:ℝ)^2 ≤ sqDist X i j)
    (mask : weakPairs (fun r => ljPair (r^2)) X (1/10) = {(0,4),(0,5),(0,6),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4)}) : False := by
  have weak (i j : Fin 7) (h : (i,j) ∈ ({(0,4),(0,5),(0,6),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4)} : Finset (Fin 7 × Fin 7)))
      (ne : i ≠ j) : -1/10 ≤ ljPair (sqDist X i j) := by
    rw [← mask] at h
    have w := (Finset.mem_filter.mp h).2
    simp only [pairEnergy, Real.sq_sqrt (show 0 ≤ sqDist X i j by linarith [sep i j ne])] at w
    linarith
  have allPairs : unorderedPairs 7 = {(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)} := by decide +kernel
  norm_num [ljEnergy, allPairs] at energy
  have e01 := ljPair_ge_neg_one (sqDist X 0 1)
  have e02 := ljPair_ge_neg_one (sqDist X 0 2)
  have e03 := ljPair_ge_neg_one (sqDist X 0 3)
  have e04 := weak 0 4 (by decide) (by decide)
  have e05 := weak 0 5 (by decide) (by decide)
  have e06 := weak 0 6 (by decide) (by decide)
  have e12 := weak 1 2 (by decide) (by decide)
  have e13 := weak 1 3 (by decide) (by decide)
  have e14 := ljPair_ge_neg_one (sqDist X 1 4)
  have e15 := weak 1 5 (by decide) (by decide)
  have e16 := ljPair_ge_neg_one (sqDist X 1 6)
  have e23 := weak 2 3 (by decide) (by decide)
  have e24 := weak 2 4 (by decide) (by decide)
  have e25 := ljPair_ge_neg_one (sqDist X 2 5)
  have e26 := ljPair_ge_neg_one (sqDist X 2 6)
  have e34 := weak 3 4 (by decide) (by decide)
  have e35 := ljPair_ge_neg_one (sqDist X 3 5)
  have e36 := ljPair_ge_neg_one (sqDist X 3 6)
  have e45 := ljPair_ge_neg_one (sqDist X 4 5)
  have e46 := ljPair_ge_neg_one (sqDist X 4 6)
  have e56 := ljPair_ge_neg_one (sqDist X 5 6)
  have cap (q : ℝ) (h : ljPair q ≤ -3/5) : q ≤ 7/5 :=
    clipUpper (by norm_num) (by norm_num [ljPair]) h
  have b25 : sqDist X 2 5 ∈ Set.Icc (4/5:ℝ) (7/5) :=
    ⟨by linarith only [sep 2 5 (by decide)], cap _ (by linarith only [energy,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e26,e34,e35,e36,e45,e46,e56])⟩
  have b26 : sqDist X 2 6 ∈ Set.Icc (4/5:ℝ) (7/5) :=
    ⟨by linarith only [sep 2 6 (by decide)], cap _ (by linarith only [energy,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e34,e35,e36,e45,e46,e56])⟩
  have b35 : sqDist X 3 5 ∈ Set.Icc (4/5:ℝ) (7/5) :=
    ⟨by linarith only [sep 3 5 (by decide)], cap _ (by linarith only [energy,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e36,e45,e46,e56])⟩
  have b36 : sqDist X 3 6 ∈ Set.Icc (4/5:ℝ) (7/5) :=
    ⟨by linarith only [sep 3 6 (by decide)], cap _ (by linarith only [energy,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e45,e46,e56])⟩
  have b45 : sqDist X 4 5 ∈ Set.Icc (4/5:ℝ) (7/5) :=
    ⟨by linarith only [sep 4 5 (by decide)], cap _ (by linarith only [energy,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e46,e56])⟩
  have b46 : sqDist X 4 6 ∈ Set.Icc (4/5:ℝ) (7/5) :=
    ⟨by linarith only [sep 4 6 (by decide)], cap _ (by linarith only [energy,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e56])⟩
  have ab : 4/5 ≤ sqDist X 5 6 := by linarith only [sep 5 6 (by decide)]
  exact orientationCycle
    (opposite X 5 6 2 3 ab (weakLong (sep 2 3 (by decide)) e23) b25 b26 b35 b36)
    (opposite X 5 6 2 4 ab (weakLong (sep 2 4 (by decide)) e24) b25 b26 b45 b46)
    (opposite X 5 6 3 4 ab (weakLong (sep 3 4 (by decide)) e34) b35 b36 b45 b46)

end MorseAnd2DLJ.Replay
