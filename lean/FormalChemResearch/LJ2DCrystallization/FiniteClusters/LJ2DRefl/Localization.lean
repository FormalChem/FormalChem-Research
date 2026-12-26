module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Cones

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
noncomputable section

-- N4/localization.json.gz, node 2, receipt closure excluded_energy.
-- Right child of root split 0, edge 1 = (0,2). This receipt uses
-- localization._analytic_leaf, without a dual or a stationary-point claim.
theorem localization2 (X : Config 2 4)
    (energy : ljEnergy 2 4 X ≤ -101468417169 / 20000000000)
    (weak : -1/10 ≤ ljPair (sqDist X 0 1))
    (right : 7862535978869497/4503599627370496 ≤ sqDist X 0 2) : False := by
  have h : (17:ℝ)/10 < sqDist X 0 2 := by linarith
  have he := ljPair_strictMonoOn (show (1:ℝ) ≤ 17/10 by norm_num)
    (show 1 ≤ sqDist X 0 2 by linarith) h
  norm_num [ljEnergy, Pilot.pairs4] at energy
  have h0 : -1/2 < ljPair (17/10) := by norm_num [ljPair]
  linarith only [energy, weak, he, h0, ljPair_ge_neg_one (sqDist X 0 3),
    ljPair_ge_neg_one (sqDist X 1 2), ljPair_ge_neg_one (sqDist X 1 3),
    ljPair_ge_neg_one (sqDist X 2 3)]

theorem localizationRootRight (X : Config 2 4) (free : CollisionFree X)
    (energy : ljEnergy 2 4 X ≤ -101468417169 / 20000000000)
    (mask : weakPairs (fun r => ljPair (r^2)) X (1/10) = {(0,1)})
    (right : 7862535978869497/4503599627370496 ≤ sqDist X 0 2) : False := by
  apply localization2 X energy _ right
  have h : (0,1) ∈ weakPairs (fun r => ljPair (r^2)) X (1/10) := by rw [mask]; decide
  have w := (Finset.mem_filter.mp h).2
  simp only [pairEnergy,Real.sq_sqrt (free 0 1 (by decide)).le] at w
  linarith

end
end MorseAnd2DLJ.Replay
