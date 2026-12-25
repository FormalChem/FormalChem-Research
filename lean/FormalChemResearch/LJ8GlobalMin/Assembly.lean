module

public import FormalChemResearch.LJ8GlobalMin.Rigidity

/-!
# Part I — LJ8 global optimality and uniqueness (assembly)

This module packages the verified LJ8 analytic spine:

* the `Certified` rigidity-ball interface: collision-free stationary point `Y`
  with candidate mask `153240326`, exact energy interval of width `2 · 10⁻⁴⁸`
  and strict growth of radius `1/25` on the rigid-motion slice;
* the candidate exterior gluing interface `hCand`;
* the census partition interface `hCensus` (every sublevel configuration carries
  the candidate mask or one of the 1,055 non-candidate masks);
* the non-candidate exclusion interface `hNonCand`, discharged in-tree by the
  pure-Lean tree checker on a forest of replayed trees (in-tree pilot trees;
  full 1,055-tree shards are emitted by the deterministic transpiler);
* attainment `hattains` of a collision-free global minimiser.

From these, the assembly theorem derives global optimality, uniqueness up to
congruence, and the exact energy interval.  The LJ8 lower floor
`-19821489193 / 10⁹` is exported for the LJ9 layer.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- Lower endpoint of the certified LJ8 energy interval. -/
def exactEnergyLower : ℝ :=
  -19821489192154760636229140601244399040831505628955 / 10 ^ 48

/-- Upper endpoint of the certified LJ8 energy interval. -/
def exactEnergyUpper : ℝ :=
  -19821489192154760636229140601244399040831505628953 / 10 ^ 48

theorem energy_width :
    exactEnergyUpper - exactEnergyLower = 2 / 10 ^ 48 ∧ exactEnergyUpper < U8 := by
  unfold exactEnergyUpper exactEnergyLower U8
  norm_num

/-- The certified LJ8 rigidity ball and witness package. -/
structure Certified (Y : Config 3 8) : Prop where
  /-- The certified point is collision-free. -/
  free : CollisionFree Y
  /-- It is a stationary point of the energy. -/
  stationary : Stationary 8 Y
  /-- Its weak graph is the candidate mask `153240326`. -/
  mask : HasMask Y candidateMask
  /-- Energy interval of width `2 · 10⁻⁴⁸`. -/
  energyBounds : exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper
  /-- Strict growth on the rigid-motion slice within radius `1/25`. -/
  strict : StrictGrowth (energy 8) Y (1 / 25)

theorem Certified.upper {Y : Config 3 8} (h : Certified Y) : energy 8 Y ≤ U8 :=
  h.energyBounds.2.trans energy_width.2.le

/-- The LJ8 assembly theorem: global optimality and uniqueness up to congruence. -/
theorem lj8_global_optimality_and_uniqueness_of_non_candidate
    (Y : Config 3 8) (hY : Certified Y)
    (hCand : ∀ X : Config 3 8, CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 →
      HasMask X candidateMask →
      ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ 1 / 25)
    (hCensus : ∀ X : Config 3 8, CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 →
      HasMask X candidateMask ∨ ∃ m ∈ nonCandidateMasks, HasMask X m)
    (hNonCand : ∀ m ∈ nonCandidateMasks, ∀ X : Config 3 8,
      CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 → HasMask X m → False)
    (hattains : ∃ X : Config 3 8, GlobalMinimizer 8 X) :
    ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper := by
  have hYfree := hY.free
  have hYupper : energy 8 Y ≤ U8 := hY.upper
  have hsame (X : Config 3 8) (hX : GlobalMinimizer 8 X) : congruent X Y := by
    have hXle := hX.2 Y hYfree
    have hsub := hXle.trans hYupper
    have hstat := stationary_of_globalMinimizer hX
    rcases hCensus X hX.1 hstat hsub with hc | ⟨m, hm, hmask⟩
    · exact congruent_of_glued_below hY.strict (fun A B hAB => energy_congruent hAB) hXle
        (hCand X hX.1 hstat hsub hc)
    · exact (hNonCand m hm X hX.1 hstat hsub hmask).elim
  obtain ⟨X₀, hX₀⟩ := hattains
  have hXY₀ := hsame X₀ hX₀
  have hmin : GlobalMinimizer 8 Y := by
    refine ⟨hYfree, fun Z hZ => ?_⟩
    have e := energy_congruent hXY₀
    calc energy 8 Y = energy 8 X₀ := e.symm
      _ ≤ energy 8 Z := hX₀.2 Z hZ
  refine ⟨Y, hYfree, hmin, fun X => ⟨hsame X, fun hXY => ?_⟩, hY.energyBounds.1, hY.energyBounds.2⟩
  constructor
  · exact (collisionFree_congruent hXY).mpr hmin.1
  · intro Z hZ
    rw [energy_congruent hXY]
    exact hmin.2 Z hZ

/-- The intrinsic freedom of the assembly: all hypotheses above are stated for
`Y`, and the output refers to the same `Y`. -/
theorem lj8_global_optimality_and_uniqueness_of_non_candidate_witness
    (hRig : ∃ Y : Config 3 8, Certified Y)
    (hCand : ∀ Y : Config 3 8, Certified Y → ∀ X : Config 3 8, CollisionFree X →
      Stationary 8 X → energy 8 X ≤ U8 → HasMask X candidateMask →
      ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ 1 / 25)
    (hCensus : ∀ X : Config 3 8, CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 →
      HasMask X candidateMask ∨ ∃ m ∈ nonCandidateMasks, HasMask X m)
    (hNonCand : ∀ m ∈ nonCandidateMasks, ∀ X : Config 3 8,
      CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 → HasMask X m → False)
    (hattains : ∃ X : Config 3 8, GlobalMinimizer 8 X) :
    ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper := by
  obtain ⟨Y, hY⟩ := hRig
  exact lj8_global_optimality_and_uniqueness_of_non_candidate Y hY (hCand Y hY)
    hCensus hNonCand hattains

/-- The LJ8 lower floor `-19821489193 / 10⁹ = -19.821489193` follows from the
assembly conclusion. -/
theorem lj8_floor_of_assembly
    (h : ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper) :
    ∀ X : Config 3 8, CollisionFree X → -(19821489193 : ℝ) / 10 ^ 9 ≤ energy 8 X := by
  obtain ⟨Y, _, hmin, _, hLo, _⟩ := h
  intro X hX
  have h1 : energy 8 Y ≤ energy 8 X := hmin.2 X hX
  have h2 : -(19821489193 : ℝ) / 10 ^ 9 ≤ exactEnergyLower := by
    unfold exactEnergyLower; norm_num
  linarith only [h1, hLo, h2]

/-- Explicit lower bound version taking a minimiser directly. -/
theorem lj8_energy_lower_bound {Y : Config 3 8} (hmin : GlobalMinimizer 8 Y)
    (hLo : exactEnergyLower ≤ energy 8 Y) :
    ∀ X : Config 3 8, CollisionFree X → -(19821489193 : ℝ) / 10 ^ 9 ≤ energy 8 X := by
  intro X hX
  have h1 : energy 8 Y ≤ energy 8 X := hmin.2 X hX
  have h2 : -(19821489193 : ℝ) / 10 ^ 9 ≤ exactEnergyLower := by
    unfold exactEnergyLower; norm_num
  linarith only [h1, hLo, h2]

end FormalChemResearch.LJ8GlobalMin
