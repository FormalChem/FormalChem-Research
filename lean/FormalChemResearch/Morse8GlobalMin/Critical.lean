module

public import FormalChemResearch.Morse8GlobalMin.Contraction

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open Matrix

/-! ### The exact `D_{2d}` critical configuration via contraction -/

def guess : Fin 4 → ℚ :=
  ![486132545644779941741205282 / 10 ^ 27, 619885927847640138462401746 / 10 ^ 27,
    743995832278817498323181252 / 10 ^ 27, 197597133961206031990259595 / 10 ^ 27]

def rootRadius : ℚ := 1 / 10 ^ 22
def rootWindow : Window := around guess rootRadius

def nearGrid (n : ℕ) (e : ℚ) : Band :=
  ⟨n / 10 ^ 30 - e, n / 10 ^ 30 + e⟩

def profile (e : ℚ) : Profile :=
  let w := fun r u => Radial.mk (nearGrid r e) (nearGrid u (5 * e))
  ![w 972265091289559883482410564000 1086764274820772604714147461323,
    w 1239771855695280276924803492000 487085519260168029221410251011,
    w 1639136631786120951142290447164 146987181695127006907024061489,
    w 961610959008782636624427395248 1122060944064771576581357212304,
    w 958715261692325390644695423600 1131850852007228778496006466575,
    w 1452540594193218832430326079848 257271898486325564449004230034,
    w 951045362389928533372763203306 1158196336643124323820002566414]

def rootProfile : Profile := profile (1 / 10 ^ 20)
def centreProfile : Profile := profile (1 / 10 ^ 28)

set_option maxRecDepth 32768 in
theorem root_ok : profileOK rootWindow rootProfile = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem centre_ok : profileOK (around guess 0) centreProfile = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem root_rows : ∀ i, rowCheck rootWindow rootProfile i = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem root_residual : residualCheck guess rootRadius centreProfile = true := by decide +kernel

/-- The force on the four-dimensional invariant subspace vanishes at the root. -/
theorem loads_zero (x : Params) (g : Orbit → ℝ) (h : forceSum x g = 0)
    (i : Fin 8) (a : Fin 3) :
    (∑ j, g (orbitOf i j) * (model x i a - model x j a)) = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  norm_num [forceSum, axis, form, Fin.sum_univ_succ] at h0 h1 h2 h3
  fin_cases i <;> fin_cases a <;> norm_num [orbitOf, model, Fin.sum_univ_succ] <;>
    linarith only [h0, h1, h2, h3]

theorem orbit_stationary (x : Params) (hf : CollisionFree (model x))
    (h : orbitForce x = 0) : Stationary (energyN (n := 8)) (model x) := by
  apply (stationary_iff_loads _ hf).mpr
  intro i a
  refine Eq.trans ?_ (loads_zero x _ h i a)
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he]
  · unfold gamma morseDistance
    rw [model_distance x i j he]

theorem critical_exists :
    ∃ x, InWindow rootWindow x ∧ CollisionFree (model x) ∧
      Stationary (energyN (n := 8)) (model x) := by
  obtain ⟨x, hx, h⟩ := contraction_root guess rootRadius rootProfile centreProfile
    (by decide +kernel) root_ok centre_ok root_rows root_residual
  have hf := profile_free root_ok hx
  exact ⟨x, hx, hf, orbit_stationary x hf h⟩

theorem critical_gram {x : Params} (hx : InWindow rootWindow x) :
    gramLower (5205831 / 4194304) ((modelMat x)ᵀ * modelMat x) := by
  have bound (i : Fin 4) := (hx i).mul (hx i)
  have hv : ∀ i j : Fin 4, i.val + 1 = j.val → (i = 0 ∨ i = 2) →
      (5205831 / 4194304 : ℚ) ≤ (if i = 0 then 2 else 4) *
        (rootWindow i * rootWindow i + rootWindow j * rootWindow j).lo := by
    decide +kernel
  apply model_gram
  · have h := ((Rat.cast_le (K := ℝ)).mpr (hv 0 1 rfl (.inl rfl)))
    simp only [ite_true, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at h
    linarith only [h, ((bound 0).add (bound 1)).1]
  · have h := ((Rat.cast_le (K := ℝ)).mpr (hv 2 3 rfl (.inr rfl)))
    simp only [show (2 : Fin 4) ≠ 0 by decide, ite_false] at h
    push_cast at h
    linarith only [h, ((bound 2).add (bound 3)).1]

noncomputable def criticalParams : Params := Classical.choose critical_exists

noncomputable def criticalPoint : ConfigN 8 := model criticalParams

theorem critical_window : InWindow rootWindow criticalParams :=
  (Classical.choose_spec critical_exists).1

theorem critical_free : CollisionFree criticalPoint :=
  (Classical.choose_spec critical_exists).2.1

theorem critical_stationary : Stationary (energyN (n := 8)) criticalPoint :=
  (Classical.choose_spec critical_exists).2.2

theorem critical_centered : centered criticalPoint :=
  model_centered criticalParams

end FormalChemResearch.Morse8GlobalMin
