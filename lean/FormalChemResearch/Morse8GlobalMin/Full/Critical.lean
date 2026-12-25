module

public import FormalChemResearch.Morse8GlobalMin.Full.Contraction
public import FormalChemResearch.Morse8GlobalMin.Full.Forces

@[expose] public section


/-! The decimal integers are proposals. The kernel checks both the residual
at the centre and the secant matrix on the closed parameter ball. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def guess : Fin 4 → ℚ :=
  ![486132545644779941741205282 / 10^27, 619885927847640138462401746 / 10^27,
    743995832278817498323181252 / 10^27, 197597133961206031990259595 / 10^27]

def rootRadius : ℚ := 1 / 10^22
def rootWindow := around guess rootRadius

def nearGrid (n : ℕ) (e : ℚ) : Band :=
  ⟨n/10^30-e,n/10^30+e⟩

def profile (e : ℚ) : Profile :=
  let w := fun r u => Radial.mk (nearGrid r e) (nearGrid u (5*e))
  ![w 972265091289559883482410564000 1086764274820772604714147461323,
    w 1239771855695280276924803492000 487085519260168029221410251011,
    w 1639136631786120951142290447164 146987181695127006907024061489,
    w 961610959008782636624427395248 1122060944064771576581357212304,
    w 958715261692325390644695423600 1131850852007228778496006466575,
    w 1452540594193218832430326079848 257271898486325564449004230034,
    w 951045362389928533372763203306 1158196336643124323820002566414]

def rootProfile := profile (1/10^20)
def centreProfile := profile (1/10^28)

theorem root_ok : profileOK rootWindow rootProfile = true := by decide +kernel
theorem centre_ok : profileOK (around guess 0) centreProfile = true := by decide +kernel
theorem root_rows : ∀ i, rowCheck rootWindow rootProfile i = true := by decide +kernel
theorem root_residual : residualCheck guess rootRadius centreProfile = true := by decide +kernel

theorem critical_exists :
    ∃ x, InWindow rootWindow x ∧ CollisionFree (model x) ∧ Stationary E (model x) := by
  obtain ⟨x,hx,h⟩ := contraction_root guess rootRadius rootProfile centreProfile
    (by decide +kernel) root_ok centre_ok root_rows root_residual
  have hf := profile_free root_ok hx
  exact ⟨x,hx,hf,orbit_stationary x hf h⟩

open scoped Matrix in
theorem critical_gram {x : Params} (hx : InWindow rootWindow x) :
    gramLower (5205831/4194304) ((model x)ᵀ * model x) := by
  have bound (i : Fin 4) := (hx i).mul (hx i)
  have hv : ∀ i j : Fin 4, i.val + 1 = j.val → (i = 0 ∨ i = 2) →
      (5205831/4194304:ℚ) ≤ (if i = 0 then 2 else 4)*
        (rootWindow i*rootWindow i+rootWindow j*rootWindow j).lo := by decide +kernel
  apply model_gram
  · have h := ((Rat.cast_le (K := ℝ)).mpr (hv 0 1 rfl (.inl rfl)))
    simp only [ite_true,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at h
    linarith only [h,((bound 0).add (bound 1)).1]
  · have h := ((Rat.cast_le (K := ℝ)).mpr (hv 2 3 rfl (.inr rfl)))
    simp only [show (2:Fin 4) ≠ 0 by decide,ite_false] at h
    push_cast at h
    linarith only [h,((bound 2).add (bound 3)).1]

end Morse8

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness

noncomputable def criticalParams : Params := Classical.choose critical_exists
noncomputable def criticalPoint := model criticalParams

theorem critical_window : InWindow rootWindow criticalParams :=
  (Classical.choose_spec critical_exists).1

theorem critical_free : CollisionFree criticalPoint := (Classical.choose_spec critical_exists).2.1
theorem critical_stationary : Stationary E criticalPoint := (Classical.choose_spec critical_exists).2.2
theorem critical_centered : GeneralRigidityUniqueness.centered criticalPoint :=
  model_centered criticalParams

end Morse8
