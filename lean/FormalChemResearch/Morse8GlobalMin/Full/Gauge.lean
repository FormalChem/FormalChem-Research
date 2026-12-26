module

public import FormalChemResearch.Morse8GlobalMin.Full.Critical

@[expose] public section


/-! Return the critical configuration to the triangular coordinate chart
of the two archives. Translation and the rotation in the last two axes
preserve all pair distances. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness

noncomputable def height (x : Params) := Real.sqrt ((x 0)^2+4*(x 2)^2)

noncomputable def chart (x : Params) : Shape := fun i =>
  let y := model x i 1
  let z := model x i 2 + x 2
  ![model x i 0 + x 0, (y*x 0+2*x 2*z)*(height x)⁻¹, (x 0*z-2*x 2*y)*(height x)⁻¹]

def heightBand : Band :=
  ⟨1565389423028044930114/10^21,1565389423028044930117/10^21⟩

theorem height_bound {x : Params} (h : InWindow rootWindow x) : heightBand.holds (height x) := by
  let b := rootWindow 0*rootWindow 0 + exactBand 4*(rootWindow 2*rootWindow 2)
  have hh : heightBand.lo^2 ≤ b.lo ∧ b.hi ≤ heightBand.hi^2 ∧ 0 ≤ heightBand.hi :=
    by decide +kernel
  have hb : b.holds ((x 0)^2+4*(x 2)^2) := by
    simpa [pow_two,b] using ((h 0).mul (h 0)).add ((exact_holds 4).mul ((h 2).mul (h 2)))
  exact ⟨Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast hh.1) hb.1),
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hh.2.2,hb.2.trans (by exact_mod_cast hh.2.1)⟩⟩

set_option maxHeartbeats 1000000 in
theorem chart_dist {x : Params} (hx : InWindow rootWindow x) (i j : Fin 8) :
    sqDist (model x) i j = sqDist (chart x) i j := by
  have hp := (height_bound hx).pos (by decide +kernel)
  have hq : (height x)^2 = (x 0)^2+4*(x 2)^2 := Real.sq_sqrt (by positivity)
  simp only [sqDist,chart,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  simp
  field_simp
  rw [hq]
  ring

def modelBox (b : Window) : Fin 8 → Fin 3 → Band :=
  let z := exactBand 0
  ![![-b 0,z,-b 2], ![b 0,z,-b 2], ![z,b 0,b 2], ![z,-b 0,b 2],
    ![z,b 1,-b 3], ![b 1,z,b 3], ![-b 1,z,b 3], ![z,-b 1,-b 3]]

set_option maxHeartbeats 2000000 in
theorem model_bound {b : Window} {x : Params} (hx : InWindow b x) (i : Fin 8) (j : Fin 3) :
    (modelBox b i j).holds (model x i j) := by
  have hz : (exactBand 0).holds 0 := by simpa using exact_holds 0
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  fin_cases i <;> fin_cases j <;>
    simp [modelBox,model,hz,h0,h1,h2,h3,h0.neg,h1.neg,h2.neg,h3.neg]

def chartBox (i : Fin 8) (j : Fin 3) : Band :=
  let v := modelBox rootWindow i
  let a := rootWindow 0
  let c := rootWindow 2
  let z := v 2+c
  if j < i.val then
    ![v 0+a, (v 1*a+exactBand 2*c*z)*heightBand⁻¹,
      (a*z-exactBand 2*c*v 1)*heightBand⁻¹] j
  else exactBand 0

private theorem chart_bound {x : Params} (h : InWindow rootWindow x) (i : Fin 8) (j : Fin 3) :
    (chartBox i j).holds (chart x i j) := by
  unfold chartBox chart
  dsimp only
  split
  · have hz := (model_bound h i 2).add (h 2)
    have hi := (height_bound h).inv (by decide +kernel)
    have hc : (exactBand 2*rootWindow 2).holds (2*x 2) := by
      simpa using (exact_holds 2).mul (h 2)
    fin_cases j
    · exact (model_bound h i 0).add (h 0)
    · exact (((model_bound h i 1).mul (h 0)).add (hc.mul hz)).mul hi
    · exact (((h 0).mul hz).sub (hc.mul (model_bound h i 1))).mul hi
  · rename_i hn
    have he : chart x i j = 0 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl|rfl|rfl <;> fin_cases j <;> norm_num at hn
      all_goals simp [chart,model]
      ring_nf
      simp
    change (exactBand 0).holds (chart x i j)
    rw [he]
    simpa using exact_holds 0

def chartOK (g : GaugeBox) : Bool :=
  decide (∀ i j, (g i j).1 ≤ (chartBox i j).lo ∧ (chartBox i j).hi ≤ (g i j).2)

theorem chart_fits (g : GaugeBox) (hg : chartOK g = true) {x : Params} (hx : InWindow rootWindow x) :
    Fits g (model x) := by
  refine ⟨chart x,?_,chart_dist hx⟩
  intro i j
  have h := chart_bound hx i j
  have hh := of_decide_eq_true hg i j
  exact ⟨le_trans (by exact_mod_cast hh.1) h.1,h.2.trans (by exact_mod_cast hh.2)⟩

end Morse8

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness

def contained (g : GaugeBox) (c : Centre) (r : ℚ) : Bool :=
  decide (∀ i j, c i j-r ≤ (g i j).1 ∧ (g i j).2 ≤ c i j+r)

theorem in_chart_ball {g : GaugeBox} {c : Centre} {r : ℚ} {Y : Points 3 8}
    (hf : Fits g Y) (h : contained g c r = true) :
    ∃ Z : Shape, (∀ i j, |Z i j-(c i j:ℝ)| ≤ r) ∧ ∀ i j, sqDist Y i j = sqDist Z i j := by
  obtain ⟨Z,hz,he⟩ := hf
  refine ⟨Z,fun i j => ?_,he⟩
  obtain ⟨hl,hu⟩ := of_decide_eq_true h i j
  have h₁ := ((Rat.cast_le (K := ℝ)).mpr hl).trans (hz i j).1
  have h₂ := (hz i j).2.trans ((Rat.cast_le (K := ℝ)).mpr hu)
  push_cast at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Morse8
