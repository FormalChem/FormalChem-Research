module

public import FormalChemResearch.UniversalIonization.Screening.ThreeChannelEnergy
public import FormalChemResearch.UniversalIonization.Screening.VariationalCeiling

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

noncomputable def polarShellQuotientS4 (shells : List (ℚ × ℚ)) : ℝ :=
  let mass := (shells.map Prod.snd).sum
  let moment := (shells.map (fun (r,w) => w*r^3)).sum
  let energy := (shells.map (fun (r,w) => (shells.map (fun (t,v) =>
    (w:ℝ)*v*((r:ℝ)^4+(t:ℝ)^4)/2 *
      ((1/2:ℝ)*(∫ a in (-1:ℝ)..1, ((r:ℝ)^2+(t:ℝ)^2-2*r*t*a)^(-(1:ℝ)/2))))).sum)).sum
  energy/((mass*moment:ℚ):ℝ)

theorem polar_shell_quotient_eq (shells : List (ℚ × ℚ))
    (hr : ∀ p ∈ shells, 0 < p.1) : polarShellQuotientS4 shells = (shellQuotientS4 shells:ℝ) := by
  unfold polarShellQuotientS4 shellQuotientS4
  rw [Rat.cast_div]
  push_cast
  apply congrArg (fun a : ℝ => a / _)
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨r,w⟩
  have hR : (0:ℝ) < r := by exact_mod_cast hr (r,w) hp
  simp only [Function.comp_apply]
  push_cast
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro q hq
  rcases q with ⟨t,v⟩
  have hT : (0:ℝ) < t := by exact_mod_cast hr (t,v) hq
  simp only [Function.comp_apply]
  rw [shell_polar_average hR hT]
  push_cast
  ring

theorem polar_shell_trial_upper_s40 :
    polarShellQuotientS4 (shellTrial shellMassCounts (41/40)) ≤ (9426559/10000000:ℝ) := by
  rw [polar_shell_quotient_eq]
  · have H := (Rat.cast_le (K := ℝ)).mpr radial_trial_upper_s40
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at H
    exact H
  · intro p hp
    obtain ⟨⟨w,i⟩,_,h⟩ := List.mem_filterMap.mp hp
    dsimp only at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact pow_pos (by norm_num) _

end AtomicIonization.Universal
