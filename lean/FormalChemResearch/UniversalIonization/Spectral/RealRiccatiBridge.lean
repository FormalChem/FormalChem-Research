module

public import FormalChemResearch.UniversalIonization.Spectral.RealRiccatiBridge.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Set Filter Topology
noncomputable section
open HeliumDianion.Bernstein
local infixl:65 " +ₚ " => addPoly
local infixl:70 " *ₚ " => mulPoly
open HeliumDianion
theorem he4_riccati_negIndex_le (cert : HeliumDianion.RiccatiCert)
    (h : HeliumDianion.RiccatiCertValid cert) :
    negIndexComplex (radialFormComplex 2 4 he4Screen cert.ell cert.tau) ≤ cert.cuts.length :=
  index_from_cuts (by norm_num) he4Screen_continuous cert.cuts (he4_riccati_nonneg cert h)

theorem general_riccati_negIndex_le {Z : ℕ} {beta : ℚ}
    (cert : SecondPeriod.GeneralRiccati.RiccatiCert Z beta)
    (h : SecondPeriod.GeneralRiccati.RiccatiCertValid cert) :
    negIndexComplex (radialFormComplex Z beta (fun _ => 0) cert.ell cert.tau) ≤ cert.cuts.length :=
  index_from_cuts (Rat.cast_pos.mpr h.1.1) continuous_const cert.cuts
    (general_riccati_nonneg cert h)

private theorem no_cuts {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ} {cuts : List ℚ}
    (hβ : 0 < β) (hS : Continuous S)
    (hc : ∀ u : RadialTestReal, (∀ c ∈ cuts, u.val c = 0) → 0 ≤ radialFormReal Z β S ell τ u)
    (hn : cuts = []) (u : RadialTestComplex) : 0 ≤ radialFormComplex Z β S ell τ u := by
  rw [radialFormComplex_eq_add hβ hS]
  exact add_nonneg (hc _ (by simp [hn])) (hc _ (by simp [hn]))

theorem he4S0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 2 4 he4Screen 0 (-21 / 2) u := by
  have h := no_cuts (by norm_num : (0 : ℝ) < 4) he4Screen_continuous
    (he4_riccati_nonneg he4S0 he4S0_valid) rfl u
  change 0 ≤ radialFormComplex 2 4 he4Screen 0 ((-21 / 2 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

theorem he4S1_negIndex_le :
    negIndexComplex (radialFormComplex 2 4 he4Screen 0 (-771 / 100)) ≤ 1 := by
  have h := he4_riccati_negIndex_le he4S1 he4S1_valid
  change negIndexComplex (radialFormComplex 2 4 he4Screen 0 ((-771 / 100 : ℚ) : ℝ)) ≤
    ((1 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem he4P0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 2 4 he4Screen 1 (-69 / 10) u := by
  have h := no_cuts (by norm_num : (0 : ℝ) < 4) he4Screen_continuous
    (he4_riccati_nonneg he4P0 he4P0_valid) rfl u
  change 0 ≤ radialFormComplex 2 4 he4Screen 1 ((-69 / 10 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

open LithiumDianion

theorem liGe6_S0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 3 (1/2) (fun _ => 0) 0 (-5/2) u := by
  have h := no_cuts (Rat.cast_pos.mpr liGe6_S0_valid.1.1) continuous_const
    (general_riccati_nonneg liGe6_S0 liGe6_S0_valid) rfl u
  change 0 ≤ radialFormComplex ((3 : ℕ) : ℝ) ((1/2 : ℚ) : ℝ) (fun _ => 0) 0
    ((-5 / 2 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

theorem liGe6_S1_negIndex_le :
    negIndexComplex (radialFormComplex 3 (1/2) (fun _ => 0) 0 (-4/5)) ≤ 1 := by
  have h := general_riccati_negIndex_le liGe6_S1 liGe6_S1_valid
  change negIndexComplex (radialFormComplex ((3 : ℕ) : ℝ) ((1/2 : ℚ) : ℝ) (fun _ => 0) 0
    ((-4 / 5 : ℚ) : ℝ)) ≤ ((1 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem liGe6_P0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 3 (1/2) (fun _ => 0) 1 (-4/5) u := by
  have h := no_cuts (Rat.cast_pos.mpr liGe6_P0_valid.1.1) continuous_const
    (general_riccati_nonneg liGe6_P0 liGe6_P0_valid) rfl u
  change 0 ≤ radialFormComplex ((3 : ℕ) : ℝ) ((1/2 : ℚ) : ℝ) (fun _ => 0) 1
    ((-4 / 5 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

end
end AtomicIonization.Unconditional
