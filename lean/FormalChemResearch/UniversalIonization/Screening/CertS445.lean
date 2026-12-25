module

public import FormalChemResearch.UniversalIonization.Screening.CertS445Part1
public import FormalChemResearch.UniversalIonization.Screening.CertS445Part2
public import FormalChemResearch.UniversalIonization.Screening.CertS445Part3
public import FormalChemResearch.UniversalIonization.Screening.CertS445Part4
public import FormalChemResearch.UniversalIonization.Screening.FourChannelLower
public import FormalChemResearch.UniversalIonization.Screening.HPSAlgebraS445
public import FormalChemResearch.UniversalIonization.Screening.VariationalBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open scoped ENNReal

def pathS445 : List WaveStep := pathS445_1 ++ (pathS445_2 ++ (pathS445_3 ++ (pathS445_4)))

private theorem gridS445_pass : FourChannel.checkWaveGrid (94807/100000) entriesS445 pathS445 = true := by
  unfold FourChannel.checkWaveGrid pathS445
  rw [entriesS445_valid, Bool.true_and, curvatureS445_eq, absWeightS445_eq]
  exact FourChannel.checkWavePath_append pathS445_1_ok
    (FourChannel.checkWavePath_append pathS445_2_ok
    (FourChannel.checkWavePath_append pathS445_3_ok
    (pathS445_4_ok)))

def certS445 : FourChannel.Certificate :=
  { exponent := 89/20, kappa := 94807/100000, dictionary := dictionaryS445,
    waves := entriesS445, path := pathS445 }

theorem check_s445 : FourChannel.checkWaveCert certS445 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨tailS445_ok, termsS445_ok⟩, gridS445_pass⟩

theorem residual_s445_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledFourResidual (89/20) (94807/100000) dictionaryS445 u t :=
  FourChannel.checkWaveCert_sound certS445 check_s445 u t hu ht

theorem beta3D_s445_ge_ennreal : (94807/100000 : ℝ≥0∞) ≤ beta3D (89/20) := by
  have h := beta3D_ge_of_four_channel (s := (89/20 : ℚ)) (κ := (94807/100000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dictionaryS445 residual_s445_nonneg dictionaryS445_valid
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h
  exact h

theorem beta3D_s445_ge : (94807/100000 : ℝ) ≤ (beta3D (89/20)).toReal := by
  have hfinite := (variational_ceiling_bound (89/20) (by norm_num)).trans_lt
    (show (4769/5000 : ℝ≥0∞) < ⊤ from ENNReal.div_lt_top (by simp) (by norm_num))
  have h : ENNReal.ofReal (94807/100000 : ℝ) ≤ beta3D (89/20) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simpa using beta3D_s445_ge_ennreal
  exact (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp h

theorem fermion_ionization_s445_Z1_of_beta3D {Z β A : ℝ} {N : ℕ} (hz : 1 ≤ Z)
    (inp : HPSAtomInputS445 Z N β A) (hβ : (beta3D (89/20)).toReal ≤ β) :
    (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  fermion_ionization_s445_Z1 hz inp (beta3D_s445_ge.trans hβ)

end AtomicIonization.Universal
