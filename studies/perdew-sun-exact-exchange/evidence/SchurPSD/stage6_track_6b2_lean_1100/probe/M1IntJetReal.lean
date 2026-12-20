import PerdewSunSchurPSD6Cert.M1IntJet
import PerdewSunSchurPSD6Cert.M1IntExpReal
import PerdewSunSchurPSD6Cert.M1IntBernsteinReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PerdewSunSchurPSD6Cert.M1IntJet
open M1IntCore
theorem natCastZ (n : ℕ) : ((Int.ofNat n : ℤ) : ℝ) = n := by exact Int.cast_natCast n
theorem powNat (a b : ℕ) : Nat.pow a b = a^b := rfl

theorem homogeneous_eval (a b : ℕ) (hb : 0 < b) (cs : List ℤ) :
    (homogeneous a b cs : ℝ) = evalZ (a/(b:ℝ)) cs * (b:ℝ)^(cs.length-1) := by
  have hn : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  induction cs with
  | nil => simp [homogeneous,evalZ,evalR]
  | cons c cs ih =>
    cases cs with
    | nil => simp [homogeneous,evalZ,evalR]
    | cons d ds =>
      unfold evalZ at ih ⊢
      rw [homogeneous,Int.cast_add,Int.cast_mul,Int.cast_mul,ih]
      simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,evalR,natCastZ,powNat,
        Nat.cast_mul,Nat.cast_pow,pow_succ]
      field_simp

def Encloses (a b : ℕ) (r : Row) : Prop :=
  (r.lo:ℝ) / M1IntExp.scale ≤ evalZ (a/(b:ℝ)) r.coeff / r.den ∧
    evalZ (a/(b:ℝ)) r.coeff / r.den ≤ ((r.lo:ℝ)+1) / M1IntExp.scale

theorem checkRow_sound {a b : ℕ} {r : Row} (h : checkRow a b r = true) :
    Encloses a b r := by
  simp only [checkRow,Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hd⟩,hl⟩,hr⟩ := h
  have h₁ := (Int.cast_le (R:=ℝ)).mpr hl
  have h₂ := (Int.cast_le (R:=ℝ)).mpr hr
  simp only [powNat] at h₁ h₂
  push_cast at h₁ h₂
  simp only [natCastZ,Nat.cast_mul,Nat.cast_pow] at h₁ h₂
  rw [homogeneous_eval a b hb] at h₁ h₂
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hd' : (0:ℝ)<r.den := by exact_mod_cast hd
  have hz := pow_pos hb' (r.coeff.length-1)
  unfold Encloses
  rw [div_le_div_iff₀ M1IntExp.scale_pos hd',div_le_div_iff₀ hd' M1IntExp.scale_pos]
  constructor
  · apply le_of_mul_le_mul_right _ hz
    linarith only [h₁]
  · apply le_of_mul_le_mul_right _ hz
    linarith only [h₂]

theorem check_sound {a b n : ℕ} {rs : List Row} (h : check a b n rs = true) :
    rs.length = n ∧ ∀ r ∈ rs, Encloses a b r := by
  simp only [check,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h
  exact ⟨h.1,fun r hr => checkRow_sound (h.2 r hr)⟩

theorem pref_enclosure {p l h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hmin : l^2 ≤ (p/(314159265358979323847/100000000000000000000))^3)
    (hmax : (p/(314159265358979323846/100000000000000000000))^3 ≤ h^2) :
    l ≤ (p/Real.pi)^(3/2:ℝ) ∧ (p/Real.pi)^(3/2:ℝ) ≤ h := by
  have hp' := div_nonneg hp Real.pi_pos.le
  have he : ((p/Real.pi)^(3/2:ℝ))^2 = (p/Real.pi)^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hp']
    norm_num
  have hpi₁ := div_le_div_of_nonneg_left hp Real.pi_pos
    (show Real.pi ≤ 314159265358979323847/100000000000000000000 by linarith [Real.pi_lt_d20])
  have hpi₂ := div_le_div_of_nonneg_left hp
    (show (0:ℝ) < 314159265358979323846/100000000000000000000 by norm_num)
    (show 314159265358979323846/100000000000000000000 ≤ Real.pi by linarith [Real.pi_gt_d20])
  have hb := hmin.trans (pow_le_pow_left₀ (by positivity) hpi₁ 3)
  have ht := (pow_le_pow_left₀ hp' hpi₂ 3).trans hmax
  have hn := Real.rpow_nonneg hp' (3/2:ℝ)
  constructor <;> nlinarith

end PerdewSunSchurPSD6Cert.M1IntJet
