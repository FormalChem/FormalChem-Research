module

public import FormalChemResearch.PerdewSunFx.LeafSoundness

public import FormalChemResearch.PerdewSunFx.Margin128

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Minorant Reciprocal
noncomputable section

private def flat : ℕ := 0x200000000002086ac35105260000100000000001043561a882930000080000000000821ab0d441498000040000000000410d586a20a4c0000200000000002086ac35105260000100000000001043561a8829300000862ee03bd887f0000000000000

private theorem flat_cert : accepted flat = true ∧ unpack flat =
    ⟨0,lastKnot,⟨3*10^20,3*10^20,3*10^20,3*10^20,3*10^20,3*10^20⟩⟩ := by
  constructor
  · decide +kernel
  · rfl

theorem chart_floor {t : ℝ} (ht : 0 < t) (hu : t ≤ node lastKnot) :
    3*10^20/(10:ℝ)^36 ≤ chart tailCap lastKnot panels t := by
  apply le_trans _ (chart_lower flat flat_cert.1 t ?_ ?_)
  · rw [flat_cert.2,evaluate,value]
    norm_num [lastKnot]
    apply le_of_eq
    ring
  · rw [flat_cert.2];simp;positivity
  · rw [flat_cert.2]
    exact (le_div_iff₀ (by positivity : (0:ℝ)<10^9)).mp hu

theorem short_payment {r w : ℝ} (hr : r ∈ Set.Ico 0 1) (hw : 0 < w)
    (hu : w ≤ 1/200000) (hcap : (1+r)/w ≤ node lastKnot) :
    12/5 ≤ payment r w + payment (-r) w := by
  have hl := div_pos (sub_pos.mpr hr.2) hw
  have hh := div_pos (show 0 < 1+r by linarith [hr.1]) hw
  have hm := (div_le_div_of_nonneg_right (show 1-r ≤ 1+r by linarith [hr.1]) hw.le).trans hcap
  rw [payment,payment,sub_neg_eq_add,← sub_eq_add_neg]
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (chart_floor hh hcap) (pow_nonneg hl.le 3)) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (chart_floor hl hm)
       (pow_nonneg hh.le 3)) (by norm_num)))
  have h := pow_le_pow_left₀ hw.le hu 3
  field_simp
  linarith only [h,sq_nonneg r]

end

end FormalChemResearch.PerdewSunFx.D128
