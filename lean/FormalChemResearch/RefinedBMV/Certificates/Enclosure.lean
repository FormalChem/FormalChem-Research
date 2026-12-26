module

public import FormalChemResearch.RefinedBMV.Certificates.Packed

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
noncomputable section

def denominator : ℕ := 11250000

def coefficients : ℕ → List ℕ
  | 1 => [58500000,122850000,131040000,72072000,17297280,576576]
  | 2 => [60750000,133650000,151470000,90882000,25446960,1696464]
  | 3 => [63000000,144900000,173880000,113022000,36167040,3616704]
  | 4 => [65250000,156600000,198360000,138852000,49986720,6664896]
  | _ => []

def horner (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | c::cs => c+x*horner x cs

def bracket (r : ℕ) (upper : Bool) :=
  denominator :: (coefficients r).take (if upper then 6 else 5)

theorem horner_nonneg {x : ℝ} (hx : 0 ≤ x) (cs : List ℕ) : 0 ≤ horner x cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih => rw [horner]; positivity

set_option maxHeartbeats 5000000 in
theorem fifth_bounds {r : ℕ} (hr : 0 < r) (h : r < 5) {x : ℝ} (hx : 0 ≤ x) :
    horner x (bracket r false)^5 ≤ (denominator:ℝ)^5 * (1+x)^(25+r) ∧
    (denominator:ℝ)^5 * (1+x)^(25+r) ≤ horner x (bracket r true)^5 := by
  interval_cases r <;> constructor <;>
    norm_num [bracket,coefficients,denominator,horner] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem enclose {a : ℝ} (ha : 1 ≤ a) (m : ℕ) (hm : 25 ≤ m) :
    (a^5)^(m/5-(if m%5=0 then 0 else 5)) * horner (a^5-1) (bracket (m%5) false) ≤ denominator*a^m ∧
    denominator*a^m ≤ (a^5)^(m/5-(if m%5=0 then 0 else 5)) * horner (a^5-1) (bracket (m%5) true) := by
  have hx : 0 ≤ a^5-1 := sub_nonneg.mpr (one_le_pow₀ ha)
  have ha' : 0 ≤ a := by linarith
  by_cases he : m%5=0
  · rw [ite_eq_left he,Nat.sub_zero,← pow_mul,show 5*(m/5) = m by omega,he]
    simp [bracket,coefficients,horner,mul_comm]
  simp only [ite_eq_right he]
  have hb := fifth_bounds (Nat.pos_of_ne_zero he) (Nat.mod_lt m (by decide)) hx
  simp only [add_sub_cancel,pow_right_comm a 5,← mul_pow] at hb
  have eq : (denominator:ℝ)*a^m = (a^5)^(m/5-5) * (denominator*a^(25+m%5)) := by
    rw [← pow_mul,mul_left_comm,← pow_add,show 5*(m/5-5)+(25+m%5)=m by omega]
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (by decide) (by positivity) hb.1)
    (by positivity),mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (by decide) (horner_nonneg hx _)
      hb.2) (by positivity)⟩

end
end FormalChemResearch.RefinedBMV.Radix
