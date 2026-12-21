import Stage8Universal.D512.Analytic.ProfileSurface

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

variable {b : Box} {p m : PieceData}

def cleared (b : Box) (a : Table) (p m : PieceData) (x y : ℝ) :=
  (profileDen b p m:ℝ)*rW b y ^ extra b*surfaceInt a x y +
  (b.v:ℝ)^extra b*(realNum b p m x y - 10*(profileDen b p m:ℝ))

theorem lifted_num (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true) :
    Represents 62 (61+extra b) (profileNum b p m*E^52*F^(61+extra b-order b))
      (2^1594) (realNum b p m) := by
  have h := numerator_form hz hp hm
  have ht (k : ℕ) (hk : k ≤ 61) :
      Represents 62 (order b+k) (profileNum b p m*E^52*F^k)
        (2^1594) (realNum b p m) := by
    have hf := (oneY.pow k).relax (B := 2^61) (pow_le_pow_right₀ (by decide +kernel) hk)
    have hh := ((h.mul (oneX.pow 52)).mul hf).relax (B := 2^1594) (by decide +kernel)
    simpa only [one_pow,mul_one,Nat.zero_mul,Nat.one_mul,Nat.add_zero] using hh
  have e : order b ≤ 61+extra b ∧ 61+extra b-order b ≤ 61 := by
    unfold order extra
    split <;> decide +kernel
  have hu := ht _ e.2
  rw [Nat.add_sub_of_le e.1] at hu
  exact hu

theorem score_form {x : ℕ} {a : Table} (ha : Bisect.Models x a)
    (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true) :
    Represents 62 (61+extra b) (score b x p m) (2^2046) (cleared b a p m) := by
  have hd := (den_bounds hz hp hm).2
  have hw := (axis_forms hz).2.2
  have hk : extra b ≤ 8 := by unfold extra; split <;> decide +kernel
  have hv : (b.v:ℤ) ≤ Q := by rw [legal,decide_eq_true_eq] at hz; exact_mod_cast hz.2.2.2.1
  have hscale : |(b.v:ℤ)^extra b| ≤ 2^320 := by
    rw [abs_pow,abs_of_nonneg (by positivity : (0:ℤ) ≤ b.v)]
    refine (pow_le_pow_left₀ (by positivity) hv _).trans ?_
    exact (pow_le_pow_right₀ (by decide +kernel : (1:ℤ) ≤ Q) hk).trans (by decide +kernel)
  have hw' := (hw.pow (extra b)).relax (B := 2^328)
    ((pow_le_pow_right₀ (by decide +kernel : (1:ℤ) ≤ 2^41) hk).trans (by decide +kernel))
  have h₁ := (((hw'.scale (profileDen b p m)).relax (B := 2^1739)
    ((mul_le_mul_of_nonneg_right hd (by positivity)).trans (by decide +kernel))).mul (baseline ha))
  have he := (oneY.pow (61+extra b)).relax (B := 2^69)
    (pow_le_pow_right₀ (by decide +kernel) (by omega))
  have hc := (((oneX.pow 62).scale (10*profileDen b p m)).mul he).relax (B := 2^1546)
    (by rw [abs_mul]; norm_num; omega)
  simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero] at hc
  have h₂ := ((lifted_num hz hp hm).sub hc).scale ((b.v:ℤ)^extra b)
  have h₁' : Represents 62 (61+extra b)
      (profileDen b p m * wy b ^ extra b * signedArea x) (2^1739 * 2^187)
      (fun u v => (profileDen b p m:ℝ)*rW b v ^ extra b*surfaceInt a u v) := by
    simpa only [Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_comm (extra b)] using h₁
  have h₂' : Represents 62 (61+extra b) ((b.v:ℤ)^extra b*
      (profileNum b p m*E^52*F^(61+extra b-order b) -
        10*profileDen b p m*E^62*F^(61+extra b))) (2^320*(2^1594+2^1546))
      (fun u v => (b.v:ℝ)^extra b*(realNum b p m u v - 10*(profileDen b p m:ℝ))) := by
    have cast : (((b.v:ℤ)^extra b:ℤ):ℝ) = (b.v:ℝ)^extra b := by push_cast; rfl
    simpa only [cast,one_pow,Int.cast_mul,Int.cast_ofNat,mul_one] using
      h₂.relax (mul_le_mul_of_nonneg_right hscale (by positivity))
  exact (h₁'.add h₂').relax (by decide +kernel)

theorem positive_score {x : ℕ} {a : Table} (ha : Bisect.Models x a)
    (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true)
    (hs : passes (63*(61+extra b+1)) (score b x p m) = true) :
    ∃ g, cleared b a p m = blend 62 (61+extra b) g ∧
      ∀ i ≤ 62, ∀ j ≤ 61+extra b, 0 ≤ g i j := by
  obtain ⟨c,hc,he,hf⟩ := decompose (score_form ha hz hp hm)
  have hb (i j : ℕ) := (hc i j).trans_lt (by decide +kernel : (2:ℤ)^2046 < 2^2047)
  rw [he] at hs
  have hu := peel_matrix hb hs
  refine ⟨_,hf,?_⟩
  intro i hi j hj
  exact div_nonneg (by exact_mod_cast hu i (by omega) j (by omega))
    (mul_pos (pos_weight hi) (pos_weight hj)).le

end Stage8Universal.D512.Candidate
