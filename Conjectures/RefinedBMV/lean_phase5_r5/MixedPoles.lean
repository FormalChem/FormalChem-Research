import Poles
namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror
noncomputable section
set_option maxHeartbeats 3000000

theorem mixed_poles (n : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    let M := (n:ℝ)-1
    let b := x^4
    let d := y^4
    let p := b-1
    let q := b*d-1
    let r := d-1
    let C := 6*((compositions n 4).card : ℝ)
    p^2*q^2*r*b*(C*deltaKernel n 4 ![1,1,b,b*d]) = mixedLeft M b (x^n) d (y^n) ∧
    p^2*q*r^2*(C*deltaKernel n 4 ![1,b,b,b*d]) = mixedCenter M b (x^n) d (y^n) ∧
    p*q^2*r^2*(C*deltaKernel n 4 ![1,b,b*d,b*d]) = mixedRight M b (x^n) d (y^n) := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < y := by linarith
  have h₃ : 0 < x*y := by positivity
  have hb : 1 < x^4 := one_lt_pow₀ hx (by decide)
  have hd : 1 < y^4 := one_lt_pow₀ hy (by decide)
  have hbc : x^4 < x^4*y^4 := lt_mul_of_one_lt_right (by positivity) hd
  have hp := sub_pos.mpr hb
  have hq := sub_pos.mpr (hb.trans hbc)
  have hr := sub_pos.mpr hd
  have ha := scaled_kernel n 1 1 x (x*y) (by norm_num) (by norm_num) h₁.le h₃.le
  have hf := scaled_kernel n 1 x x (x*y) (by norm_num) h₁.le h₁.le h₃.le
  have hg := scaled_kernel n 1 x (x*y) (x*y) (by norm_num) h₁.le h₃.le h₃.le
  have hc := twice_unit n (x*y)
  simp only [one_pow,one_mul,mul_pow] at ha hf hg hc
  have hm := mixed_homog n hb hbc
  have hs := twice_scaled n (d:=y^4) (by positivity : 0 < x^4)
  have he : x^4*y^4-x^4 = x^4*(y^4-1) := by ring
  rw [hs.1,hs.2,pow_right_comm x 4 n,hc.1,hc.2,(twice_unit n x).1,
    (twice_unit n x).2,(twice_unit n y).1,(twice_unit n y).2,he] at hm
  dsimp only
  rw [ha,hf,hg,hm.1,hm.2.1,hm.2.2,mixedLeft,mixedCenter,mixedRight,t3]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem common_scale (n : ℕ) {a : ℝ} (ha : 0 < a) (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    normFactor n a * deltaKernel n 4 (fun i => a*v i) =
      6*((compositions n 4).card : ℝ) * deltaKernel n 4 v := by
  rw [delta_scale n a ha.le v hv,normFactor,← mul_assoc (6*_/_),
    div_mul_cancel₀ _ (pow_ne_zero n ha.ne')]

structure PoleValues (M b X d Y C : ℝ) (W : W4) : Prop where
  w0001 : (b-1)^3*(C*W 0 0 0 1) = pureLeft M b X
  w0011 : (b-1)^3*(C*W 0 0 1 1) = pureCenter M b X
  w0111 : (b-1)^3*(C*W 0 1 1 1) = pureRight M b X
  w0002 : (b*d-1)^3*(C*W 0 0 0 2) = pureLeft M (b*d) (X*Y)
  w0022 : (b*d-1)^3*(C*W 0 0 2 2) = pureCenter M (b*d) (X*Y)
  w0222 : (b*d-1)^3*(C*W 0 2 2 2) = pureRight M (b*d) (X*Y)
  w1112 : (d-1)^3*(C*W 1 1 1 2) = X^4*pureLeft M d Y
  w1122 : (d-1)^3*(C*W 1 1 2 2) = X^4*pureCenter M d Y
  w1222 : (d-1)^3*(C*W 1 2 2 2) = X^4*pureRight M d Y
  w0012 : (b-1)^2*(b*d-1)^2*(d-1)*b*(C*W 0 0 1 2) = mixedLeft M b X d Y
  w0112 : (b-1)^2*(b*d-1)*(d-1)^2*(C*W 0 1 1 2) = mixedCenter M b X d Y
  w0122 : (b-1)*(b*d-1)^2*(d-1)^2*(C*W 0 1 2 2) = mixedRight M b X d Y

theorem pole_values (n : ℕ) {a : V} (ha : 0 < a 0) {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (h₁ : a 1 = a 0*x^4) (h₂ : a 2 = a 0*(x*y)^4) :
    PoleValues ((n:ℝ)-1) (x^4) (x^n) (y^4) (y^n) (normFactor n (a 0)) (slots n a) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have h₃ : a 2 = a 1*y^4 := by rw [h₂,h₁,mul_pow,mul_assoc]
  have h₄ : 0 < a 1 := h₁ ▸ (by positivity : 0 < a 0*x^4)
  have p := pair_poles n hx' ha
  have q := pair_poles n (mul_pos hx' hy') ha
  have r := pair_poles n hy' h₄
  have hC : normFactor n (a 0) = (x^n)^4 * normFactor n (a 1) := by
    rw [normFactor,normFactor,h₁,mul_pow,pow_right_comm x 4 n]
    field_simp
  dsimp only at p q r
  simp only [mul_pow] at q
  have m := mixed_poles n hx hy
  dsimp only at m
  constructor
  · rw [slots,h₁]; exact p.1
  · rw [slots,h₁]; exact p.2.1
  · rw [slots,h₁]; exact p.2.2
  · rw [slots,h₂,mul_pow]; exact q.1
  · rw [slots,h₂,mul_pow]; exact q.2.1
  · rw [slots,h₂,mul_pow]; exact q.2.2
  · rw [slots,h₃,hC,← r.1]; ring
  · rw [slots,h₃,hC,← r.2.1]; ring
  · rw [slots,h₃,hC,← r.2.2]; ring
  · have h := common_scale n ha ![1,1,x^4,x^4*y^4] (by intro i; fin_cases i <;> simp <;> positivity)
    rw [show (fun i => a 0 * ![1,1,x^4,x^4*y^4] i) = ![a 0,a 0,a 1,a 2] by
      funext i; fin_cases i <;> simp [h₁,h₂,mul_pow]] at h
    rw [slots,h]; exact m.1
  · have h := common_scale n ha ![1,x^4,x^4,x^4*y^4] (by intro i; fin_cases i <;> simp <;> positivity)
    rw [show (fun i => a 0 * ![1,x^4,x^4,x^4*y^4] i) = ![a 0,a 1,a 1,a 2] by
      funext i; fin_cases i <;> simp [h₁,h₂,mul_pow]] at h
    rw [slots,h]; exact m.2.1
  · have h := common_scale n ha ![1,x^4,x^4*y^4,x^4*y^4] (by intro i; fin_cases i <;> simp <;> positivity)
    rw [show (fun i => a 0 * ![1,x^4,x^4*y^4,x^4*y^4] i) = ![a 0,a 1,a 2,a 2] by
      funext i; fin_cases i <;> simp [h₁,h₂,mul_pow]] at h
    rw [slots,h]; exact m.2.2
end
end RefinedBMV.Phase5R5
