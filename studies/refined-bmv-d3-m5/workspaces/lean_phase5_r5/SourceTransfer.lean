import Transfer311
import Transfer221
import Transfer212
import Transfer113_1_8_212
import Transfer113_1_014
import Transfer122_1_212
import Transfer122_3_2_032
import Transfer131_2_3_221
import Transfer131_6_041

namespace RefinedBMV.Phase5R5
open RefinedBMV.Phase5R5.Kronecker
noncomputable section
set_option maxHeartbeats 1800000

theorem source_identity_of_checks (n : ℕ)
    (h0 : identityOK row311 (formal formula311) = true)
    (h1 : identityOK row221 (formal formula221) = true)
    (h2 : identityOK row212 (formal formula212) = true)
    (h3 : identityOK row113_1_8_212 (formal formula113_1_8_212) = true)
    (h4 : identityOK row113_1_014 (formal formula113_1_014) = true)
    (h5 : identityOK row122_1_212 (formal formula122_1_212) = true)
    (h6 : identityOK row122_3_2_032 (formal formula122_3_2_032) = true)
    (h7 : identityOK row131_2_3_221 (formal formula131_2_3_221) = true)
    (h8 : identityOK row131_6_041 (formal formula131_6_041) = true)
    : SourceIdentity n := by
  intro a t u ha ht hu he hf
  let x := Real.exp t
  let y := Real.exp u
  let M := (n:ℝ)-1
  have hx : 1 < x := Real.one_lt_exp_iff.mpr ht
  have hy : 1 < y := Real.one_lt_exp_iff.mpr hu
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have h := pole_values n ha hx hy he hf
  have rs (i j k : ℕ) :
      normFactor n (a 0) ^ 4 * (x^4-1)^i * (x^4*y^4-1)^j * (y^4-1)^k =
        rowScale n (a 0) x y i j k := by
    rw [rowScale,mul_pow x y,normFactor]
  have sp : spectralPoint M t u = ⟨M,x^4,x^n,y^4,y^n⟩ := by
    unfold spectralPoint
    rw [show M+1 = (n:ℝ) from sub_add_cancel _ _, Real.exp_nat_mul,Real.exp_nat_mul]
  have hs : (x^4)^3*y^4 = scale t u := by
    change _ = x^12*y^4
    ring
  have hg : (x^4)^2*((x^n)^2*(x^4-1)*y^4) = scale t u * gain n x := by
    rw [← hs,gain]
    field_simp
  have hh : (x^4)^2*((x^n*y^n)^2*(x^4*y^4-1)) = scale t u * gain n (x*y) := by
    rw [← hs,gain,mul_pow x y 4,mul_pow x y n]
    field_simp
  have hk : (x^4)^2*((x^n*y^n)^2*(y^4-1)*x^4) = scale t u * ((x^n)^2 * gain n y) := by
    rw [← hs,gain]
    field_simp
  have hn : scale t u ≠ 0 := by unfold scale; positivity
  have e0 := identity_eval h0 M t u
  rw [sp, transfer311 h, rs, hs] at e0
  have e1 := identity_eval h1 M t u
  rw [sp, transfer221 h, rs, hs] at e1
  have e2 := identity_eval h2 M t u
  rw [sp, transfer212 h, rs, hs] at e2
  have e3 := identity_eval h3 M t u
  rw [sp, transfer113_1_8_212 h, rs, hg,hk] at e3
  have e4 := identity_eval h4 M t u
  rw [sp, transfer113_1_014 h, rs, hg,hk] at e4
  have e5 := identity_eval h5 M t u
  rw [sp, transfer122_1_212 h, rs, hg,hh] at e5
  have e6 := identity_eval h6 M t u
  rw [sp, transfer122_3_2_032 h, rs, hg,hh] at e6
  have e7 := identity_eval h7 M t u
  rw [sp, transfer131_2_3_221 h, rs, hg,hh] at e7
  have e8 := identity_eval h8 M t u
  rw [sp, transfer131_6_041 h, rs, hg,hh] at e8
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · apply mul_left_cancel₀ hn
    rw [e0]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e1]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e2]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e3]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e4]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e5]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e6]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e7]
    dsimp only [x,y,M]; ring
  · apply mul_left_cancel₀ hn
    rw [e8]
    dsimp only [x,y,M]; ring

end
end RefinedBMV.Phase5R5
