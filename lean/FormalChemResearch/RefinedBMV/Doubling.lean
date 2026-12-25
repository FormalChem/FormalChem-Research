module

public import FormalChemResearch.RefinedBMV.TraceYoung
public import FormalChemResearch.RefinedBMV.ALT

public section
namespace FormalChemResearch.RefinedBMV
open Matrix NormedSpace Strip
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius ComplexConjugate
variable {d : ℕ} {H K L : Mat d}

private theorem four_psd (h : H.IsHermitian) : (flow H 4).PosSemidef := by
  have e : (flow H 2)ᴴ * flow H 2 = flow H 4 := by
    rw [flow_star h,map_ofNat,← flow_add]
    norm_num
  rw [← e]
  exact posSemidef_conjTranspose_mul_self _

private theorem edge_bound (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (r : ℕ) {z : ℂ} (hz : z.re = 2) :
    (r+1:ℝ)*‖path H K L (2*(r+1)) z‖^2 ≤
      ((flow H 4 * flow K 4)^(r+1)).trace.re + r*(flow L 4 ^ (r+1)).trace.re := by
  have e : z + conj z = 4 := by apply Complex.ext <;> simp [hz] ; norm_num
  have p := (four_psd hH).conjTranspose_mul_mul_same (flow K z)
  rw [flow_star hK] at p
  have t := trace_young p (four_psd hL) r
  rw [Matrix.mul_assoc (flow K (conj z)) (flow H 4) (flow K z),
    trace_mul_pow_comm (flow K (conj z)), Matrix.mul_assoc (flow H 4) (flow K z),
    ← flow_add,e] at t
  rw [path_energy hH hK hL,hz,
    show 2*((2:ℝ):ℂ) = 4 by norm_num,
    show 2*((↑(2*(r+1):ℕ):ℂ)-((2:ℝ):ℂ)) = (r:ℂ)*4 by push_cast; ring,flow_pow]
  simpa only [Matrix.mul_assoc] using t

theorem dyadic_strip (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (r : ℕ) (h : flow L 2 = exp K * flow H 2 * exp K) :
    (flow L 2 ^ (2*(r+1))).trace.re ≤ ((flow H 4 * flow K 4)^(r+1)).trace.re := by
  let m := 2*(r+1)
  let a := ‖path H K L m 1‖
  let b := (((flow H 4 * flow K 4)^(r+1)).trace.re + r*a^2)/(r+1:ℝ)
  have ha : a^2 = (flow L 2 ^ m).trace.re := middle_energy hH hK hL m h
  have hd : (flow L 4 ^ (r+1)).trace.re = a^2 := by
    rw [ha,show flow L 4 = flow L 2 ^ 2 by rw [sq,← flow_add]; norm_num,← pow_mul]
  have hb (z : ℂ) (hz : z.re = 2) : ‖path H K L m z‖^2 ≤ b := by
    apply (le_div_iff₀' (by positivity : 0 < (r+1:ℝ))).mpr
    rw [← hd]
    exact edge_bound hH hK hL r hz
  have h0 : 0 ≤ b := (sq_nonneg _).trans (hb 2 (by norm_num))
  have bound : a ≤ Real.sqrt b := by
    apply interpolation hH hK hL m (show (1:ℝ) ≤ 2 by norm_num) _ _ rfl (Real.sqrt_nonneg _)
    · intro z hz
      apply le_of_sq_le_sq _ (show 0 ≤ a from norm_nonneg _)
      rw [left_energy hH hK hL m hz,ha]
    · intro z hz
      exact Real.le_sqrt_of_sq_le (hb z hz)
  have hsq := (Real.le_sqrt (show 0 ≤ a from norm_nonneg _) h0).mp bound
  rw [← ha]
  linarith only [(le_div_iff₀ (show 0 < (r+1:ℝ) by positivity)).mp hsq]

theorem trace_double {A B : Mat d} (ha : A.PosSemidef) (hb : B.PosSemidef) (r : ℕ) :
    ((A*B)^(2*r)).trace.re ≤ ((A^2*B^2)^r).trace.re := by
  cases r with
  | zero => simp
  | succ r =>
    refine psd_extension (f := fun A B => ((A*B)^(2*(r+1))).trace.re)
      (g := fun A B => ((A^2*B^2)^(r+1)).trace.re)
      (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ ha hb
    intro X Y hx hy
    obtain ⟨H,hH,eH⟩ := positive_half_log hx
    obtain ⟨K,hK,eK⟩ := positive_half_log hy
    have e : exp K * exp K = Y := by rw [← flow_one,← flow_add]; norm_num; exact eK
    have hp : (exp K).PosDef := by
      have h : (exp K).PosSemidef := by
        rw [← flow_one,show (1:ℂ) = 1/2+1/2 by norm_num,flow_add]
        have ht := posSemidef_conjTranspose_mul_self (flow K (1/2))
        rw [flow_star hK] at ht
        simpa [map_ofNat] using ht
      exact h.posDef_iff_isUnit.mpr (Matrix.isUnit_exp K)
    obtain ⟨L,hL,eL⟩ := positive_half_log (positive_sandwich hp hx)
    have t := dyadic_strip hH hK hL r (by rw [eL,eH])
    have four (M : Mat d) : flow M 4 = flow M 2 ^ 2 := by rw [sq,← flow_add]; norm_num
    rw [eL,Matrix.mul_assoc,trace_mul_pow_comm (exp K),Matrix.mul_assoc,e,four H,four K,eH,eK] at t
    exact t

end FormalChemResearch.RefinedBMV
