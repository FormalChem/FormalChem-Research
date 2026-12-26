module

public import FormalChemResearch.RefinedBMV.Marked
public import FormalChemResearch.RefinedBMV.ALT

public section
namespace FormalChemResearch.RefinedBMV.Strip
open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius ComplexOrder ComplexConjugate
variable {d : ℕ} {H K L : Mat d}

theorem trace_square_le (X : Mat d) : (X*X).trace.re ≤ (Xᴴ*X).trace.re := by
  have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X-Xᴴ)).trace_nonneg).1
  rw [conjTranspose_sub,conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,trace_mul_comm X Xᴴ,← conjTranspose_mul,trace_conjTranspose] at h
  simp only [Complex.sub_re,Complex.star_def,Complex.conj_re] at h
  linarith

theorem trace_twice {X Y : Mat d} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    2*(X*Y).trace.re ≤ (X*X).trace.re + (Y*Y).trace.re := by
  have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg).1
  rw [conjTranspose_sub,hx.eq,hy.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,trace_mul_comm X Y] at h
  simp only [Complex.sub_re] at h
  rw [trace_mul_comm X Y]
  linarith

theorem half_energy (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) {z : ℂ} (hz : z.re = m/2) :
    2*‖path H K L m z‖^2 ≤
      ((flow H m * flow K m)^2).trace.re + (flow L 2 ^ m).trace.re := by
  have h (P : Mat d) (hp : P.IsHermitian) : (flow P m).IsHermitian := by
    rw [IsHermitian,flow_star hp,map_natCast]
  have e : z+conj z = m := by
    apply Complex.ext <;> simp [hz]
  rw [path_energy hH hK hL,hz,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast,
    show (2:ℂ)*(m/2)=m by ring,show 2*((m:ℂ)-m/2)=m by ring]
  have hx : (flow K (conj z) * flow H m * flow K z).IsHermitian := by
    rw [← flow_star hK]
    exact isHermitian_conjTranspose_mul_mul _ (h H hH)
  apply (trace_twice hx (h L hL)).trans_eq
  rw [sq,← flow_add,show (m:ℂ)+m=m*2 by ring,flow_pow]
  congr 2
  rw [Matrix.mul_assoc (flow K (conj z)),Matrix.mul_assoc (flow K (conj z)),
    trace_mul_comm (flow K (conj z))]
  simp only [Matrix.mul_assoc,← flow_add,e]
  rw [← Matrix.mul_assoc (flow K z),← flow_add,e]

theorem balance (hH : H.IsHermitian) {P : Mat d} (hp : P.IsHermitian)
    (k l : ℕ) :
    ((flow H (k+l:ℕ) * P)^2).trace.re ≤ (P*(flow H 2)^k*P*(flow H 2)^l).trace.re := by
  have h := trace_square_le (flow H k * P * flow H l)
  rw [conjTranspose_mul,conjTranspose_mul,flow_star hH,flow_star hH,map_natCast,map_natCast,hp.eq] at h
  rw [sq,Nat.cast_add,← flow_pow,← flow_pow]
  convert h using 2
  · rw [Matrix.mul_assoc (flow H k) P,Matrix.mul_assoc (flow H k),trace_mul_comm (flow H k)]
    simp only [Matrix.mul_assoc,← flow_add,add_comm (l:ℂ) (k:ℂ)]
    rw [← Matrix.mul_assoc (flow H l),← flow_add,add_comm (l:ℂ),trace_mul_comm (flow H ((k:ℂ)+l))]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc (flow H l),trace_mul_comm (flow H l)]
    simp only [Matrix.mul_assoc,← flow_add]
    rw [← Matrix.mul_assoc (flow H k),← flow_add]
    ring_nf

theorem half_strip (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) (hm : 2 ≤ m) (h : flow L 2 = exp K * flow H 2 * exp K) :
    (flow L 2 ^ m).trace.re ≤ ((flow H m * flow K m)^2).trace.re := by
  let a := ‖path H K L m 1‖
  let b := ((flow H m * flow K m)^2).trace.re
  have e : a^2 = (flow L 2 ^ m).trace.re := middle_energy hH hK hL m h
  have hp : 1 ≤ (m:ℝ)/2 := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hr (z : ℂ) (hz : z.re = m/2) : ‖path H K L m z‖^2 ≤ (b+a^2)/2 := by
    rw [e]
    unfold b
    linarith [half_energy hH hK hL m hz]
  have hn := (sq_nonneg _).trans (hr ((m:ℝ)/2) (by simp))
  have p : a ≤ Real.sqrt ((b+a^2)/2) := by
    apply interpolation hH hK hL m hp _ _ rfl (Real.sqrt_nonneg _)
    · intro z hz
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [left_energy hH hK hL m hz,e]
    · intro z hz
      exact Real.le_sqrt_of_sq_le (hr z hz)
  have q := pow_le_pow_left₀ (show 0 ≤ a from norm_nonneg _) p 2
  rw [Real.sq_sqrt hn] at q
  change _ ≤ b
  linarith

end FormalChemResearch.RefinedBMV.Strip

namespace FormalChemResearch.RefinedBMV
open Matrix NormedSpace Strip Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {d k l : ℕ} {P B : Mat d}

theorem trace_two_blocks (hp : P.PosSemidef) (hb : B.PosSemidef) (hm : 2 ≤ k+l) :
    ((P*B*P)^(k+l)).trace.re ≤ (P^(k+l)*B^k*P^(k+l)*B^l).trace.re := by
  apply psd_extension (f := fun P B => ((P*B*P)^(k+l)).trace.re)
    (g := fun P B => (P^(k+l)*B^k*P^(k+l)*B^l).trace.re) _ _ _ hp hb
  · unfold Function.uncurry
    fun_prop
  · unfold Function.uncurry
    fun_prop
  intro X Y hx hy
  obtain ⟨H,hH,eH⟩ := positive_half_log hy
  obtain ⟨K,hK,eK⟩ := positive_log hx
  obtain ⟨L,hL,eL⟩ := positive_half_log (positive_sandwich hx hy)
  have e : flow K (k+l:ℕ) = X^(k+l) := by simpa [eK] using flow_pow K 1 (k+l)
  have h := half_strip hH hK hL _ hm (by rw [eK,eH,eL])
  rw [eL,e] at h
  exact h.trans (by simpa only [eH] using balance hH (hx.isHermitian.pow (k+l)) k l)

theorem wordSum_one (B A : Mat d) (m : ℕ) :
    wordSum B A m 1 = ∑ i ∈ range (m+1), B^i*A*B^(m-i) := by
  induction m with
  | zero => simp [wordSum]
  | succ m ih =>
    rw [wordSum,wordSum,ih,Finset.mul_sum]
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    simp only [Matrix.mul_assoc]

theorem refinedBMV_E2m_psd (d m : ℕ) (hm : 2 ≤ m) : ConjectureE d 2 m := by
  intro A B ha hb
  let P := A^(1/(m:ℝ))
  have hp : P.PosSemidef := CFC.rpow_nonneg.posSemidef
  have he : A^((↑(2:ℕ):ℝ)/m) = P*P := by
    rw [← sq,← CFC.rpow_natCast _ 2]
    unfold P
    rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity) ha.nonneg]
    congr 1
    ring
  rw [he,Matrix.mul_assoc,trace_mul_pow_comm P,average_swap,average_marked,wordSum_one,
    Finset.sum_mul,trace_sum,Complex.re_sum,Nat.choose_one_right]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,← nsmul_eq_mul,← card_range (m+1),← sum_const,card_range]
  refine sum_le_sum fun i hi => ?_
  have h : i+(m-i)=m := Nat.add_sub_of_le (by simpa using mem_range.mp hi)
  have hl := trace_two_blocks (k := i) (l := m-i) hp hb (by omega)
  rw [h,show P^m=A from root_power ha (by omega)] at hl
  rw [trace_mul_comm]
  simpa only [Matrix.mul_assoc] using hl

end FormalChemResearch.RefinedBMV
