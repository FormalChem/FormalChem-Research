import AllNCubicCore
import BoundaryGap
import BoundaryUniformForm

set_option autoImplicit false

namespace RefinedBMV.AllNCubic
open Finset
open scoped BigOperators

noncomputable section

private def b (n : ℕ) (w : ℝ) := Real.exp (-w/n)

private def moment (n k : ℕ) (shift : ℝ) (weight : ℕ → ℝ) (w : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), weight i * (shift-(i:ℝ)/n)^k * Real.exp ((shift-(i:ℝ)/n)*w)

/-- Derivative of order k of the normalized composition sum on the zero-center face. -/
def boundaryU (n k : ℕ) (w : ℝ) := mass n * moment n k (1/2) (fun _ => 1) w

/-- Derivative of order k of the radicand after absorbing the denominator into the root. -/
def boundaryV (n k : ℕ) (w : ℝ) := mass n *
  (mass n * moment n k 1 (fun i => (i:ℝ)+1) w - (1/3:ℝ)^k * Real.exp (w/3))

def boundaryZ (n : ℕ) (w : ℝ) := 4 * boundaryU n 2 w

def boundaryP (n : ℕ) (w : ℝ) :=
  2 * boundaryV n 0 w * boundaryV n 2 w - boundaryV n 1 w ^ 2

def boundarySquare (n : ℕ) (w : ℝ) :=
  boundaryZ n w ^ 2 * boundaryV n 0 w ^ 3 - boundaryP n w ^ 2

private theorem exp_rate (a w : ℝ) :
    HasDerivAt (fun x => Real.exp (a*x)) (a * Real.exp (a*w)) w := by
  simpa [mul_comm] using (((hasDerivAt_id w).const_mul a).exp)

private theorem moment_deriv (n k : ℕ) (shift : ℝ) (weight : ℕ → ℝ) (w : ℝ) :
    HasDerivAt (moment n k shift weight) (moment n (k+1) shift weight w) w := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro i _
  convert (exp_rate (shift-(i:ℝ)/n) w).const_mul (weight i * (shift-(i:ℝ)/n)^k) using 1
  simp [pow_succ]
  ring

theorem boundaryU_deriv (n k : ℕ) (w : ℝ) :
    HasDerivAt (boundaryU n k) (boundaryU n (k+1) w) w :=
  (moment_deriv ..).const_mul _

theorem boundaryV_deriv (n k : ℕ) (w : ℝ) :
    HasDerivAt (boundaryV n k) (boundaryV n (k+1) w) w := by
  have he : HasDerivAt (fun x : ℝ => (1/3:ℝ)^k * Real.exp (x/3))
      ((1/3:ℝ)^(k+1) * Real.exp (w/3)) w := by
    convert (exp_rate (1/3) w).const_mul ((1/3:ℝ)^k) using 1 <;> simp [div_eq_mul_inv, pow_succ] <;> ring_nf
  exact (((moment_deriv n k 1 _ w).const_mul (mass n)).sub he).const_mul _

theorem boundaryZ_pos (n : ℕ) (w : ℝ) : 0 < boundaryZ n w := by
  unfold boundaryZ boundaryU moment
  apply mul_pos (by norm_num)
  apply mul_pos (mass_pos n)
  apply sum_pos'
  · intro i _
    positivity
  · exact ⟨0, by simp, by simp; positivity⟩

private theorem exp_shift (n i : ℕ) (a w : ℝ) :
    Real.exp ((a-(i:ℝ)/n)*w) = Real.exp (a*w) * b n w ^ i := by
  rw [b, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

private theorem moment_zero (n : ℕ) (a : ℝ) (weight : ℕ → ℝ) (w : ℝ) :
    moment n 0 a weight w = Real.exp (a*w) * ∑ i ∈ range (n+1), weight i * b n w ^ i := by
  unfold moment
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [exp_shift, pow_zero, mul_one]
  ring

private theorem zero_kernel (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    deltaKernel n 3 ![0,x,1] = mass n * ∑ i ∈ range (n+1), x^i := by
  rw [kernel_triangle]
  have hg k : (∑ i ∈ range (k+1), x^i * (0:ℝ)^(k-i)) = x^k := by
    rw [sum_eq_single k]
    · simp
    · intro i hi h
      simp only [mem_range] at hi
      simp [zero_pow (by omega : k-i ≠ 0)]
    · simp
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [hg, Real.zero_rpow (div_ne_zero hn' (by norm_num : (3:ℝ) ≠ 0))]

private theorem zero_diagonal (n : ℕ) (hn : 1 ≤ n) :
    deltaKernel n 3 ![(0:ℝ),0,1] = mass n := by
  rw [zero_kernel n hn]
  simp [zero_pow_eq, Finset.sum_ite_eq']

private theorem weighted_diagonal (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    boundaryV n 0 w = (Real.exp (w/2))^2 * mass n *
      deltaKernel n 3 ![b n w,b n w,1] := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : Real.exp (w/2)^2 = Real.exp w := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc : Real.exp w * ((b n w * b n w)^((n:ℝ)/3)) = Real.exp (w/3) := by
    unfold b
    rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [boundaryV, moment_zero, kernel_diagonal, he]
  simp only [mul_one, one_mul, one_pow, pow_zero]
  linear_combination (mass n) * hc

theorem boundaryV_pos (n : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    0 < boundaryV n 0 w := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb : b n w < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hw) hn')
  rw [weighted_diagonal n hn]
  exact mul_pos (mul_pos (sq_pos_of_pos (Real.exp_pos _)) (mass_pos n))
    (kernel_diagonal_pos n hn (Real.exp_pos _).le hb)

theorem zero_center_profile (n : ℕ) (hn : 1 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    upperF n 0 s t = boundaryU n 0 (logGap n s t) - Real.sqrt (boundaryV n 0 (logGap n s t)) := by
  have ht' := hs.trans ht
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let w := logGap n s t
  let x := b n w
  have hx : 0 < x := Real.exp_pos _
  have hlog : -w/(n:ℝ) = Real.log s - Real.log t := by dsimp [w,logGap]; field_simp; ring
  have hratio : x = s/t := by
    dsimp only [x,b]
    rw [hlog, Real.exp_sub, Real.exp_log hs, Real.exp_log ht']
  have hscale := upperF_scale n ht' (c := 0) (s := x) (t := 1) le_rfl hx.le zero_le_one
  rw [mul_zero, mul_one, show t*x = s by rw [hratio]; field_simp] at hscale
  have hden : x ^ ((n:ℝ)/2) = (Real.exp (w/2))⁻¹ := by
    dsimp only [x,b]
    rw [← Real.exp_mul, ← Real.exp_neg]
    congr 1
    field_simp
  change upperF n 0 s t = boundaryU n 0 w - Real.sqrt (boundaryV n 0 w)
  rw [hscale]
  change (deltaKernel n 3 ![0,x,1] - Real.sqrt (deltaKernel n 3 ![0,0,1] *
    deltaKernel n 3 ![x,x,1])) / (x*1)^((n:ℝ)/2) = _
  rw [zero_diagonal n hn, zero_kernel n hn, mul_one, hden, div_inv_eq_mul,
    weighted_diagonal n hn, mul_assoc, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le, boundaryU, moment_zero]
  simp only [one_mul]
  rw [show (1/2:ℝ)*w = w/2 by ring]
  dsimp only [x]
  ring

private def slope (n : ℕ) (w : ℝ) :=
  boundaryU n 1 w - boundaryV n 1 w / (2 * Real.sqrt (boundaryV n 0 w))

private theorem slope_deriv (n : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (slope n)
      (boundaryU n 2 w - boundaryP n w / (4 * Real.sqrt (boundaryV n 0 w)^3)) w := by
  have hv := boundaryV_pos n hn hw
  have hs := Real.sqrt_pos.mpr hv
  have h := (boundaryV_deriv n 1 w).div (((boundaryV_deriv n 0 w).sqrt hv.ne').const_mul 2)
    (mul_ne_zero (by norm_num) hs.ne')
  apply ((boundaryU_deriv n 1 w).sub h).congr_deriv
  dsimp [boundaryP]
  field_simp
  linear_combination -8 * boundaryV n 2 w * (Real.sq_sqrt hv.le)

/-- A nonnegative squared curvature certificate suffices on the whole zero-center face. -/
theorem mixedAt_zero_of_square (n : ℕ) (hn : 1 ≤ n)
    (cert : ∀ w, 0 < w → 0 ≤ boundarySquare n w) : mixedAt n 0 := by
  apply boundary_of_log_convex hn
    (fun w => boundaryU n 0 w - Real.sqrt (boundaryV n 0 w)) (slope n)
    (fun w => boundaryU n 2 w - boundaryP n w / (4* Real.sqrt (boundaryV n 0 w)^3))
  · intro s t hs ht
    exact zero_center_profile n hn hs ht
  · intro w hw
    exact (boundaryU_deriv n 0 w).sub ((boundaryV_deriv n 0 w).sqrt (boundaryV_pos n hn hw).ne')
  · exact fun _ hw => slope_deriv n hn hw
  · intro w hw
    have h := div_sqrt_cube_le (boundaryZ_pos n w).le (boundaryV_pos n hn hw) (cert w hw)
    unfold boundaryZ at h
    rw [div_mul_eq_div_div_swap]
    linarith

private def rootT (n : ℕ) (w : ℝ) := Real.exp (w/(3*n))

private theorem rootT_pow (n : ℕ) (hn : 1 ≤ n) (w : ℝ) (i : ℕ) (hi : i ≤ n) :
    rootT n w ^ (3*(n-i)) = Real.exp ((1-(i:ℝ)/n)*w) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [rootT, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_sub hi]
  congr 1
  push_cast
  field_simp

private theorem rootT_center (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    rootT n w ^ n = Real.exp (w/3) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [rootT, ← Real.exp_nat_mul]
  congr 1
  field_simp

private theorem jet_scale (n k : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    mass n ^ 2 * (boundaryJetExpr n k).value (rootT n w) = (3*(n:ℝ))^k * boundaryV n k w := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hmass : mass n * ((n+2).choose 2:ℝ) = 1 := by
    have hC : 0 < ((n+2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+2)
    unfold mass
    rw [card_compositions n 3 (by decide +kernel)]
    change (( (n+3-1).choose 2 : ℝ))⁻¹ * _ = _
    rw [show n+3-1 = n+2 by omega, inv_mul_cancel₀ hC.ne']
  have hsum :
      (∑ i ∈ range (n+1), ((i:ℝ)+1) * (3*((n-i:ℕ):ℝ))^k * rootT n w ^ (3*(n-i))) =
      (3*(n:ℝ))^k * moment n k 1 (fun i => (i:ℝ)+1) w := by
    unfold moment
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hle : i ≤ n := by simpa using hi
    rw [rootT_pow n hn w i hle, Nat.cast_sub hle]
    have he : 3*((n:ℝ)-i) = (3*(n:ℝ))*(1-(i:ℝ)/n) := by field_simp
    rw [he, mul_pow]
    ring
  have hp : (3*(n:ℝ))^k * (1/3:ℝ)^k = (n:ℝ)^k := by rw [← mul_pow]; congr 1; ring
  rw [boundaryJetExpr_value, hsum, rootT_center n hn, boundaryV]
  linear_combination -(mass n)*(n:ℝ)^k*Real.exp (w/3)*hmass +
    (mass n)*Real.exp (w/3)*hp

private theorem z_scale (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    mass n * (boundaryZExpr n).value (rootT n w) =
      (3*(n:ℝ))^2 * Real.exp (w/2) * boundaryZ n w := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let S := moment n 2 (1/2) (fun _ => 1) w
  rw [boundaryZExpr_value]
  change _ = (3*(n:ℝ))^2*Real.exp (w/2)*(4*(mass n * S))
  rw [show (3*(n:ℝ))^2*Real.exp (w/2)*(4*(mass n * S)) =
      mass n * ((4*(3*(n:ℝ))^2*Real.exp (w/2)) * S) by ring]
  dsimp only [S,moment]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [rootT_pow n hn w i (by simpa using hi)]
  have he : Real.exp ((1-(i:ℝ)/n)*w) =
      Real.exp (w/2) * Real.exp ((1/2-(i:ℝ)/n)*w) := by rw [← Real.exp_add]; congr 1; ring
  rw [he]
  field_simp
  ring

/-- An exact physical gap certificate, with a positive monomial multiplier, implies the
analytic squared curvature certificate, including every mass and root factor. -/
theorem boundarySquare_of_gap (n : ℕ) (hn : 1 ≤ n) (w : ℝ)
    (h : 0 ≤ (boundaryGapExpr n).value (rootT n w)) : 0 ≤ boundarySquare n w := by
  let T := rootT n w
  let M := mass n
  let a := 3*(n:ℝ)
  let E := Real.exp (w/2)
  have hm : M ≠ 0 := (mass_pos n).ne'
  have ha : 0 < a := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < n))
  have he : 0 < E := Real.exp_pos _
  have ht : 0 < T := Real.exp_pos _
  have hpow : T^(3*n) = E^2 := by
    rw [show 3*n = 3*(n-0) by simp, rootT_pow n hn w 0 (Nat.zero_le _)]
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hj (k : ℕ) : (boundaryJetExpr n k).value T = a^k * boundaryV n k w / M^2 :=
    (eq_div_iff (pow_ne_zero _ hm)).mpr ((mul_comm ..).trans (jet_scale n k hn w))
  have hz : (boundaryZExpr n).value T = a^2*E*boundaryZ n w / M :=
    (eq_div_iff hm).mpr ((mul_comm ..).trans (z_scale n hn w))
  change 0 ≤ (boundaryGapExpr n).value T at h
  simp only [boundaryGapExpr, GapExpr.value, Nat.cast_one, Nat.cast_ofNat, one_mul,
    pow_zero, mul_one, hj, hz, hpow, pow_one] at h
  have hpos := nonneg_of_mul_nonneg_right h (pow_pos ht _)
  have ident : (a^2*E*boundaryZ n w/M * (a^2*E*boundaryZ n w/M)) *
        ((boundaryV n 0 w/M^2 * (boundaryV n 0 w/M^2)) * (boundaryV n 0 w/M^2)) -
      E^2 * ((2*(boundaryV n 0 w/M^2 * (a^2*boundaryV n 2 w/M^2)) -
        a*boundaryV n 1 w/M^2*(a*boundaryV n 1 w/M^2))^2) =
      (a^4 * E^2 / M^8) * boundarySquare n w := by
    unfold boundarySquare boundaryP
    ring
  rw [sq (2 * _ - _)] at ident
  rw [ident] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by positivity)

theorem mixedAt_zero_of_gap_check (n fuel : ℕ) (hn : 1 ≤ n)
    (h : (boundaryGapExpr n).check fuel = true) : mixedAt n 0 := by
  apply mixedAt_zero_of_square n hn
  intro w hw
  have ht : 1 ≤ rootT n w := Real.one_le_exp (by positivity)
  apply boundarySquare_of_gap n hn
  simpa using GapExpr.check_sound _ _ h (sub_nonneg.mpr ht)

private abbrev eps (n : ℕ) := (n:ℝ)⁻¹

private theorem eps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < eps n :=
  inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))

private theorem uniform_geom (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    gapL (eps n) w = n*(1-b n w) ∧
    (boundaryBase (eps n)).val w = 1 - (b n w)^(n+1) := by
  constructor
  · simp [gapL,b,eps,div_eq_mul_inv,mul_comm]
  · dsimp [boundaryBase, Jet.const, Jet.sub, Jet.rate,b,eps]
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
    ring

private theorem uniform_diag (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    (boundaryH (eps n) (eps_pos hn)).val w = (1-b n w)^2 *
      ((∑ i ∈ range (n+1), ((i:ℝ)+1)*(b n w)^i) -
      (((n:ℝ)+1)*((n:ℝ)+2)/2)*Real.exp ((-2/3)*w)) := by
  have hg := uniform_geom n hn w
  have ht : Real.exp ((-1-eps n)*w) = (b n w)^(n+1) := by
    have hv := hg.2
    change 1-Real.exp ((-1-eps n)*w) = 1-(b n w)^(n+1) at hv
    linarith
  dsimp only [boundaryH, Jet.sub, Jet.add, Jet.smul, Jet.mul, Jet.rate, Jet.const, ellJet]
  rw [hg.1, ht, mul_sub ((1-b n w)^2), weighted_geometric]
  unfold eps
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

private def uJet (n : ℕ) : Jet :=
  ⟨boundaryU n 0, boundaryU n 1, boundaryU n 2,
    fun w _ => boundaryU_deriv n 0 w, fun w _ => boundaryU_deriv n 1 w⟩

private theorem uniform_geom_profile (n : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    (uJet n).val w =
      mass n*n * (prefactor (eps n) (eps_pos hn)).val w * (boundaryBase (eps n)).val w := by
  have hg := uniform_geom n hn w
  have hL := gapL_pos (eps_pos hn) hw
  dsimp only [uJet,boundaryU,prefactor]
  rw [moment_zero, hg.2, ← geom_sum_mul_neg]
  simp only [one_mul]
  rw [show (1/2:ℝ)*w = w/2 by ring]
  field_simp [hL.ne']
  rw [hg.1]
  ring

private theorem uniform_rad_profile (n : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    boundaryV n 0 w =
      (mass n*n * (prefactor (eps n) (eps_pos hn)).val w)^2 *
      (boundaryH (eps n) (eps_pos hn)).val w := by
  have hL := gapL_pos (eps_pos hn) hw
  have hg := uniform_geom n hn w
  have he : Real.exp (w/2)^2 = Real.exp w := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hec : Real.exp w * Real.exp ((-2/3)*w) = Real.exp (w/3) := by rw [← Real.exp_add]; congr 1; ring
  rw [boundaryV,moment_zero,uniform_diag n hn]
  dsimp only [prefactor]
  simp only [one_mul,pow_zero]
  rw [mul_pow,div_pow,he]
  rw [← hec]
  generalize hsum : (∑ i ∈ range (n+1), ((i:ℝ)+1)*b n w ^ i) = S
  generalize hcE : Real.exp ((-2/3)*w) = X
  generalize hE : Real.exp w = E
  have hMass := mass_formula n
  generalize hM : mass n = M at *
  have hMass' : M*(M*(E*S)-E*X) = M^2*E*(S-((n:ℝ)+1)*((n:ℝ)+2)/2*X) := by
    linear_combination M*E*X*hMass
  rw [hMass']
  have hcancel : ((n:ℝ)^2*(1-b n w)^2)/(gapL (eps n) w)^2 = 1 := by
    rw [← mul_pow, ← hg.1, div_self (pow_ne_zero _ hL.ne')]
  linear_combination -(M^2*E*(S-((n:ℝ)+1)*((n:ℝ)+2)/2*X))*hcancel

private theorem uniform_h_pos (n : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    0 < (boundaryH (eps n) (eps_pos hn)).val w := by
  have hv := boundaryV_pos n hn hw
  rw [uniform_rad_profile n hn hw] at hv
  exact pos_of_mul_pos_right hv (sq_nonneg _)

theorem zero_center_of_uniform_square (n : ℕ) (hn : 1 ≤ n)
    (hc : ∀ w, 0 < w → 0 ≤ uniformBoundarySquare (eps n) (eps_pos hn) w) : mixedAt n 0 := by
  let e := eps n
  have he : 0 < e := eps_pos hn
  let k : ℝ := mass n*n
  have hk : 0 < k := mul_pos (mass_pos n) (by exact_mod_cast (by omega : 0 < n))
  let pref := prefactor e he
  let J := pref.mul (boundaryBase e)
  have hh : ∀ w, 0 < w → 0 < (boundaryH e he).val w := fun _ hw => uniform_h_pos n hn hw
  let R := pref.mul ((boundaryH e he).sqrt hh)
  let f := (J.sub R).smul k
  have hJ : ∀ w, 0 < w → (uJet n).val w = (J.smul k).val w := by
    intro w hw
    simpa [J,k,Jet.smul,Jet.mul,mul_assoc] using uniform_geom_profile n hn hw
  have hp w (hw : 0 < w) : 0 < pref.val w := div_pos (Real.exp_pos _) (gapL_pos he hw)
  apply boundary_of_log_convex hn f.val f.d f.dd
  · intro s t hs ht
    let w := logGap n s t
    have hw : 0 < w := logGap_pos hn hs ht
    rw [zero_center_profile n hn hs ht]
    change (uJet n).val w - Real.sqrt (boundaryV n 0 w) = _
    rw [hJ w hw, uniform_rad_profile n hn hw,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_pos hk (hp w hw)).le]
    dsimp only [f,J,R,Jet.smul,Jet.sub,Jet.mul,Jet.sqrt,pref,k,e]
    ring
  · exact f.hd
  · exact f.hdd
  · intro w hw
    have hjet := Jet.dd_eq hJ w hw
    change boundaryU n 2 w = k*J.dd w at hjet
    have hu : 0 < boundaryU n 2 w := pos_of_mul_pos_right (boundaryZ_pos n w) (by norm_num : (0:ℝ) ≤ 4)
    have hj : 0 < J.dd w := pos_of_mul_pos_right (hjet ▸ hu) hk.le
    have hZ := uniformZ_eq e he hw
    change J.dd w = _ at hZ
    have hfac : 0 < Real.exp (w/2) / gapL e w^3 := div_pos (Real.exp_pos _) (pow_pos (gapL_pos he hw) _)
    have hz : 0 < uniformZ e w := pos_of_mul_pos_right (hZ ▸ hj) hfac.le
    have hle := div_sqrt_cube_le hz.le (hh w hw) (hc w hw)
    change 0 ≤ k*(J.dd w - R.dd w)
    rw [hZ, show R.dd w = _ from uniformP_eq e he hh hw]
    exact mul_nonneg hk.le (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle hfac.le))

end
end RefinedBMV.AllNCubic
