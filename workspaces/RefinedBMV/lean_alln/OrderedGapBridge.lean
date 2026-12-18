import AllNCubicCore

set_option autoImplicit false
namespace RefinedBMV.AllNCubic
open Finset MvPolynomial
open scoped BigOperators Topology

noncomputable section

abbrev CubicPoly := MvPolynomial (Fin 3) ℤ
abbrev atRoot (C S T : ℝ) := eval₂Hom (Int.castRingHom ℝ) ![C,S,T]
def E (j : Fin 3) (p : CubicPoly) := X j * pderiv j p

private theorem eval_flow (p : CubicPoly) (j : Fin 3) (v : ℝ → Fin 3 → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun u => v u i) (if i = j then v x i else 0) x) :
    HasDerivAt (fun u => eval₂Hom (Int.castRingHom ℝ) (v u) p)
      (eval₂Hom (Int.castRingHom ℝ) (v x) (E j p)) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [E, pderiv_C] using hasDerivAt_const x (c:ℝ)
  | add a b ha hb => simpa [E, mul_add,Pi.add_def] using ha.add hb
  | mul_X p i h =>
    have hh := h.mul (hd i)
    by_cases hij : i = j
    · subst i
      simpa [E,pderiv_mul,mul_add,mul_assoc,mul_comm,mul_left_comm,add_comm,Pi.mul_def] using hh
    · simpa [E,pderiv_mul,pderiv_X_of_ne hij,hij,mul_assoc,mul_left_comm,mul_comm,Pi.mul_def] using hh

private def logEval (p : CubicPoly) (C x y : ℝ) := atRoot C (Real.exp x) (Real.exp y) p

private theorem eval_s (p : CubicPoly) (C x y : ℝ) :
    HasDerivAt (fun z => logEval p C z y) (logEval (E 1 p) C x y) x := by
  apply eval_flow (v := fun z => ![C,Real.exp z,Real.exp y])
  intro i; fin_cases i <;> simp <;> first | exact Real.hasDerivAt_exp _ | exact hasDerivAt_const _ _

private theorem eval_t (p : CubicPoly) (C x y : ℝ) :
    HasDerivAt (logEval p C x) (logEval (E 2 p) C x y) y := by
  apply eval_flow (v := fun z => ![C,Real.exp x,Real.exp z])
  intro i; fin_cases i <;> simp <;> first | exact Real.hasDerivAt_exp _ | exact hasDerivAt_const _ _

/-- Homogeneous integer kernel with the composition average denominator removed. -/
def kernelPoly (n r : ℕ) (v : Fin 3 → CubicPoly) : CubicPoly :=
  (∑ e ∈ compositions n 3, ∏ j, (v j)^(r*e j)) -
    ((compositions n 3).card : CubicPoly) * (∏ j, v j)^(r*n/3)

def Dpoly (n r : ℕ) := kernelPoly n r ![X 0,X 1,X 2]
def Qpoly (n r : ℕ) := kernelPoly n r ![X 0,X 0,X 2] * kernelPoly n r ![X 1,X 1,X 2]

def Zpoly (m : ℕ) (d : CubicPoly) :=
  -(4*E 2 (E 1 d)) + 2*m*(E 1 d+E 2 d) - (m:CubicPoly)^2*d

def Ppoly (m : ℕ) (q : CubicPoly) :=
  E 1 q * E 2 q - 2*q*E 2 (E 1 q) + m*q*(E 1 q+E 2 q) - (m:CubicPoly)^2*q^2

private def weight (m : ℕ) (x y : ℝ) := Real.exp (-((m:ℝ)/2)*(x+y))
private def rawF (m : ℕ) (d q : CubicPoly) (C x y : ℝ) :=
  weight m x y * (logEval d C x y - Real.sqrt (logEval q C x y))

private def rawS (m : ℕ) (d q : CubicPoly) (C x y : ℝ) :=
  weight m x y * (logEval (E 1 d) C x y - logEval (E 1 q) C x y/(2*Real.sqrt (logEval q C x y)) -
    (m:ℝ)/2*(logEval d C x y - Real.sqrt (logEval q C x y)))

private theorem weight_deriv_s (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun u => weight m u y) (-(m:ℝ)/2*weight m x y) x := by
  simpa [weight,mul_comm,neg_div] using ((((hasDerivAt_id x).add_const y).const_mul (-((m:ℝ)/2))).exp)

private theorem weight_deriv_t (m : ℕ) (x y : ℝ) :
    HasDerivAt (weight m x) (-(m:ℝ)/2*weight m x y) y := by
  unfold weight
  simpa [mul_comm,neg_div] using ((((hasDerivAt_id y).const_add x).const_mul (-((m:ℝ)/2))).exp)

private theorem rawF_deriv_s (m : ℕ) (d q : CubicPoly) (C x y : ℝ) (hq : 0 < logEval q C x y) :
    HasDerivAt (fun z => rawF m d q C z y) (rawS m d q C x y) x := by
  apply ((weight_deriv_s m x y).mul ((eval_s d C x y).sub ((eval_s q C x y).sqrt hq.ne'))).congr_deriv
  dsimp [rawS]
  ring

private theorem rawS_deriv_t (m : ℕ) (d q : CubicPoly) (C x y : ℝ) (hq : 0 < logEval q C x y) :
    HasDerivAt (rawS m d q C x) (weight m x y / 4 *
      (-logEval (Zpoly m d) C x y + logEval (Ppoly m q) C x y / (Real.sqrt (logEval q C x y))^3)) y := by
  have hs := (eval_t q C x y).sqrt hq.ne'
  have hx := (eval_t (E 1 q) C x y).div (hs.const_mul 2) (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hq).ne')
  have h := (weight_deriv_t m x y).mul (((eval_t (E 1 d) C x y).sub hx).sub
    (((eval_t d C x y).sub hs).const_mul ((m:ℝ)/2)))
  apply h.congr_deriv
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  simp only [logEval,Zpoly,Ppoly,map_add,map_neg,map_sub,map_mul,map_pow,map_ofNat,map_natCast]
  generalize hq' : atRoot C (Real.exp x) (Real.exp y) q = Q at *
  have hQ : 0 < Q := by simpa only [logEval,hq'] using hq
  have hsQ := Real.sqrt_pos.2 hQ
  have he := Real.sq_sqrt hQ.le
  generalize hs' : Real.sqrt Q = S at *
  rw [← he]
  field_simp
  ring

private theorem at_kernelPoly (n r : ℕ) (hr : 0 < r) (hdiv : 3 ∣ r*n)
    (v : Fin 3 → CubicPoly) (C S T : ℝ) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ i, atRoot C S T (v i) = (a i)^((r:ℝ)⁻¹)) :
    deltaKernel n 3 a = mass n * atRoot C S T (kernelPoly n r v) := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hN : ((compositions n 3).card : ℝ) ≠ 0 := (inv_pos.mp (mass_pos n)).ne'
  have hterm (i : Fin 3) (k : ℕ) : ((a i)^((r:ℝ)⁻¹))^(r*k) = a i^k := by
    rw [← Real.rpow_mul_natCast (ha i),Nat.cast_mul,inv_mul_cancel_left₀ hr',Real.rpow_natCast]
  have hc : ((∏ i, (a i) ^ ((r:ℝ)⁻¹)) ^ (r*n/3)) = (∏ i, a i)^((n:ℝ)/3) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => ha i), ← Real.rpow_mul_natCast (prod_nonneg fun i _ => ha i)]
    congr 1
    rw [Nat.cast_div hdiv (by norm_num : (3:ℝ) ≠ 0),Nat.cast_mul]
    field_simp
    norm_num
  simp only [kernelPoly,map_sub,map_sum,map_prod,map_pow,map_mul,map_natCast,hv,hterm,hc,
    deltaKernel,kappaKernel,mass]
  norm_num only [Nat.cast_ofNat]
  field_simp

private def root (r : ℕ) (x : ℝ) := x^((r:ℝ)⁻¹)
private def logRoot (r : ℕ) (x : ℝ) := Real.log x/(r:ℝ)

private theorem exp_logRoot (r : ℕ) {s : ℝ} (hs : 0 < s) :
    Real.exp (logRoot r s) = root r s := by simp [logRoot,root,Real.rpow_def_of_pos hs,div_eq_mul_inv]

private theorem logRoot_deriv (r : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logRoot r) (s⁻¹/(r:ℝ)) s := (Real.hasDerivAt_log hs.ne').div_const r

private theorem root_values (n r : ℕ) (hn : 1 ≤ n) (hr : 0 < r) (hdiv : 3 ∣ r*n)
    {c s t : ℝ} (hc : 0 ≤ c) (hs : c < s) (ht : s < t) :
    let x := logRoot r s
    let y := logRoot r t
    let C := root r c
    upperF n c s t = mass n * rawF (r*n) (Dpoly n r) (Qpoly n r) C x y ∧
      0 < logEval (Qpoly n r) C x y := by
  have hsp := hc.trans_lt hs
  have htp := hsp.trans ht
  let C := root r c
  let S := root r s
  let T := root r t
  let f := atRoot C S T
  have hd := at_kernelPoly n r hr hdiv ![X 0,X 1,X 2] C S T ![c,s,t]
    (by intro i; fin_cases i <;> first | exact hc | exact hsp.le | exact htp.le)
    (by intro i; fin_cases i <;> simp [C,S,T,root])
  have ha := at_kernelPoly n r hr hdiv ![X 0,X 0,X 2] C S T ![c,c,t]
    (by intro i; fin_cases i <;> first | exact hc | exact htp.le)
    (by intro i; fin_cases i <;> simp [C,S,T,root])
  have hb := at_kernelPoly n r hr hdiv ![X 1,X 1,X 2] C S T ![s,s,t]
    (by intro i; fin_cases i <;> first | exact hsp.le | exact htp.le)
    (by intro i; fin_cases i <;> simp [C,S,T,root])
  have hq : deltaKernel n 3 ![c,c,t] * deltaKernel n 3 ![s,s,t] =
      mass n ^ 2 * f (Qpoly n r) := by rw [ha,hb,Qpoly,map_mul]; ring
  have hw : weight (r*n) (logRoot r s) (logRoot r t) = ((s*t)^((n:ℝ)/2))⁻¹ := by
    unfold weight logRoot
    rw [Real.rpow_def_of_pos (mul_pos hsp htp), ← Real.exp_neg, Real.log_mul hsp.ne' htp.ne']
    congr 1
    push_cast
    field_simp [show (r:ℝ) ≠ 0 by exact_mod_cast hr.ne']
  dsimp only
  simp only [rawF,logEval,exp_logRoot r hsp,exp_logRoot r htp,hw]
  constructor
  · change (deltaKernel n 3 ![c,s,t] - Real.sqrt (deltaKernel n 3 ![c,c,t]*deltaKernel n 3 ![s,s,t])) /
        (s*t)^((n:ℝ)/2) = _
    rw [hd,hq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mass_pos n).le]
    dsimp only [Dpoly,f,C,S,T]
    ring
  · have hp := mul_pos (kernel_diagonal_pos n hn hc (hs.trans ht)) (kernel_diagonal_pos n hn hsp.le ht)
    rw [hq] at hp
    exact pos_of_mul_pos_right hp (sq_nonneg _)

private theorem mixed_of_root_square (n r : ℕ) (hn : 1 ≤ n) (hr : 0 < r) (hdiv : 3 ∣ r*n)
    (hsign : ∀ C S T : ℝ, 0 ≤ C → C < S → S < T →
      0 ≤ atRoot C S T (Zpoly (r*n) (Dpoly n r)) ∧
      0 ≤ atRoot C S T ((Zpoly (r*n) (Dpoly n r))^2*(Qpoly n r)^3 -
                         (Ppoly (r*n) (Qpoly n r))^2)) : MixedDerivNonpos n := by
  intro c hc
  let C := root r c
  let D := Dpoly n r
  let Q := Qpoly n r
  let m := r*n
  let h := logRoot r
  let slope (s t : ℝ) := mass n * (s⁻¹/(r:ℝ)) * rawS m D Q C (h s) (h t)
  refine ⟨slope, ?_⟩
  intro s t hs ht
  have hsp := hc.trans_lt hs
  have htp := hsp.trans ht
  have hv := root_values n r hn hr hdiv hc hs ht
  have hq : 0 < logEval Q C (h s) (h t) := hv.2
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq (f := fun u => mass n * rawF m D Q C (h u) (h t))
    · have hx := ((rawF_deriv_s m D Q C (h s) (h t) hq).comp s (logRoot_deriv r hsp)).const_mul (mass n)
      apply hx.congr_deriv
      dsimp [slope]
      ring
    · filter_upwards [lt_mem_nhds hs,gt_mem_nhds ht] with u hu hut
      exact (root_values n r hn hr hdiv hc hu hut).1
  · have htder := ((rawS_deriv_t m D Q C (h s) (h t) hq).comp t (logRoot_deriv r htp)).const_mul
        (mass n * (s⁻¹/(r:ℝ)))
    refine ⟨_,htder,?_⟩
    have hp : 0 < ((r:ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast hr)
    obtain ⟨hz,hcert⟩ := hsign C (root r s) (root r t) (Real.rpow_nonneg hc _)
      (Real.rpow_lt_rpow hc hs hp) (Real.rpow_lt_rpow hsp.le ht hp)
    simp only [map_sub,map_mul,map_pow] at hcert
    have hzr : 0 ≤ logEval (Zpoly m D) C (h s) (h t) := by
      simpa [logEval,h,exp_logRoot r hsp,exp_logRoot r htp] using hz
    have hc' : 0 ≤ (logEval (Zpoly m D) C (h s) (h t))^2 * (logEval Q C (h s) (h t))^3 -
        (logEval (Ppoly m Q) C (h s) (h t))^2 := by
      simpa [logEval,h,exp_logRoot r hsp,exp_logRoot r htp] using hcert
    have hle := div_sqrt_cube_le hzr hq hc'
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mass_pos n).le (by positivity))
    apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (by norm_num))
    linarith

def toGaps (p : CubicPoly) := eval₂Hom (MvPolynomial.C : ℤ →+* CubicPoly)
  ![X 0, X 0 + X 1, X 0 + X 1 + X 2] p

private theorem eval_gaps (p : CubicPoly) (C u v : ℝ) :
    atRoot C u v (toGaps p) = atRoot C (C+u) (C+u+v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [toGaps]
  | add p q hp hq => simpa only [toGaps,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp =>
    simp only [toGaps,map_mul,eval₂Hom_X'] at *
    rw [hp]
    fin_cases j <;> simp

private theorem pos_coeff_eval (p : CubicPoly) (h : ∀ k ∈ p.support, 0 ≤ p.coeff k)
    {C u v : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ atRoot C u v p := by
  rw [show atRoot C u v p = _ from eval₂_eq' (Int.castRingHom ℝ) ![C,u,v] p]
  apply sum_nonneg
  intro k hk
  apply mul_nonneg (by change (0:ℝ) ≤ (p.coeff k : ℝ); exact_mod_cast h k hk)
  exact prod_nonneg fun i _ => pow_nonneg (by fin_cases i <;> assumption) _

/-- The gap certificate is homogeneous before the substitution. Both factors use the
positive physical gaps also at C = 0. There is no hypothesis on the sign of P0. -/
theorem mixedDeriv_of_gap_coefficients (n r : ℕ) (hn : 1 ≤ n) (hr : 0 < r) (hdiv : 3 ∣ r*n)
    (q₀ p₀ : CubicPoly)
    (hq : Qpoly n r = ((X 2-X 0)*(X 2-X 1))^2*q₀)
    (hp : Ppoly (r*n) (Qpoly n r) = ((X 2-X 0)*(X 2-X 1))^3*p₀)
    (hz : ∀ k ∈ (toGaps (Zpoly (r*n) (Dpoly n r))).support,
       0 ≤ (toGaps (Zpoly (r*n) (Dpoly n r))).coeff k)
    (hc : let p := toGaps ((Zpoly (r*n) (Dpoly n r))^2*q₀^3-p₀^2)
          ∀ k ∈ p.support, 0 ≤ p.coeff k) : MixedDerivNonpos n := by
  apply mixed_of_root_square n r hn hr hdiv
  intro C S T ha hs ht
  have go (p : CubicPoly) (hh : ∀ k ∈ (toGaps p).support, 0 ≤ (toGaps p).coeff k) :
      0 ≤ atRoot C S T p := by
    have hh' := pos_coeff_eval _ hh ha (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht.le)
    rw [eval_gaps, add_sub_cancel, add_sub_cancel] at hh'
    exact hh'
  refine ⟨go _ hz, ?_⟩
  have hb := go _ hc
  rw [hp,hq]
  simp only [map_mul,map_sub,map_pow,eval₂Hom_X'] at *
  change 0 ≤ _^2 * (((T-C)*(T-S))^2 * atRoot C S T q₀)^3 -
    (((T-C)*(T-S))^3 * atRoot C S T p₀)^2
  convert mul_nonneg (sq_nonneg (((T-C)*(T-S))^3)) hb using 1; ring

def chosenRoot (n : ℕ) := if 3 ∣ n then 1 else 3

/-- Certificate interface in the coordinates actually stored by the integer verifier.
Here X 0 = C, X 1 = S−C and X 2 = T−S. -/
theorem mixedDeriv_of_ordered_gap_sign (n : ℕ) (hn : 1 ≤ n) (q₀ p₀ : CubicPoly)
    (hq : toGaps (Qpoly n (chosenRoot n)) = (X 2*(X 1+X 2))^2*q₀)
    (hp : toGaps (Ppoly (chosenRoot n*n) (Qpoly n (chosenRoot n))) = (X 2*(X 1+X 2))^3*p₀)
    (hz : let z := toGaps (Zpoly (chosenRoot n*n) (Dpoly n (chosenRoot n)))
          ∀ C u v : ℝ, 0 ≤ C → 0 < u → 0 < v → 0 ≤ atRoot C u v z)
    (hsq : let z := toGaps (Zpoly (chosenRoot n*n) (Dpoly n (chosenRoot n)))
           let f := z^2*q₀^3-p₀^2
           ∀ k ∈ f.support, 0 ≤ f.coeff k) : MixedDerivNonpos n := by
  have hr : 0 < chosenRoot n := by unfold chosenRoot; split <;> decide +kernel
  have hd : 3 ∣ chosenRoot n*n := by
    by_cases h : 3 ∣ n <;> simp [chosenRoot,h]
  apply mixed_of_root_square n (chosenRoot n) hn hr hd
  intro C S T hc hs ht
  let ev := atRoot C (S-C) (T-S)
  have he (p : CubicPoly) : ev (toGaps p) = atRoot C S T p := by
    dsimp only [ev]; rw [eval_gaps,add_sub_cancel,add_sub_cancel]
  let Z := Zpoly (chosenRoot n*n) (Dpoly n (chosenRoot n))
  let Q := Qpoly n (chosenRoot n)
  let P := Ppoly (chosenRoot n*n) Q
  have hzg : 0 ≤ ev (toGaps Z) := hz C (S-C) (T-S) hc (sub_pos.mpr hs) (sub_pos.mpr ht)
  refine ⟨he Z ▸ hzg,?_⟩
  have hpos : 0 ≤ ev ((toGaps Z)^2*q₀^3-p₀^2) :=
    pos_coeff_eval _ hsq hc (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht.le)
  change 0 ≤ atRoot C S T (Z^2*Q^3-P^2)
  simp only [map_sub,map_pow,map_mul] at hpos ⊢
  rw [← he Z,← he Q,← he P,hq,hp,map_mul,map_mul,map_pow,map_pow]
  convert mul_nonneg (sq_nonneg ((ev (X 2*(X 1+X 2)))^3)) hpos using 1; ring

/-- The coefficient test on Z is an arithmetic sufficient condition for the pointwise sign. -/
theorem mixedDeriv_of_ordered_gap (n : ℕ) (hn : 1 ≤ n) (q₀ p₀ : CubicPoly)
    (hq : toGaps (Qpoly n (chosenRoot n)) = (X 2*(X 1+X 2))^2*q₀)
    (hp : toGaps (Ppoly (chosenRoot n*n) (Qpoly n (chosenRoot n))) = (X 2*(X 1+X 2))^3*p₀)
    (hz : let z := toGaps (Zpoly (chosenRoot n*n) (Dpoly n (chosenRoot n)))
          ∀ k ∈ z.support, 0 ≤ z.coeff k)
    (hsq : let z := toGaps (Zpoly (chosenRoot n*n) (Dpoly n (chosenRoot n)))
           let f := z^2*q₀^3-p₀^2
           ∀ k ∈ f.support, 0 ≤ f.coeff k) : MixedDerivNonpos n := by
  apply mixedDeriv_of_ordered_gap_sign n hn q₀ p₀ hq hp _ hsq
  dsimp only
  intro C u v hC hu hv
  exact pos_coeff_eval _ hz hC hu.le hv.le

end
end RefinedBMV.AllNCubic
