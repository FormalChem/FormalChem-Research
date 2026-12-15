import PerdewSunSchurPSD.M2ContrastData
import PerdewSunSchurPSD.M2UniformCertified

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
noncomputable section

namespace PerdewSunSchurPSD

open Contrast

/-! Interpret the computational fractions. The choice of trigonometric samples is
irrelevant to soundness since their residuals are checked separately. -/

def Contrast.Q.val (x : Q) : ℚ := (x.num : ℚ) / x.den

private theorem den_pos (x : Q) : 0 < x.den := Nat.succ_pos _

@[local simp] private theorem val_int (n : ℤ) : (Q.ofInt n).val = n := by
  simp [Q.val, Q.ofInt, Q.den]

@[local simp] private theorem val_num (n : ℕ) : (ofNat(n) : Q).val = (ofNat(n) : ℚ) :=
  (val_int (n : ℤ)).trans (Int.cast_natCast n)

private theorem val_reduce (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (Q.reduce n d).val = (n : ℚ) / d := by
  let g := n.natAbs.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hq : 0 < d / g := Nat.div_gcd_pos_of_pos_right _ hd
  have hn : (g : ℤ) ∣ n := by
    rw [← Int.dvd_natAbs, Int.ofNat_dvd]
    exact Nat.gcd_dvd_left ..
  have hn' : ((n / (g:ℤ) : ℤ) : ℚ) * g = n := by exact_mod_cast Int.ediv_mul_cancel hn
  have hd' : ((d / g : ℕ) : ℚ) * g = d := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right n.natAbs d)
  change ((n / (g:ℤ) : ℤ) : ℚ) / ((d / g - 1 + 1 : ℕ) : ℚ) = _
  rw [Nat.sub_add_cancel hq, ← mul_div_mul_right _ _ (show (g:ℚ) ≠ 0 by positivity), hn', hd']

@[local simp] private theorem val_add (x y : Q) : (x+y).val = x.val + y.val := by
  change (Q.reduce _ (x.den*y.den)).val = _
  rw [val_reduce _ _ (Nat.mul_pos (den_pos x) (den_pos y))]
  unfold Q.val
  push_cast
  have hx := den_pos x
  have hy := den_pos y
  field_simp

@[local simp] private theorem val_neg (x : Q) : (-x).val = -x.val := by
  change ((-x.num : ℤ) : ℚ) / x.den = _
  rw [Int.cast_neg, neg_div]
  rfl

@[local simp] private theorem val_sub (x y : Q) : (x-y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[local simp] private theorem val_mul (x y : Q) : (x*y).val = x.val * y.val := by
  change ((x.num*y.num : ℤ) : ℚ) / ((x.den*y.den-1+1 : ℕ) : ℚ) = _
  rw [Nat.sub_add_cancel (Nat.mul_pos (den_pos x) (den_pos y)), Int.cast_mul, Nat.cast_mul, Q.val, Q.val,
    div_mul_div_comm]

@[local simp] private theorem val_div (x y : Q) : (x/y).val = x.val / y.val := by
  change (x * y.inv).val = _
  rw [val_mul, div_eq_mul_inv]
  congr 1
  obtain ⟨n,d⟩ := y
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change (0:Q).val = _
      rw [val_num]
      simp [Q.val]
    | succ n => simp [Q.inv, Q.val, Q.den, inv_div]
  | negSucc n =>
    simp [Q.inv, Q.val, Q.den, Int.cast_negSucc, inv_div]
    rw [show -1 + -(d:ℚ) = -(d+1:ℚ) by ring,
        show -1 + -(n:ℚ) = -(n+1:ℚ) by ring, neg_div, div_neg]

@[local simp] private theorem val_pow (x : Q) (n : ℕ) : (x^n).val = x.val ^ n := by
  change ((x.num^n : ℤ) : ℚ) / ((x.den^n-1+1 : ℕ) : ℚ) = _
  rw [Nat.sub_add_cancel (Nat.pow_pos (den_pos x)), Int.cast_pow, Nat.cast_pow, Q.val, div_pow]

@[local simp] private theorem qle (x y : Q) : x.le y = true ↔ x.val ≤ y.val := by
  have hx := den_pos x
  have hy := den_pos y
  rw [Q.le, decide_eq_true_eq, Q.val, Q.val, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

@[local simp] private theorem val_abs (x : Q) : x.abs.val = |x.val| := by
  simp only [Q.abs, qle, val_num]
  split_ifs with h
  · rw [val_neg, abs_of_nonpos h]
  · rw [abs_of_pos (not_le.mp h)]

@[local simp] private theorem val_posPart (x : Q) : x.posPart.val = max 0 x.val := by
  simp only [Q.posPart, qle, val_num]
  split_ifs with h
  · rw [val_num, max_eq_left h]
  · rw [max_eq_right (not_le.mp h).le]

@[local simp] private theorem val_nine (f : ℕ → Q) :
    (nine f).val = ∑ i : Fin 9, (f i.val).val := by
  simp [nine, Fin.sum_univ_succ]

@[local simp] private theorem val_basis (i j : Fin 9) :
    (basis i.val j.val).val = basisCoeff i j := by
  exact (show ∀ i j : Fin 9, (basis i.val j.val).val = basisCoeff i j by decide +kernel) i j

@[local simp] private theorem factorial_eq (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorial, ih, Nat.factorial_succ]

private def toTrig (s : Sample) : TrigSample := ⟨s.turns, s.z.val, s.value.val⟩

private theorem sample_check (x : Q) (b : Bool) (h : sampleOK x b = true) :
    sampleError x.val b (toTrig (sample x b)) ≤ trigTol := by
  have he (z : Q) : (Contrast.sinPoly z).val = sinPoly z.val := by
    simp [Contrast.sinPoly, sinPoly]
  have hf : (30:ℕ).factorial = 265252859812191058636308480000000 := by decide
  cases b <;> simpa [sampleOK, sampleError, sampleShift, shift, piCenter, piApprox, toTrig,
    he, hf, trigTol] using h

private def toCell (p : Model) : CellModel := ⟨fun i => (p.coeff i.val).val, p.error.val⟩

private theorem upper_eq (p : Model) (a h : Q) :
    (p.upper a h).val = (toCell p).cellUpper a.val h.val := by
  simp [Model.upper, toCell, CellModel.cellUpper, CellModel.upperCoeff]

private theorem atom_eq (a h : Q) (p : Q × Q) :
    let x := p.1 * (a+h/2)
    toCell (atom a h p) =
      ⟨atomCoeff p.1.val p.2.val h.val (sample x false).value.val (sample x true).value.val,
       atomError p.1.val p.2.val h.val⟩ := by
  have he (j : Fin 9) (s c : Q) : (phase j.val s c).val = phaseDerivative j s.val c.val := by
    fin_cases j <;> simp [phase, phaseDerivative]
  simp [atom, toCell, atomError, he, trigTol, show Nat.factorial 9 = 362880 by decide]
  rfl

private theorem sinPoly_error (z : ℚ) :
    |Real.sin (z:ℝ) - (sinPoly z : ℝ)| ≤ |(z:ℝ)|^30 / (30:ℕ).factorial := by
  have h := sin_taylor_enclosure 29 0 (z:ℝ)
  convert h using 2
  · unfold sinPoly
    push_cast
    norm_num [Finset.sum_range_succ, iteratedDeriv_succ, Nat.factorial, Nat.reduceAdd]
    ring
  · simp

private theorem piApprox_error : |Real.pi - (piApprox : ℝ)| ≤ 1 / 10^20 := by
  norm_num [piApprox, abs_le]
  constructor <;> linarith [Real.pi_lt_d20, Real.pi_gt_d20]

private theorem sample_sound (x : ℚ) (cosine : Bool) (s : TrigSample) :
    |(if cosine then Real.cos (x:ℝ) else Real.sin (x:ℝ)) - (s.value:ℝ)| ≤
    (sampleError x cosine s : ℝ) := by
  let d : ℝ := (sampleShift cosine s.turns : ℝ)
  have angle : (if cosine then Real.cos (x:ℝ) else Real.sin (x:ℝ)) =
      Real.sin ((x:ℝ) + d * Real.pi) := by
    cases cosine <;> dsimp [d, sampleShift] <;> push_cast
    · rw [show (x:ℝ) + (0 - 2 * (s.turns:ℝ)) * Real.pi = x - (s.turns:ℝ)*(2*Real.pi) by ring,
        Real.sin_sub_int_mul_two_pi]
    · rw [show (x:ℝ) + (1/2 - 2 * (s.turns:ℝ)) * Real.pi =
        (x + Real.pi/2) - (s.turns:ℝ)*(2*Real.pi) by ring, Real.sin_sub_int_mul_two_pi,
        Real.sin_add_pi_div_two]
  rw [angle]
  have h := Real.abs_sin_sub_sin_le ((x:ℝ) + d*Real.pi) (s.z:ℝ)
  have ht := sinPoly_error s.z
  have e : |((x:ℝ) + d*Real.pi) - (s.z:ℝ)| ≤
      |(x:ℝ) + d*(piApprox:ℝ) - (s.z:ℝ)| + |d| / 10^20 := by
    calc
      _ = |((x:ℝ) + d*(piApprox:ℝ) - (s.z:ℝ)) + d*(Real.pi - (piApprox:ℝ))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, div_eq_mul_inv]; gcongr; simpa only [one_div] using piApprox_error)
  have ht' := abs_sub_le (Real.sin ((x:ℝ) + d*Real.pi)) (Real.sin (s.z:ℝ)) (sinPoly s.z:ℝ)
  have ht'' := abs_sub_le (Real.sin ((x:ℝ) + d*Real.pi)) (sinPoly s.z:ℝ) (s.value:ℝ)
  unfold sampleError
  push_cast
  change _ ≤ |(x:ℝ) + d*(piApprox:ℝ) - (s.z:ℝ)| + |d|/10^20 +
    |(s.z:ℝ)|^30 / (30:ℕ).factorial + |(sinPoly s.z:ℝ) - s.value|
  linarith only [h, e, ht, ht', ht'']

private theorem bernstein8_sum (t : ℝ) : ∑ i : Fin 9, bernstein8 i t = 1 := by
  simp [Fin.sum_univ_succ, bernstein8, Nat.choose]; ring

private theorem centeredPower (j : Fin 9) (t : ℝ) :
    (t-1/2)^j.val = ∑ i : Fin 9, (basisCoeff i j : ℝ)*bernstein8 i t := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ, bernstein8, basisCoeff, Nat.choose, Matrix.cons_val_succ] <;> ring

private theorem positivePartEnvelope (v : Fin 9 → ℝ) (ε t q : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hq : q ≤ (∑ j : Fin 9, v j * (t-1/2)^j.val) + ε) :
    max 0 q ≤ ∑ i : Fin 9, max 0 ((∑ j : Fin 9, v j * (basisCoeff i j : ℝ)) + ε) * bernstein8 i t := by
  have hsum := bernstein8_sum t
  apply max_le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (bernstein8_nonneg i ht)
  apply hq.trans
  calc
    _ = ∑ i : Fin 9, ((∑ j : Fin 9, v j * (basisCoeff i j : ℝ)) + ε)*bernstein8 i t := by
      simp_rw [centeredPower _ t, Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.mul_sum, hsum, mul_one]
      simp only [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (bernstein8_nonneg i ht)

private theorem phaseDerivative_exact (j : Fin 9) (x : ℝ) :
    iteratedDeriv j.val Real.sin x = phaseDerivative j (Real.sin x) (Real.cos x) := by
  fin_cases j <;> norm_num [phaseDerivative, iteratedDeriv_succ]

private theorem atom_model {k w h a s c : ℚ} (hk : 0 < k) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hs : |Real.sin ((k*(a+h/2):ℚ):ℝ) - (s:ℝ)| ≤ (trigTol:ℝ))
    (hc : |Real.cos ((k*(a+h/2):ℚ):ℝ) - (c:ℝ)| ≤ (trigTol:ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((w:ℝ)/k) * Real.sin ((k:ℝ) * (a + h*t)) ≤
      (∑ j : Fin 9, (atomCoeff k w h s c j : ℝ) * (t-1/2)^j.val) + (atomError k w h : ℝ) := by
  let mid : ℝ := (k*(a+h/2):ℚ)
  let z : ℝ := (k:ℝ) * (a + h*t)
  let b : ℝ := (k:ℝ)*h/2
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hW : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  have hH : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  have hC : 0 ≤ (w:ℝ)/k := div_nonneg hW hK.le
  have hm : z-mid = (k:ℝ)*h*(t-1/2) := by dsimp [z, mid]; push_cast; ring
  have hb : |z-mid| ≤ b := by
    rw [hm, abs_mul, abs_of_nonneg (mul_nonneg hK.le hH)]
    dsimp [b]
    have ht' : |t-1/2| ≤ (1/2:ℝ) := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith only [mul_le_mul_of_nonneg_left ht' (mul_nonneg hK.le hH)]
  let P (j : Fin 9) : ℝ := ((z-mid)^j.val / j.val.factorial) * iteratedDeriv j.val Real.sin mid
  let Q (j : Fin 9) : ℝ := ((z-mid)^j.val / j.val.factorial) * (phaseDerivative j s c : ℚ)
  let E (j : Fin 9) : ℝ := b^j.val / j.val.factorial * (trigTol : ℝ)
  have hD (j : Fin 9) :
      |iteratedDeriv j.val Real.sin mid - (phaseDerivative j s c : ℚ)| ≤ (trigTol:ℝ) := by
    rw [phaseDerivative_exact]
    fin_cases j <;> dsimp [phaseDerivative] <;> push_cast <;>
      first | exact hs | exact hc | simpa only [neg_sub_neg, abs_sub_comm] using hs |
        simpa only [neg_sub_neg, abs_sub_comm] using hc
  have hp (j : Fin 9) : P j ≤ Q j + E j := by
    have hr : |P j - Q j| ≤ E j := by
      dsimp [P,Q,E]
      rw [← mul_sub, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      gcongr
      exact hD j
    linarith [le_abs_self (P j - Q j)]
  have ha := sin_taylor_enclosure 8 mid z
  rw [← Fin.sum_univ_eq_sum_range] at ha
  have hPP : (∑ j : Fin 9, ((j.val.factorial:ℝ)⁻¹ * (z-mid)^j.val) * iteratedDeriv j.val Real.sin mid) = ∑ j, P j :=
    Finset.sum_congr rfl fun j _ => by dsimp [P]; ring
  rw [hPP] at ha
  have herr : Real.sin z ≤ (∑ j, Q j) + (b^9 / ((Nat.factorial 9):ℝ) + ∑ j, E j) := by
    have h₁ := (le_abs_self (Real.sin z - ∑ j, P j)).trans ha
    have h₂ := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin 9) _ => hp j
    rw [Finset.sum_add_distrib] at h₂
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) hb 9
    norm_num [Nat.factorial] at h₁ ⊢
    linarith
  have hQ (j : Fin 9) : ((w:ℝ)/k) * Q j = (atomCoeff k w h s c j : ℝ) * (t-1/2)^j.val := by
    dsimp [Q, atomCoeff]
    push_cast
    rw [hm, mul_pow (↑k * ↑h : ℝ)]
    ring
  have heq : ((w:ℝ)/k) * (b^9 / ((Nat.factorial 9):ℝ) + ∑ j, E j) = (atomError k w h : ℝ) := by
    dsimp [atomError,b,E]
    push_cast
    rfl
  have hfinal := mul_le_mul_of_nonneg_left herr hC
  rwa [mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hQ j), heq] at hfinal

private def CellModel.eval (p : CellModel) (t : ℝ) :=
  (∑ j : Fin 9, (p.coeff j : ℝ) * (t-1/2)^j.val) + (p.error : ℝ)

private theorem CellModel.eval_add (p q : CellModel) (t : ℝ) :
    (p.add q).eval t = p.eval t + q.eval t := by
  simp only [CellModel.eval, CellModel.add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private def pair (p : Q × Q) : ℚ × ℚ := (p.1.val, p.2.val)

private def sineSum (l : List (ℚ × ℚ)) (r : ℝ) :=
  1/2 - (m2Alpha : ℝ) * r +
    (l.map fun p => ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r)).sum

private def samples (a h : Q) (p : Q × Q) :=
  sampleOK (p.1*(a+h/2)) false && sampleOK (p.1*(a+h/2)) true

private theorem fullModel_sound (a h : Q) (hh : 0 ≤ h.val) (l : List (Q × Q))
    (hp : ∀ p ∈ l, 0 < p.1.val ∧ 0 < p.2.val) (hs : ∀ p ∈ l, samples a h p = true)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    sineSum (l.map pair) (a.val+h.val*t) ≤ (toCell (model a h l)).eval t := by
  induction l with
  | nil =>
    simp [sineSum, model, base, toCell, CellModel.eval, Fin.sum_univ_succ, row, m2Alpha]
    exact le_of_eq (by ring)
  | cons p l ih =>
    have hpt := hp p (by simp)
    have hst := Bool.and_eq_true_iff.mp (hs p (by simp))
    let x := p.1*(a+h/2)
    have good (b : Bool) (hb : sampleOK x b = true) :
        |(if b then Real.cos (x.val:ℝ) else Real.sin (x.val:ℝ)) -
          ((sample x b).value.val:ℝ)| ≤ (trigTol:ℝ) :=
      (sample_sound x.val b (toTrig (sample x b))).trans
        ((Rat.cast_le (K := ℝ)).2 (sample_check x b hb))
    have hx : x.val = p.1.val*(a.val+h.val/2) := by simp [x]
    have hsin := good false hst.1
    have hcos := good true hst.2
    rw [hx] at hsin hcos
    have ha := atom_model hpt.1 hpt.2.le hh hsin hcos ht
    have hadd (u v : Model) : toCell (u.add v) = (toCell u).add (toCell v) := by
      simp [toCell, Model.add, CellModel.add]
    have hp' : (p.2.val:ℝ)/p.1.val * Real.sin ((p.1.val:ℝ)*(a.val+h.val*t)) ≤
        (toCell (atom a h p)).eval t := by
      rw [atom_eq]
      exact ha
    specialize ih (fun q hq => hp q (by simp [hq])) (fun q hq => hs q (by simp [hq]))
    simp only [sineSum, model, List.foldr_cons, hadd, CellModel.eval_add,
      List.map_cons, List.sum_cons, pair] at ih ⊢
    linarith only [hp', ih]

private theorem continuous_sineSum (l : List (ℚ × ℚ)) : Continuous (sineSum l) := by
  apply Continuous.add (f := fun r : ℝ => 1/2 - (m2Alpha : ℝ) * r)
  · fun_prop
  · apply continuous_list_sum
    intro p _
    fun_prop

private theorem cellUpper_sound (l : List (Q × Q))
    (hp : ∀ p ∈ l, 0 < p.1.val ∧ 0 < p.2.val)
    (a h : Q) (ha : 0 ≤ a.val) (hh : 0 < h.val)
    (hs : ∀ p ∈ l, samples a h p = true) :
    (∫ r in (a.val:ℝ)..((a.val+h.val:ℚ):ℝ), r*max 0 (sineSum (l.map pair) r)) ≤
      ((toCell (model a h l)).cellUpper a.val h.val : ℝ) := by
  let p := toCell (model a h l)
  let v (i : Fin 9) := (p.upperCoeff i : ℝ)
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 1) : max 0 (sineSum (l.map pair) (a.val+h.val*t)) ≤
      ∑ i : Fin 9, v i * bernstein8 i t := by
    have hp' := fullModel_sound a h hh.le l hp hs t ht
    apply (positivePartEnvelope (fun j => (p.coeff j : ℝ)) (p.error:ℝ) t _ ht hp').trans_eq
    simp [v, CellModel.upperCoeff]
  have hH : 0 < (h.val:ℝ) := by exact_mod_cast hh
  have hA : 0 ≤ (a.val:ℝ) := by exact_mod_cast ha
  let f (r : ℝ) := r*max 0 (sineSum (l.map pair) r)
  have hf : Continuous f := continuous_id.mul ((continuous_const (y := (0:ℝ))).max (continuous_sineSum _))
  have hc (i : Fin 9) : Continuous (fun t : ℝ => v i * ((a.val+h.val*t)*bernstein8 i t)) := by
    unfold bernstein8
    fun_prop
  have hm := intervalIntegral.integral_mono_on (a:=0) (b:=1) (by norm_num)
    ((hf.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable (μ:=volume) ..)
    ((continuous_finsetSum _ (fun (i : Fin 9) _ => hc i)).intervalIntegrable (μ:=volume) ..)
    (fun t ht => by
      change (a.val+h.val*t)*max 0 (sineSum (l.map pair) (a.val+h.val*t)) ≤ ∑ i : Fin 9, v i * ((a.val+h.val*t)*bernstein8 i t)
      calc
        _ ≤ (a.val+h.val*t) * ∑ i : Fin 9, v i * bernstein8 i t :=
          mul_le_mul_of_nonneg_left (he t ht) (add_nonneg hA (mul_nonneg hH.le ht.1))
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, bernstein8_weighted_moment] at hm
  have hscale := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) f (h.val:ℝ) (a.val:ℝ)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hscale
  have hm' := mul_le_mul_of_nonneg_left hm hH.le
  change (h.val:ℝ) * (∫ t in (0:ℝ)..1, f (a.val+h.val*t)) ≤ _ at hm'
  rw [hscale] at hm'
  simpa only [p, v, f, CellModel.cellUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hm'

private def endpoints (c : Q × Q × ℕ) : ℚ × ℚ × ℕ := (c.1.val, c.2.1.val, c.2.2)

private theorem sumCells_sound (l : List (Q × Q))
    (hl : ∀ p ∈ l, 0 < p.1.val ∧ 0 < p.2.val) (a b : ℚ) (cs : List (Q × Q × ℕ))
    (hp : partitionOK a b (cs.map endpoints) = true)
    (hw : ∀ c ∈ cs, 0 ≤ c.1.val ∧ c.1.val < c.2.1.val)
    (hc : ∀ c ∈ cs, cellOKFor l c = true) :
    (∫ r in (a:ℝ)..(b:ℝ), r*max 0 (sineSum (l.map pair) r)) ≤
      (((cs.map fun c => c.2.2).sum : ℕ) : ℝ) / 10^12 := by
  have hcont : Continuous (fun r : ℝ => r*max 0 (sineSum (l.map pair) r)) :=
    continuous_id.mul ((continuous_const (y := (0:ℝ))).max (continuous_sineSum _))
  induction cs generalizing a with
  | nil =>
    simp [partitionOK] at hp
    simp [hp]
  | cons c cs ih =>
    simp only [List.map_cons, partitionOK, Bool.and_eq_true, beq_iff_eq, endpoints] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hs := hc c (by simp)
    rw [cellOKFor, Bool.and_eq_true, List.all_eq_true, qle, upper_eq] at hs
    have ha := hw c (by simp)
    have hh : 0 < (c.2.1 - c.1).val := by rw [val_sub]; exact sub_pos.mpr ha.2
    have h := (cellUpper_sound l hl c.1 _ ha.1 hh hs.1).trans ((Rat.cast_le (K := ℝ)).2 hs.2)
    simp only [val_sub, add_sub_cancel, val_div, val_int, val_pow, val_num,
      Int.cast_natCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at h
    specialize ih c.2.1.val hp (fun d hd => hw d (by simp [hd])) (fun d hd => hc d (by simp [hd]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ:=volume) (c.1.val:ℝ) (c.2.1.val:ℝ)) (hcont.intervalIntegrable ..)]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add h ih

def contrastSpectrum : List (ℚ × ℚ) := contrastAtoms.map pair

theorem contrast_atoms_positive : ∀ p ∈ contrastSpectrum, 0 < p.1 ∧ 0 < p.2 := by
  decide +kernel

def sincMixture (l : List (ℚ × ℚ)) (r : ℝ) : ℝ :=
  (l.map fun p => (p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)).sum

theorem continuous_sincMixture (l : List (ℚ × ℚ)) : Continuous (sincMixture l) := by
  apply continuous_list_sum
  intro p _
  fun_prop

theorem sincMixture_bound (l : List (ℚ × ℚ)) (r : ℝ) :
    |sincMixture l r| ≤ (l.map fun p => |(p.2:ℝ)|).sum := by
  unfold sincMixture
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

private theorem atom_tail (p : ℚ × ℚ) (hp : 0 < p.1 ∧ 0 < p.2) {r : ℝ} (hr : 0 < r) :
    r * ((p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)) ≤ ((p.2 / p.1 : ℚ) : ℝ) := by
  have hk : (0 : ℝ) < p.1 := by exact_mod_cast hp.1
  have hw : (0 : ℝ) < p.2 := by exact_mod_cast hp.2
  rw [Real.sinc_of_ne_zero (mul_pos hk hr).ne', Rat.cast_div]
  calc
    _ = ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (div_pos hw hk).le (Real.sin_le_one _)

private theorem tail_sum (l : List (ℚ × ℚ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2)
    {r : ℝ} (hr : 0 < r) :
    r * (l.map fun p => (p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)).sum ≤
    (((l.map fun p => p.2 / p.1).sum : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
    exact add_le_add (atom_tail p (hl p (by simp)) hr) (ih fun q hq => hl q (by simp [hq]))

private theorem contrast_tail_zero {r : ℝ} (hr : 6 ≤ r) :
    1 / (2 * r) + sincMixture contrastSpectrum r - (m2Alpha : ℝ) ≤ 0 := by
  have hr' : 0 < r := by linarith
  have h := tail_sum contrastSpectrum contrast_atoms_positive hr'
  change r * sincMixture contrastSpectrum r ≤ _ at h
  have hc : 1/2 + (contrastSpectrum.map fun p => p.2 / p.1).sum ≤ 6 * m2Alpha := by decide +kernel
  have hc' : (1:ℝ)/2 + (((contrastSpectrum.map fun p => p.2 / p.1).sum : ℚ) : ℝ) ≤ 6 * (m2Alpha : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hc
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hα : (0:ℝ) ≤ (m2Alpha : ℝ) := by norm_num [m2Alpha]
  have hmul := mul_le_mul_of_nonneg_right hr hα
  have hdiv : r * (1/(2*r)) = 1/2 := by field_simp
  exact nonpos_of_mul_nonpos_right (by nlinarith [h, hc', hmul, hdiv] :
    r * (1/(2*r) + sincMixture contrastSpectrum r - (m2Alpha : ℝ)) ≤ 0) hr'

private theorem m2_rescale_sum (l : List (ℚ × ℚ)) (hl : ∀ p ∈ l, 0 < p.1)
    {r : ℝ} (hr : 0 < r) :
    r * (l.map fun p => (p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)).sum =
    (l.map fun p => ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hk : 0 < (p.1 : ℝ) := by exact_mod_cast hl p (by simp)
    simp only [List.map_cons, List.sum_cons, mul_add, ih (fun q hq => hl q (by simp [hq]))]
    rw [Real.sinc_of_ne_zero (mul_pos hk hr).ne']
    field_simp

private def radial (r : ℝ) := r ^ 2 * radialPenalty (m2Alpha:ℝ) (sincMixture contrastSpectrum) r

private theorem radial_eq {r : ℝ} (hr : 0 < r) :
    radial r = r * max 0 (sineSum contrastSpectrum r) := by
  rw [radial, radialPenalty, sq, mul_assoc, mul_max_of_nonneg _ _ hr.le, mul_zero]
  congr 2
  rw [mul_sub, mul_add, sincMixture, m2_rescale_sum _ (fun p hp => (contrast_atoms_positive p hp).1) hr]
  have hd : r * (1/(2*r)) = 1/2 := by field_simp
  rw [hd, sineSum]
  ring

private theorem tail_vanishes (r : ℝ) (hr : r ∈ Set.Ioi (0:ℝ) \ Set.Ioc 0 6) :
    radial r = 0 := by
  have h : 6 ≤ r := le_of_not_ge fun h => hr.2 ⟨hr.1, h⟩
  rw [radial, radialPenalty, max_eq_left (contrast_tail_zero h), mul_zero]

theorem contrast_radial_integrable :
    IntegrableOn (fun r => r^2 * radialPenalty (m2Alpha:ℝ) (sincMixture contrastSpectrum) r)
      (Set.Ioi 0) := by
  have hC : Continuous (fun r : ℝ => r * max 0 (sineSum contrastSpectrum r)) :=
    continuous_id.mul ((continuous_const (y := (0:ℝ))).max (continuous_sineSum contrastSpectrum))
  have h : IntegrableOn radial (Set.Ioc 0 6) := (integrableOn_congr_fun (s := Set.Ioc (0:ℝ) 6)
    (fun r hr => radial_eq hr.1) measurableSet_Ioc).2 ((hC.intervalIntegrable ..).1)
  exact h.of_forall_sdiff_eq_zero measurableSet_Ioi tail_vanishes

/-- The upper bound for the excess term, using the rational upper endpoint for π. -/
def contrastB : ℝ := 8626910632974981812144066767199 / 25000000000000000000000000000000

theorem contrast_radial_cost :
    (4 * Real.pi * ∫ r in Set.Ioi (0:ℝ),
      r^2 * radialPenalty (m2Alpha:ℝ) (sincMixture contrastSpectrum) r) ≤ contrastB := by
  have hp : partitionOK 0 6 (contrastCells.map endpoints) = true := by decide +kernel
  have hw : ∀ c ∈ contrastCells, 0 ≤ c.1.val ∧ c.1.val < c.2.1.val := by decide +kernel
  have pos : ∀ p ∈ contrastAtoms, 0 < p.1.val ∧ 0 < p.2.val := by decide +kernel
  have h := sumCells_sound contrastAtoms pos 0 6 contrastCells hp hw
    (List.all_eq_true.mp contrast_cells_checked)
  have hsum : (contrastCells.map fun c => c.2.2).sum = 27460309417 := by decide +kernel
  rw [hsum] at h
  have ha : (∫ r in Set.Ioi (0:ℝ), radial r) ≤ 27460309417 / 10^12 := by
    calc
      _ = ∫ r in Set.Ioc (0:ℝ) 6, radial r :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Set.Ioc_subset_Ioi_self tail_vanishes
      _ = ∫ r in Set.Ioc (0:ℝ) 6, r * max 0 (sineSum contrastSpectrum r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => radial_eq hr.1
      _ ≤ _ := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6)]
        simpa only [contrastSpectrum, Rat.cast_zero, Rat.cast_ofNat, Nat.cast_ofNat] using h
  apply (mul_le_mul_of_nonneg_left ha (show 0 ≤ 4 * Real.pi by positivity)).trans
  unfold contrastB
  linarith only [Real.pi_lt_d20]

end PerdewSunSchurPSD
