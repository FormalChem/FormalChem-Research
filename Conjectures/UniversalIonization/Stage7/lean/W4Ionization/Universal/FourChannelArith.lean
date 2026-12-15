import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.WaveGrid
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.FourChannelEnergy

namespace W4Ionization.Universal

/-- The four Legendre channels retained in the residual. -/
structure FourTerm where
  degree : Fin 4
  rate : ℚ
  frequency : ℚ
  coefficient : ℚ
  deriving DecidableEq

noncomputable def FourTerm.value (d : FourTerm) (u t : ℝ) : ℝ :=
  d.coefficient * Real.exp (-(d.rate:ℝ)*u) * Real.cos ((d.frequency:ℝ)*u) *
    legendre d.degree.val t

def fourResidualTerms (s κ : ℚ) (dict : List FourTerm) : List FourTerm :=
  [⟨0, 2*s, 0, 1/2⟩, ⟨0, 2*(s-1), 0, -κ/2⟩,
   ⟨1, 2, 0, 1/2⟩, ⟨1, 2*s+2, 0, 1/2⟩,
   ⟨2, 4, 0, 1/2⟩, ⟨2, 2*s+4, 0, 1/2⟩,
   ⟨3, 6, 0, 1/2⟩, ⟨3, 2*s+6, 0, 1/2⟩] ++
    dict.map (fun d => {d with rate := d.rate+(s-1), coefficient := -d.coefficient})

noncomputable def scaledFourResidual (s κ : ℚ) (dict : List FourTerm) (u t : ℝ) : ℝ :=
  (1-(κ:ℝ))/2 + ((fourResidualTerms s κ dict).map (fun d => d.value u t)).sum

namespace FourChannel

set_option maxHeartbeats 1000000

theorem legendre_three (t : ℝ) : legendre 3 t = (5*t^3-3*t)/2 := by
  have h := legendre_recurrence 1 t
  norm_num [legendre_one, legendre_two] at h
  linarith only [h]

/-- Cubic Bernstein coefficients with a common positive denominator. -/
private structure Bernstein where
  a : Int
  b : Int
  c : Int
  d : Int

private noncomputable def Bernstein.value (p : Bernstein) (x : ℝ) : ℝ :=
  p.a*(1-x)^3 + 3*p.b*x*(1-x)^2 + 3*p.c*x^2*(1-x) + p.d*x^3

private def Bernstein.left (p : Bernstein) : Bernstein :=
  ⟨8*p.a, 4*(p.a+p.b), 2*(p.a+2*p.b+p.c), p.a+3*p.b+3*p.c+p.d⟩

private def Bernstein.right (p : Bernstein) : Bernstein :=
  ⟨p.a+3*p.b+3*p.c+p.d, 2*(p.b+2*p.c+p.d), 4*(p.c+p.d), 8*p.d⟩

private def Bernstein.check (p : Bernstein) (margin : Int) : Nat → Bool
  | 0 => decide (margin ≤ p.a ∧ margin ≤ p.b ∧ margin ≤ p.c ∧ margin ≤ p.d)
  | n+1 =>
    if decide (margin ≤ p.a ∧ margin ≤ p.b ∧ margin ≤ p.c ∧ margin ≤ p.d) then true
    else decide (margin ≤ p.a ∧ margin ≤ p.d) &&
      p.left.check (8*margin) n && p.right.check (8*margin) n

private theorem Bernstein.value_ge {p : Bernstein} {m : Int} {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : m ≤ p.a ∧ m ≤ p.b ∧ m ≤ p.c ∧ m ≤ p.d) :
    (m:ℝ) ≤ p.value x := by
  have ha : (m:ℝ) ≤ p.a := by exact_mod_cast h.1
  have hb : (m:ℝ) ≤ p.b := by exact_mod_cast h.2.1
  have hc : (m:ℝ) ≤ p.c := by exact_mod_cast h.2.2.1
  have hd : (m:ℝ) ≤ p.d := by exact_mod_cast h.2.2.2
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  calc
    (m:ℝ) = m*(1-x)^3+3*m*x*(1-x)^2+3*m*x^2*(1-x)+m*x^3 := by ring
    _ ≤ p.value x := by
      have hx0 : 0 ≤ x := hx.1
      have h₁ := mul_le_mul_of_nonneg_right ha (pow_nonneg hx' 3)
      have h₂ := mul_le_mul_of_nonneg_right hb
        (show 0 ≤ 3*x*(1-x)^2 from mul_nonneg (mul_nonneg (by norm_num) hx0) (sq_nonneg _))
      have h₃ := mul_le_mul_of_nonneg_right hc
        (show 0 ≤ 3*x^2*(1-x) from mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hx')
      have h₄ := mul_le_mul_of_nonneg_right hd (pow_nonneg hx0 3)
      unfold Bernstein.value
      linarith only [h₁, h₂, h₃, h₄]

private theorem Bernstein.check_sound {p : Bernstein} {m : Int} {n : Nat} {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (h : p.check m n = true) :
    (m:ℝ) ≤ p.value x := by
  induction n generalizing p m x with
  | zero => exact value_ge hx (of_decide_eq_true h)
  | succ n ih =>
    rw [check] at h
    split at h
    · exact value_ge hx (of_decide_eq_true ‹_›)
    · simp only [Bool.and_eq_true] at h
      by_cases hmid : x ≤ 1/2
      · have H := ih (p := p.left) (m := 8*m) (x := 2*x)
          ⟨by linarith [hx.1], by linarith⟩ h.1.2
        have he : p.left.value (2*x) = 8*p.value x := by
          simp only [value, left, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          ring
        rw [he] at H
        push_cast at H
        linarith only [H]
      · have H := ih (p := p.right) (m := 8*m) (x := 2*x-1)
          ⟨by linarith, by linarith [hx.2]⟩ h.2
        have he : p.right.value (2*x-1) = 8*p.value x := by
          simp only [value, right, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          ring
        rw [he] at H
        push_cast at H
        linarith only [H]

private abbrev S := scaleS
private def weightScale : Int := 10000000000

structure Entry where
  term : FourTerm
  weight : Int
  rotations : Fin 6 → WaveCode

private def radialTerm (d : FourTerm) : DampedTerm :=
  ⟨.mono, d.rate, d.frequency, d.coefficient⟩

def Entry.check (v : Entry) : Bool :=
  decide (2 ≤ v.term.rate ∧ v.term.coefficient = (v.weight:ℚ)/weightScale ∧
    ∀ j, goodRotation (radialTerm v.term) j (v.rotations j) = true)

private theorem Entry.checked (v : Entry) (h : v.check = true) :
    2 ≤ v.term.rate ∧ v.term.coefficient = (v.weight:ℚ)/weightScale ∧
      ∀ j, goodRotation (radialTerm v.term) j (v.rotations j) = true := by
  exact of_decide_eq_true h

private noncomputable def waveCodeValue (v : WaveCode) : ℂ :=
  ⟨(v.1:ℝ)/S,(v.2:ℝ)/S⟩

private noncomputable def phaseValue (d : FourTerm) (u : ℝ) : ℂ :=
  Complex.exp ((⟨-(d.rate:ℝ), (d.frequency:ℝ)⟩ : ℂ)*(u:ℂ))

private theorem phase_re (d : FourTerm) (u : ℝ) :
    (phaseValue d u).re = Real.exp (-(d.rate:ℝ)*u)*Real.cos ((d.frequency:ℝ)*u) := by
  simp [phaseValue, Complex.exp_re, Complex.mul_re,Complex.mul_im]

private theorem phase_im (d : FourTerm) (u : ℝ) :
    (phaseValue d u).im = Real.exp (-(d.rate:ℝ)*u)*Real.sin ((d.frequency:ℝ)*u) := by
  simp [phaseValue, Complex.exp_im, Complex.mul_re,Complex.mul_im]

private theorem phase_norm (d : FourTerm) (u : ℝ) (hr : 0 ≤ d.rate) (hu : 0 ≤ u) :
    ‖phaseValue d u‖ ≤ 1 := by
  simp only [phaseValue, Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg_nonpos.mpr hr) hu

private theorem phase_add (d : FourTerm) (a b : ℝ) :
    phaseValue d (a+b) = phaseValue d a * phaseValue d b := by
  simp only [phaseValue, Complex.ofReal_add, mul_add, Complex.exp_add]

private def halfPi : ℚ := 157079632679489661923/100000000000000000000
private def piError : ℚ := 1/100000000000000000000
private def stepError : ℚ := 1/1000000000

private def componentError (rate arg approx : ℚ) : ℚ :=
  let e := termEstimate ⟨.mono,rate,arg,1⟩ 1
  |approx-e.1|+e.2

private theorem componentError_sound (r x v : ℚ) (hr : 0 ≤ r) :
    |(v:ℝ)-Real.exp (-(r:ℝ))*Real.cos (x:ℝ)| ≤ (componentError r x v:ℝ) := by
  let d : DampedTerm := ⟨.mono,r,x,1⟩
  have h := termEstimate_sound d 1 (by norm_num) hr
  change |(v:ℝ)-_| ≤ ((|v-(termEstimate d 1).1|+(termEstimate d 1).2 : ℚ):ℝ)
  push_cast
  apply (abs_sub_le _ ((termEstimate d 1).1:ℝ) _).trans
  apply add_le_add_right
  rw [abs_sub_comm]
  simpa [d] using h

private theorem rotation_sound (d : FourTerm) (h : Fin 6) (v : WaveCode)
    (hr : 0 ≤ d.rate) (hv : goodRotation (radialTerm d) h v = true) :
    ‖waveCodeValue v‖ ≤ 1 ∧ ‖waveCodeValue v-phaseValue d (gridJump h)‖ ≤ (stepError:ℝ) := by
  let r := d.rate*gridJump h
  let f := d.frequency*gridJump h
  have hδ : 0 ≤ gridJump h := by unfold gridJump; positivity
  have hrad : 0 ≤ r := mul_nonneg hr hδ
  have hrot : v.1^2+v.2^2 ≤ S^2 ∧ componentError r f ((v.1:ℚ)/S) +
      componentError r (halfPi-f) ((v.2:ℚ)/S) + piError ≤ stepError :=
    of_decide_eq_true hv
  constructor
  · have hi : (v.1:ℝ)^2+(v.2:ℝ)^2 ≤ (S:ℝ)^2 := by exact_mod_cast hrot.1
    have hS : 0 < (S:ℝ)^2 := by norm_num [scaleS]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply]
    change (v.1:ℝ)/S*((v.1:ℝ)/S)+(v.2:ℝ)/S*((v.2:ℝ)/S) ≤ 1
    convert (div_le_one hS).mpr hi using 1
    ring
  · have he := componentError_sound r f ((v.1:ℚ)/S) hrad
    have hj := componentError_sound r (halfPi-f) ((v.2:ℚ)/S) hrad
    have hπ : |(halfPi:ℝ)-Real.pi/2| ≤ (piError:ℝ) := by
      norm_num [halfPi,piError, abs_le]
      constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
    have trig : |Real.cos ((halfPi:ℝ)-(f:ℝ))-Real.sin (f:ℝ)| ≤ (piError:ℝ) := by
      rw [← Real.cos_pi_div_two_sub]
      simpa only [sub_sub_sub_cancel_right] using
        (Real.abs_cos_sub_cos_le ((halfPi:ℝ)-(f:ℝ)) (Real.pi/2-(f:ℝ))).trans (by
          simpa only [sub_sub_sub_cancel_right] using hπ)
    have hE : Real.exp (-(r:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by exact_mod_cast neg_nonpos.mpr hrad)
    have htr : |Real.exp (-(r:ℝ))*Real.cos ((halfPi:ℝ)-(f:ℝ))-
        Real.exp (-(r:ℝ))*Real.sin (f:ℝ)| ≤ (piError:ℝ) := by
      rw [← mul_sub,abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hE trig (abs_nonneg _) zero_le_one).trans (by simp)
    have hsum : (componentError r f ((v.1:ℚ)/S):ℝ) +
        (componentError r (halfPi-f) ((v.2:ℚ)/S):ℝ) + (piError:ℝ) ≤ (stepError:ℝ) := by
      exact_mod_cast hrot.2
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im,phase_re,phase_im,waveCodeValue]
    push_cast at he hj
    have hj' := (abs_sub_le ((v.2:ℝ)/S) (Real.exp (-(r:ℝ))*Real.cos ((halfPi:ℝ)-(f:ℝ)))
      (Real.exp (-(r:ℝ))*Real.sin (f:ℝ))).trans (add_le_add hj htr)
    dsimp [r,f] at he hj' hsum
    push_cast at he hj'
    simp only [neg_mul] at ⊢
    linarith only [he,hj',hsum]

private def digitBase : Nat := 4398046511104

private def firstWave : Option PackedWaveRow → WaveCode
  | none => (S,0)
  | some p => ((p.re % digitBase:ℕ)-S,(p.im % digitBase:ℕ)-S)

private def restWaves : Option PackedWaveRow → Option PackedWaveRow
  | none => none
  | some p => some ⟨p.re/digitBase,p.im/digitBase⟩

private def transition (a b rot : WaveCode) : Bool :=
  decide (|b.1*S-(a.1*rot.1-a.2*rot.2)| + |b.2*S-(a.1*rot.2+a.2*rot.1)| ≤ 6*S)

private theorem transition_sound {a b rot : WaveCode} (h : transition a b rot = true) :
    ‖waveCodeValue b-waveCodeValue a*waveCodeValue rot‖ ≤ 6/(S:ℝ) := by
  simp only [transition,decide_eq_true_eq] at h
  have h' : |(b.1:ℝ)*S-((a.1:ℝ)*rot.1-(a.2:ℝ)*rot.2)| +
      |(b.2:ℝ)*S-((a.1:ℝ)*rot.2+(a.2:ℝ)*rot.1)| ≤ 6*(S:ℝ) := by exact_mod_cast h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,waveCodeValue]
  have hS : 0 < (S:ℝ) := by norm_num [scaleS]
  rw [show (b.1:ℝ)/S-((a.1:ℝ)/S*((rot.1:ℝ)/S)-(a.2:ℝ)/S*((rot.2:ℝ)/S)) =
        ((b.1:ℝ)*S-((a.1:ℝ)*rot.1-(a.2:ℝ)*rot.2))/S^2 by field_simp,
      show (b.2:ℝ)/S-((a.1:ℝ)/S*((rot.2:ℝ)/S)+(a.2:ℝ)/S*((rot.1:ℝ)/S)) =
        ((b.2:ℝ)*S-((a.1:ℝ)*rot.2+(a.2:ℝ)*rot.1))/S^2 by field_simp,
      abs_div,abs_div,← add_div,abs_of_pos (sq_pos_of_pos hS),div_le_div_iff₀ (sq_pos_of_pos hS) hS]
  nlinarith only [mul_le_mul_of_nonneg_right h' hS.le]

private def stepsOK (h : Fin 6) : List Entry → Option PackedWaveRow → Option PackedWaveRow → Bool
  | [], _, _ => true
  | v::vs, a, b => transition (firstWave a) (firstWave b) (v.rotations h) &&
    stepsOK h vs (restWaves a) (restWaves b)

private def RowBound : List Entry → Option PackedWaveRow → ℝ → ℝ → Prop
  | [], _, _, _ => True
  | v::vs, p, u, e => ‖waveCodeValue (firstWave p)-phaseValue v.term u‖ ≤ e ∧
    RowBound vs (restWaves p) u e

-- The error budget per step is the one used by the three-channel grid.

private theorem row_next {vs : List Entry} {a b : Option PackedWaveRow} {u e : ℝ}
    {h : Fin 6} (hu : 0 ≤ u) (he : 0 ≤ e) (valid : ∀ v ∈ vs, v.check = true)
    (ha : RowBound vs a u e) (move : stepsOK h vs a b = true) :
    RowBound vs b (u+(gridJump h:ℝ)) (e+(waveIncrement:ℝ)) := by
  induction vs generalizing a b with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨hap, hat⟩ := ha
    simp only [stepsOK,Bool.and_eq_true] at move
    have hv := valid v (by simp)
    have hv := v.checked hv
    obtain ⟨hor, hstep⟩ := rotation_sound v.term h (v.rotations h) (by linarith only [hv.1]) (hv.2.2 h)
    refine ⟨?_, ih (fun d hd => valid d (List.mem_cons_of_mem _ hd)) hat move.2⟩
    let x := waveCodeValue (firstWave a)
    let y := phaseValue v.term u
    let R := waveCodeValue (v.rotations h)
    let T := phaseValue v.term (gridJump h)
    let z := waveCodeValue (firstWave b)
    rw [phase_add]
    change ‖z-y*T‖ ≤ _
    have hdec : z-y*T = (z-x*R)+(x-y)*R+y*(R-T) := by ring
    rw [hdec]
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_mul,norm_mul]
    have ha' := mul_le_mul hap hor (norm_nonneg _) he
    have hst := mul_le_mul (phase_norm v.term u (by linarith only [hv.1]) hu) hstep (norm_nonneg _)
      zero_le_one
    have hnew := transition_sound move.1
    change ‖z-x*R‖ ≤ _ at hnew
    change ‖x-y‖*‖R‖ ≤ _ at ha'
    change ‖y‖*‖R-T‖ ≤ _ at hst
    change _ ≤ e + ((stepError + 6/(S:ℚ):ℚ):ℝ)
    push_cast
    linarith only [ha',hst,hnew]


private def channelSums : List Entry → Option PackedWaveRow → Fin 4 → Int
  | [], _, _ => 0
  | v::vs, row, l =>
    (if v.term.degree = l then v.weight*(firstWave row).1 else 0) +
      channelSums vs (restWaves row) l

def absWeight (vs : List Entry) : ℚ :=
  ((vs.map fun v => |v.weight|).sum:ℤ)/(weightScale:ℚ)

private noncomputable def rowValue (vs : List Entry) (p : Option PackedWaveRow) (t : ℝ) : ℝ :=
  (∑ l : Fin 4, (channelSums vs p l:ℝ) * legendre l.val t)/((weightScale:ℝ)*S)

private theorem row_estimate (vs : List Entry) (p : Option PackedWaveRow) (u e t : ℝ)
    (ht : |t| ≤ 1) (hvs : ∀ v ∈ vs, v.check = true) (bound : RowBound vs p u e) :
    rowValue vs p t-(absWeight vs:ℝ)*e ≤ (vs.map (fun v => v.term.value u t)).sum := by
  have hW : 0 < (weightScale:ℝ) := by norm_num [weightScale]
  have hS : 0 < (S:ℝ) := by norm_num [scaleS]
  induction vs generalizing p with
  | nil => simp [channelSums, rowValue, absWeight]
  | cons v vs ih =>
    obtain ⟨h1,h2⟩ := bound
    have htail := ih (restWaves p) (fun a ha => hvs a (List.mem_cons_of_mem _ ha)) h2
    have hval := v.checked (hvs v (by simp))
    have hcoef : (v.term.coefficient:ℝ) = (v.weight:ℝ)/weightScale := by exact_mod_cast hval.2.1
    have hre := (Complex.abs_re_le_norm _).trans h1
    change |((firstWave p).1:ℝ)/S - (phaseValue v.term u).re| ≤ e at hre
    have hpoly := abs_legendre_le_one v.term.degree.val ht
    have hp := mul_le_mul hre hpoly (abs_nonneg _) ((abs_nonneg _).trans hre)
    rw [← abs_mul,mul_one] at hp
    have hw := mul_le_mul_of_nonneg_left hp (abs_nonneg (v.weight:ℝ))
    rw [← abs_mul] at hw
    have hWv := (abs_le.mp hw).2
    have hhead : (v.weight:ℝ)*((firstWave p).1:ℝ) * legendre v.term.degree.val t /
        ((weightScale:ℝ)*S) - |(v.weight:ℝ)|/weightScale*e ≤ v.term.value u t := by
      rw [phase_re] at hWv
      unfold FourTerm.value
      rw [hcoef]
      field_simp at hWv ⊢
      linarith only [hWv]
    simp only [List.map_cons,List.sum_cons]
    apply le_trans _ (add_le_add hhead htail)
    apply le_of_eq
    have hsum : (∑ l : Fin 4, (if v.term.degree = l then
        (v.weight:ℝ)*((firstWave p).1:ℝ) else 0) * legendre l.val t) =
        (v.weight:ℝ)*((firstWave p).1:ℝ)*legendre v.term.degree.val t := by
      classical
      simp [ite_mul, eq_comm]
    simp only [rowValue, channelSums, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_zero,
      add_mul, Finset.sum_add_distrib, hsum, absWeight, List.map_cons, List.sum_cons,
      Rat.cast_div, Rat.cast_intCast, Int.cast_abs]
    push_cast
    simp only [List.map_map, Function.comp_def, Rat.cast_intCast]
    ring

-- Three times the degree-three Bernstein coefficients of each Legendre polynomial
-- on the interval t = 2*x - 1, in order from x = 0 to x = 1.
private def channelBernstein (a b c d : Int) : Bernstein :=
  ⟨3*a-3*b+3*c-3*d, 3*a-b-3*c+9*d, 3*a+b-3*c-9*d, 3*a+3*b+3*c+3*d⟩

private theorem channelBernstein_value (a b c d : Int) (x : ℝ) :
    (channelBernstein a b c d).value x =
      3*(a*legendre 0 (2*x-1)+b*legendre 1 (2*x-1)+
        c*legendre 2 (2*x-1)+d*legendre 3 (2*x-1)) := by
  simp only [channelBernstein, Bernstein.value, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, legendre_zero, legendre_one, legendre_two, legendre_three]
  ring

private def fastEndpoint (κ penalty err total : ℚ) (z : Fin 4 → Int) : Bool :=
  let target := 3*((weightScale:ℚ)*S)*(penalty+err*total-(1-κ)/2)
  (channelBernstein (z 0) (z 1) (z 2) (z 3)).check ⌈target⌉ 16

private theorem fastEndpoint_sound (κ pen e : ℚ) (vs : List Entry) (p : Option PackedWaveRow)
    (valid : ∀ v ∈ vs, v.check = true) (u t : ℝ) (ht : |t| ≤ 1)
    (bound : RowBound vs p u e)
    (check : fastEndpoint κ pen e (absWeight vs) (channelSums vs p) = true) :
    (pen:ℝ) ≤ (1-(κ:ℝ))/2 + (vs.map (fun v => v.term.value u t)).sum := by
  let den := (weightScale:ℝ)*S
  have hden : 0 < den := by norm_num [den, weightScale, scaleS]
  let x := (t+1)/2
  have ht' : 2*x-1 = t := by dsimp [x]; ring
  have hx : x ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    constructor <;> dsimp [x] <;> linarith
  unfold fastEndpoint at check
  have h := Bernstein.check_sound hx check
  rw [channelBernstein_value, ht'] at h
  have hceil := Int.le_ceil (3*((weightScale:ℚ)*S)*(pen+e*absWeight vs-(1-κ)/2))
  have hceil' : 3*den*((pen:ℝ)+e*(absWeight vs:ℝ)-(1-(κ:ℝ))/2) ≤
      ((⌈3*((weightScale:ℚ)*S)*(pen+e*absWeight vs-(1-κ)/2)⌉ : Int):ℝ) := by
    dsimp [den]
    exact_mod_cast hceil
  have he := hceil'.trans h
  have hrow := row_estimate vs p u e t ht valid bound
  have hv : den * rowValue vs p t =
      (channelSums vs p 0:ℝ)*legendre 0 t+(channelSums vs p 1:ℝ)*legendre 1 t+
        (channelSums vs p 2:ℝ)*legendre 2 t+(channelSums vs p 3:ℝ)*legendre 3 t := by
    unfold rowValue
    rw [Fin.sum_univ_four, mul_div_cancel₀ _ hden.ne']
    rfl
  have hlow : (pen:ℝ)+e*(absWeight vs:ℝ)-(1-(κ:ℝ))/2 ≤ rowValue vs p t := by
    apply le_of_mul_le_mul_left _ hden
    rw [hv]
    linarith only [he]
  linarith only [hrow, hlow]

private def fastRate : ℚ := 69/20

private def curvatureWeight (d : FourTerm) : ℚ :=
  |d.coefficient| * (d.rate+|d.frequency|)^2

/-- Separate the rates below and above the decay rate of the shifted dictionary. -/
def curvature : List FourTerm → ℚ × ℚ
  | [] => (0, 0)
  | d :: ds =>
    let tail := curvature ds
    if d.rate < fastRate then (curvatureWeight d + tail.1, tail.2)
    else (tail.1, curvatureWeight d + tail.2)

private def expUpper (r a : ℚ) : ℚ :=
  let e := termEstimate ⟨.mono, r, 0, 1⟩ a
  e.1 + e.2

private theorem expUpper_sound {r a : ℚ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    Real.exp (-(r:ℝ)*(a:ℝ)) ≤ (expUpper r a:ℝ) := by
  have h := (abs_le.mp (termEstimate_sound ⟨.mono, r, 0, 1⟩ a ha hr)).2
  simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, Real.cos_zero, mul_one] at h
  unfold expUpper
  push_cast
  linarith only [h]

private def localCurvature (M : ℚ × ℚ) (a : ℚ) : ℚ :=
  M.1*expUpper 2 a + M.2*expUpper fastRate a

private noncomputable def wave (r f u : ℝ) := Real.exp (-r*u)*Real.cos (f*u)
private noncomputable def wave' (r f u : ℝ) :=
  Real.exp (-r*u)*(-r*Real.cos (f*u)-f*Real.sin (f*u))
private noncomputable def wave'' (r f u : ℝ) :=
  Real.exp (-r*u)*((r^2-f^2)*Real.cos (f*u)+2*r*f*Real.sin (f*u))

private theorem wave_deriv (r f u : ℝ) :
    HasDerivAt (wave r f) (wave' r f u) u ∧ HasDerivAt (wave' r f) (wave'' r f u) u := by
  have he := ((hasDerivAt_id u).const_mul (-r)).exp
  have hc := ((hasDerivAt_id u).const_mul f).cos
  have hs := ((hasDerivAt_id u).const_mul f).sin
  constructor
  · convert he.mul hc using 1
    · rfl
    · dsimp [wave']
      ring
  · convert he.mul ((hc.const_mul (-r)).sub (hs.const_mul f)) using 1
    · rfl
    · dsimp [wave'']
      ring

private theorem wave_curvature {r f u : ℝ} (hr : 0 ≤ r) :
    |wave'' r f u| ≤ Real.exp (-r*u) * (r+|f|)^2 := by
  have hcs : |r^2-f^2| ≤ r^2+f^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg r,sq_nonneg f]
  rw [wave'', abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul hcs (Real.abs_cos_le_one (f*u)) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (f*u)) (by positivity : 0 ≤ 2*r*|f|)
  nlinarith only [h₁,h₂,sq_abs f]

private theorem compact_cell_from_endpoints (ds : List FourTerm) (κ a b : ℚ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : ∀ d ∈ ds, 2 ≤ d.rate)
    (u t : ℝ) (hu : u ∈ Set.Icc (a:ℝ) (b:ℝ)) (ht : |t| ≤ 1)
    (hL : ((localCurvature (curvature ds) a*(b-a)^2/8:ℚ):ℝ) ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value a t)).sum)
    (hH : ((localCurvature (curvature ds) a*(b-a)^2/8:ℚ):ℝ) ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value b t)).sum) :
    0 ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value u t)).sum := by
  let F (xs : List FourTerm) (u : ℝ) := (xs.map (fun d => d.value u t)).sum
  let D (xs : List FourTerm) (u : ℝ) := (xs.map (fun d =>
    ((d.coefficient:ℝ)*legendre d.degree.val t)*wave' d.rate d.frequency u)).sum
  let DD (xs : List FourTerm) (u : ℝ) := (xs.map (fun d =>
    ((d.coefficient:ℝ)*legendre d.degree.val t)*wave'' d.rate d.frequency u)).sum
  have hd (xs : List FourTerm) (x : ℝ) :
      HasDerivAt (F xs) (D xs x) x ∧ HasDerivAt (D xs) (DD xs x) x := by
    induction xs with
    | nil => simp [F,D,DD,hasDerivAt_const]
    | cons d xs ih =>
      have hv := wave_deriv d.rate d.frequency x
      have hval (z : ℝ) : d.value z t = ((d.coefficient:ℝ)*legendre d.degree.val t)*wave d.rate d.frequency z := by
        dsimp [FourTerm.value, wave]; ring
      exact ⟨by simpa only [F,D,List.map_cons,List.sum_cons,hval,Pi.add_def] using
        ((hv.1.const_mul ((d.coefficient:ℝ)*legendre d.degree.val t)).add ih.1),
        (hv.2.const_mul ((d.coefficient:ℝ)*legendre d.degree.val t)).add ih.2⟩
  have hexp2 := expUpper_sound (r := 2) (by norm_num) ha
  have hexpFast := expUpper_sound (r := fastRate) (by norm_num [fastRate]) ha
  have hbound (xs : List FourTerm) (hs : ∀ d ∈ xs, 2 ≤ d.rate) (x : ℝ) (hx : (a:ℝ) ≤ x) :
      DD xs x ≤ (localCurvature (curvature xs) a:ℝ) := by
    have hx0 := (by exact_mod_cast ha : (0:ℝ) ≤ a).trans hx
    induction xs with
    | nil => simp [DD,curvature,localCurvature]
    | cons d xs ih =>
      have hr2 : (2:ℝ) ≤ (d.rate:ℝ) := by exact_mod_cast hs d (by simp)
      have hr : 0 ≤ (d.rate:ℝ) := by linarith
      have h := wave_curvature (r := (d.rate:ℝ)) (f := (d.frequency:ℝ)) (u := x) hr
      have hP := abs_legendre_le_one d.degree.val ht
      have hcoef := mul_le_mul_of_nonneg_left hP (abs_nonneg (d.coefficient:ℝ))
      rw [mul_one] at hcoef
      have hterm := mul_le_mul hcoef h (abs_nonneg _) (abs_nonneg _)
      rw [← abs_mul, ← abs_mul] at hterm
      have hterm' : ((d.coefficient:ℝ)*legendre d.degree.val t)*wave'' d.rate d.frequency x ≤
          (curvatureWeight d:ℝ) * Real.exp (-(d.rate:ℝ)*x) := by
        apply (le_abs_self _).trans
        convert hterm using 1
        push_cast [curvatureWeight]
        ring
      have hW : (0:ℝ) ≤ curvatureWeight d := by unfold curvatureWeight; positivity
      have hdecay {r : ℝ} (hr0 : 0 ≤ r) (hrd : r ≤ d.rate) :
          Real.exp (-(d.rate:ℝ)*x) ≤ Real.exp (-r*(a:ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hrd hx0, mul_le_mul_of_nonneg_left hx hr0]
      have htail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
      by_cases hd : d.rate < fastRate
      · have hp := hterm'.trans (mul_le_mul_of_nonneg_left
          ((hdecay (by norm_num) hr2).trans (by simpa using hexp2)) hW)
        simp only [DD, List.map_cons, List.sum_cons] at htail ⊢
        simp only [curvature, ite_eq_left hd, localCurvature, Rat.cast_add, Rat.cast_mul] at htail ⊢
        linarith only [hp, htail]
      · have hfast : (fastRate:ℝ) ≤ d.rate := by exact_mod_cast le_of_not_gt hd
        have hp := hterm'.trans (mul_le_mul_of_nonneg_left
          ((hdecay (by norm_num [fastRate] : 0 ≤ (fastRate:ℝ)) hfast).trans hexpFast) hW)
        simp only [DD, List.map_cons, List.sum_cons] at htail ⊢
        simp only [curvature, ite_eq_right hd, localCurvature, Rat.cast_add, Rat.cast_mul] at htail ⊢
        linarith only [hp, htail]
  have hM : (0:ℝ) ≤ (localCurvature (curvature ds) a:ℝ) := by
    have hweights (xs : List FourTerm) : 0 ≤ (curvature xs).1 ∧ 0 ≤ (curvature xs).2 := by
      induction xs with
      | nil => simp [curvature]
      | cons d ds ih =>
        have hw : 0 ≤ curvatureWeight d := by unfold curvatureWeight; positivity
        unfold curvature
        split
        · exact ⟨add_nonneg hw ih.1, ih.2⟩
        · exact ⟨ih.1, add_nonneg hw ih.2⟩
    obtain ⟨h₁,h₂⟩ := hweights ds
    have h₃ : 0 ≤ (expUpper 2 a:ℝ) := (Real.exp_pos _).le.trans hexp2
    have h₄ : 0 ≤ (expUpper fastRate a:ℝ) := (Real.exp_pos _).le.trans hexpFast
    unfold localCurvature
    push_cast
    exact add_nonneg (mul_nonneg (by exact_mod_cast h₁) h₃)
      (mul_nonneg (by exact_mod_cast h₂) h₄)
  have hsec := secant_concavity_lower_bound (f := F ds) (f' := D ds) (f'' := DD ds)
    (by exact_mod_cast hab : (a:ℝ) ≤ b) hM
    (fun x _ => (hd ds x).1) (fun x _ => (hd ds x).2)
    (fun x hx => hbound ds hr x hx.1) u hu
  push_cast at hL hH
  change _ ≤ (1-(κ:ℝ))/2+F ds a at hL
  change _ ≤ (1-(κ:ℝ))/2+F ds b at hH
  change 0 ≤ (1-(κ:ℝ))/2+F ds u
  rcases le_total (F ds a) (F ds b) with h | h
  · rw [min_eq_left h] at hsec; linarith
  · rw [min_eq_right h] at hsec; linarith

def checkWavePath (κ total : ℚ) (M : ℚ × ℚ) (vs : List Entry)
    (finish : ℚ → ℚ → Option PackedWaveRow → Bool) (a e : ℚ)
    (p : Option PackedWaveRow) : List WaveStep → Bool
  | [] => finish a e p
  | (h,b)::xs =>
    let δ := gridJump h
    let pen := localCurvature M a*δ^2/8
    stepsOK h vs p (some b) &&
      fastEndpoint κ pen e total (channelSums vs p) &&
      fastEndpoint κ pen (e+waveIncrement) total (channelSums vs (some b)) &&
      checkWavePath κ total M vs finish (a+δ) (e+waveIncrement) (some b) xs

theorem checkWavePath_append {κ total a e b f : ℚ} {M : ℚ × ℚ} {vs : List Entry}
    {p q : Option PackedWaveRow} {xs ys : List WaveStep} {finish : ℚ → ℚ → Option PackedWaveRow → Bool}
    (h : checkWavePath κ total M vs (waveEnd b f q) a e p xs = true)
    (g : checkWavePath κ total M vs finish b f q ys = true) :
    checkWavePath κ total M vs finish a e p (xs++ys) = true := by
  induction xs generalizing a e p with
  | nil =>
    simp only [checkWavePath,waveEnd,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact g
  | cons x xs ih =>
    obtain ⟨j,c⟩ := x
    simp only [List.cons_append,checkWavePath,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2⟩

def checkWaveGrid (κ : ℚ) (vs : List Entry) (xs : List WaveStep) : Bool :=
  vs.all Entry.check &&
    checkWavePath κ (absWeight vs) (curvature (vs.map Entry.term)) vs (fun a _ _ => decide (a = 3)) 0 0 none xs

private theorem checkWaveGrid_sound (κ : ℚ) (vs : List Entry) (xs : List WaveStep)
    (check : checkWaveGrid κ vs xs = true) (u t : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 3)
    (ht : |t| ≤ 1) : 0 ≤ (1-(κ:ℝ))/2 + (vs.map (fun v => v.term.value u t)).sum := by
  simp only [checkWaveGrid,Bool.and_eq_true,List.all_eq_true] at check
  let ds := vs.map Entry.term
  have rates : ∀ d ∈ ds, 2 ≤ d.rate := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    have h := check.1 v hv
    exact (v.checked h).1
  have initial (ws : List Entry) : RowBound ws none 0 0 := by
    induction ws with
    | nil => trivial
    | cons d ws ih =>
      refine ⟨?_,ih⟩
      have hone : waveCodeValue (firstWave none) = 1 := by
        apply Complex.ext <;> norm_num [waveCodeValue,firstWave,scaleS]
      rw [hone]
      simp [phaseValue]
  suffices H : ∀ (ys : List WaveStep) (a e : ℚ) (p : Option PackedWaveRow), 0 ≤ a → 0 ≤ e →
      (a:ℝ) ≤ u → RowBound vs p a e →
      checkWavePath κ (absWeight vs) (curvature ds) vs (fun a _ _ => decide (a = 3)) a e p ys = true →
      0 ≤ (1-(κ:ℝ))/2+(vs.map (fun v => v.term.value u t)).sum by
    exact H xs 0 0 none le_rfl le_rfl (by simpa using hu.1) (by simpa using initial vs) check.2
  intro ys
  induction ys with
  | nil =>
    intro a e p ha he hα hbound h
    simp only [checkWavePath,decide_eq_true_eq] at h
    subst a
    exact (hu.2.not_ge (by simpa using hα)).elim
  | cons y ys ih =>
    obtain ⟨h,b⟩ := y
    intro a e p ha he hα bound chk
    simp only [checkWavePath,Bool.and_eq_true] at chk
    have hδ : 0 ≤ gridJump h := by unfold gridJump; positivity
    have hε : 0 ≤ waveIncrement := by
      change 0 ≤ stepError + 6/(S:ℚ)
      norm_num [stepError, scaleS]
    have bound' := row_next (by exact_mod_cast ha) (by exact_mod_cast he) check.1 bound chk.1.1.1
    have B : RowBound vs (some b) ((a+gridJump h:ℚ):ℝ) ((e+waveIncrement:ℚ):ℝ) := by
      simpa only [Rat.cast_add] using bound'
    by_cases hβ : u ≤ ((a+gridJump h:ℚ):ℝ)
    · have L := fastEndpoint_sound κ _ e vs p check.1 a t ht bound chk.1.1.2
      have R := fastEndpoint_sound κ _ (e+waveIncrement) vs (some b) check.1 _ t ht B chk.1.2
      have K := compact_cell_from_endpoints ds κ a (a+gridJump h) ha (by linarith) rates u t ⟨hα,hβ⟩ ht
        (by simpa [ds,List.map_map,Function.comp_def] using L)
        (by simpa [ds,List.map_map,Function.comp_def] using R)
      simpa [ds,List.map_map,Function.comp_def] using K
    · exact ih (a+gridJump h) (e+waveIncrement) (some b) (add_nonneg ha hδ)
        (add_nonneg he hε) (le_of_not_ge hβ) B chk.2

def tailCheck (κ : ℚ) (ds : List FourTerm) : Bool :=
  ds.all (fun d => decide (2 ≤ d.rate)) &&
    decide ((ds.map (fun d => |d.coefficient|)).sum/400 ≤ (1-κ)/2)

private theorem certified_tail (s κ : ℚ) (dictionary : List FourTerm)
    (hc : tailCheck κ (fourResidualTerms s κ dictionary) = true)
    (u t : ℝ) (hu : 3 ≤ u) (ht : |t| ≤ 1) : 0 ≤ scaledFourResidual s κ dictionary u t := by
  let ds := fourResidualTerms s κ dictionary
  change tailCheck κ ds = true at hc
  simp only [tailCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have he : Real.exp (-6) ≤ 1/400 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    rw [show (6:ℝ) = 3+3 by norm_num, Real.exp_add]
    nlinarith only [exp_three_gt_twenty, sq_nonneg (Real.exp 3-20)]
  have hd (d : FourTerm) (h : 2 ≤ d.rate) : |d.value u t| ≤ |(d.coefficient:ℝ)|/400 := by
    have h' : (2:ℝ) ≤ d.rate := by exact_mod_cast h
    have hexp : Real.exp (-(d.rate:ℝ)*u) ≤ 1/400 := by
      apply le_trans (Real.exp_le_exp.mpr _) he
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ u by linarith), hu]
    simp only [FourTerm.value, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (|(d.coefficient:ℝ)| * (1/400) * 1) * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact abs_legendre_le_one _ ht
      _ = _ := by ring
  have lower (xs : List FourTerm) (h : ∀ d ∈ xs, 2 ≤ d.rate) :
      -(((xs.map (fun d => |d.coefficient|)).sum:ℚ):ℝ)/400 ≤
        (xs.map (fun d => d.value u t)).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      have H := abs_le.mp (hd d (h d (by simp)))
      have T := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_abs]
      linarith only [H.1, T]
  have hb : (((ds.map (fun d => |d.coefficient|)).sum:ℚ):ℝ)/400 ≤ (1-(κ:ℝ))/2 := by
    exact_mod_cast hc.2
  change 0 ≤ _ + (ds.map (fun d => d.value u t)).sum
  linarith only [lower ds hc.1, hb]

structure Certificate where
  exponent : ℚ
  kappa : ℚ
  dictionary : List FourTerm
  waves : List Entry
  path : List WaveStep

def checkWaveCert (c : Certificate) : Bool :=
  tailCheck c.kappa (fourResidualTerms c.exponent c.kappa c.dictionary) &&
    decide (c.waves.map Entry.term = fourResidualTerms c.exponent c.kappa c.dictionary) &&
    checkWaveGrid c.kappa c.waves c.path

theorem checkWaveCert_sound (c : Certificate) (hc : checkWaveCert c = true)
    (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledFourResidual c.exponent c.kappa c.dictionary u t := by
  simp only [checkWaveCert,Bool.and_eq_true,decide_eq_true_eq] at hc
  by_cases h : 3 ≤ u
  · exact certified_tail _ _ _ hc.1.1 u t h ht
  · have hp := checkWaveGrid_sound _ _ _ hc.2 u t ⟨hu,lt_of_not_ge h⟩ ht
    simpa only [scaledFourResidual,← hc.1.2,List.map_map, Function.comp_def] using hp

end FourChannel
end W4Ionization.Universal
