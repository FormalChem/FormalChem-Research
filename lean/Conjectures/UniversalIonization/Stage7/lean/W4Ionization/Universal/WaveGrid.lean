import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.ResidualArith

namespace W4Ionization.Universal

deriving instance DecidableEq for DampedTerm

abbrev WaveCode := Int × Int

private abbrev S := scaleS
private def weightScale : Int := 2000000000

private noncomputable def waveCodeValue (v : WaveCode) : ℂ :=
  ⟨(v.1:ℝ)/S,(v.2:ℝ)/S⟩

private noncomputable def phaseValue (d : DampedTerm) (u : ℝ) : ℂ :=
  Complex.exp ((⟨-(d.rate:ℝ), (d.frequency:ℝ)⟩ : ℂ)*(u:ℂ))

private theorem phase_re (d : DampedTerm) (u : ℝ) :
    (phaseValue d u).re = Real.exp (-(d.rate:ℝ)*u)*Real.cos ((d.frequency:ℝ)*u) := by
  simp [phaseValue, Complex.exp_re, Complex.mul_re,Complex.mul_im]

private theorem phase_im (d : DampedTerm) (u : ℝ) :
    (phaseValue d u).im = Real.exp (-(d.rate:ℝ)*u)*Real.sin ((d.frequency:ℝ)*u) := by
  simp [phaseValue, Complex.exp_im, Complex.mul_re,Complex.mul_im]

private theorem phase_norm (d : DampedTerm) (u : ℝ) (hr : 0 ≤ d.rate) (hu : 0 ≤ u) :
    ‖phaseValue d u‖ ≤ 1 := by
  simp only [phaseValue, Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg_nonpos.mpr hr) hu

private theorem phase_add (d : DampedTerm) (a b : ℝ) :
    phaseValue d (a+b) = phaseValue d a * phaseValue d b := by
  simp only [phaseValue, Complex.ofReal_add, mul_add, Complex.exp_add]

def gridJump (i : Fin 6) : ℚ := (3*2^i.val:ℚ)/8192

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

def goodRotation (d : DampedTerm) (h : Fin 6) (v : WaveCode) : Bool :=
  let r := d.rate*gridJump h
  let f := d.frequency*gridJump h
  decide (v.1^2+v.2^2 ≤ S^2 ∧ componentError r f ((v.1:ℚ)/S) +
    componentError r (halfPi-f) ((v.2:ℚ)/S) + piError ≤ stepError)

private theorem rotation_sound (d : DampedTerm) (h : Fin 6) (v : WaveCode)
    (hr : 0 ≤ d.rate) (hv : goodRotation d h v = true) :
    ‖waveCodeValue v‖ ≤ 1 ∧ ‖waveCodeValue v-phaseValue d (gridJump h)‖ ≤ (stepError:ℝ) := by
  let r := d.rate*gridJump h
  let f := d.frequency*gridJump h
  have hδ : 0 ≤ gridJump h := by unfold gridJump; positivity
  have hrad : 0 ≤ r := mul_nonneg hr hδ
  simp only [goodRotation,decide_eq_true_eq] at hv
  constructor
  · have hi : (v.1:ℝ)^2+(v.2:ℝ)^2 ≤ (S:ℝ)^2 := by exact_mod_cast hv.1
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
      exact_mod_cast hv.2
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im,phase_re,phase_im,waveCodeValue]
    push_cast at he hj
    have hj' := (abs_sub_le ((v.2:ℝ)/S) (Real.exp (-(r:ℝ))*Real.cos ((halfPi:ℝ)-(f:ℝ)))
      (Real.exp (-(r:ℝ))*Real.sin (f:ℝ))).trans (add_le_add hj htr)
    dsimp [r,f] at he hj' hsum
    push_cast at he hj'
    simp only [neg_mul] at ⊢
    linarith only [he,hj',hsum]

structure WaveEntry where
  term : DampedTerm
  weight : Int
  rotations : Fin 6 → WaveCode

def WaveEntry.check (v : WaveEntry) : Bool :=
  decide (0 ≤ v.term.rate ∧ v.term.coefficient = (v.weight:ℚ)/weightScale ∧
    ∀ h, goodRotation v.term h (v.rotations h) = true)

structure PackedWaveRow where
  re : Nat
  im : Nat
  deriving DecidableEq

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

private def stepsOK (h : Fin 6) : List WaveEntry → Option PackedWaveRow → Option PackedWaveRow → Bool
  | [], _, _ => true
  | v::vs, a, b => transition (firstWave a) (firstWave b) (v.rotations h) &&
    stepsOK h vs (restWaves a) (restWaves b)

private def RowBound : List WaveEntry → Option PackedWaveRow → ℝ → ℝ → Prop
  | [], _, _, _ => True
  | v::vs, p, u, e => ‖waveCodeValue (firstWave p)-phaseValue v.term u‖ ≤ e ∧
    RowBound vs (restWaves p) u e

def waveIncrement : ℚ := stepError + 6/(S:ℚ)

private theorem row_next {vs : List WaveEntry} {a b : Option PackedWaveRow} {u e : ℝ}
    {h : Fin 6} (hu : 0 ≤ u) (he : 0 ≤ e) (valid : ∀ v ∈ vs, v.check = true)
    (ha : RowBound vs a u e) (move : stepsOK h vs a b = true) :
    RowBound vs b (u+(gridJump h:ℝ)) (e+(waveIncrement:ℝ)) := by
  induction vs generalizing a b with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨hap, hat⟩ := ha
    simp only [stepsOK,Bool.and_eq_true] at move
    have hv := valid v (by simp)
    simp only [WaveEntry.check,decide_eq_true_eq] at hv
    obtain ⟨hor, hstep⟩ := rotation_sound v.term h (v.rotations h) hv.1 (hv.2.2 h)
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
    have hst := mul_le_mul (phase_norm v.term u hv.1 hu) hstep (norm_nonneg _)
      zero_le_one
    have hnew := transition_sound move.1
    change ‖z-x*R‖ ≤ _ at hnew
    change ‖x-y‖*‖R‖ ≤ _ at ha'
    change ‖y‖*‖R-T‖ ≤ _ at hst
    push_cast [waveIncrement]
    linarith only [ha',hst,hnew]

private structure ChannelSums where
  a : Int
  b : Int
  c : Int

private def channelSums : List WaveEntry → Option PackedWaveRow → ChannelSums
  | [], _ => ⟨0,0,0⟩
  | v::vs, row =>
    let tail := channelSums vs (restWaves row)
    let w := v.weight*(firstWave row).1
    match v.term.channel with
    | .mono => {tail with a := w+tail.a}
    | .dipole => {tail with b := w+tail.b}
    | .quadrupole => {tail with c := w+tail.c}

def absWeight (vs : List WaveEntry) : ℚ :=
  ((vs.map fun v => |v.weight|).sum:ℤ)/ (weightScale:ℚ)

private noncomputable def ChannelSums.val (z : ChannelSums) (t : ℝ) : ℝ :=
  ((z.a:ℝ)+z.b*t+z.c*((3*t^2-1)/2))/((weightScale:ℝ)*S)

private theorem row_estimate (vs : List WaveEntry) (p : Option PackedWaveRow) (u e t : ℝ)
    (ht : |t| ≤ 1) (hvs : ∀ v ∈ vs, v.check = true) (bound : RowBound vs p u e) :
    (channelSums vs p).val t-(absWeight vs:ℝ)*e ≤
      (vs.map (fun v => v.term.value u t)).sum := by
  have hW : 0 < (weightScale:ℝ) := by norm_num [weightScale]
  have hS : 0 < (S:ℝ) := by norm_num [scaleS]
  induction vs generalizing p with
  | nil => simp [channelSums,ChannelSums.val,absWeight]
  | cons v vs ih =>
    obtain ⟨h1,h2⟩ := bound
    have htail := ih (restWaves p) (fun a ha => hvs a (List.mem_cons_of_mem _ ha)) h2
    have hval := hvs v (by simp)
    simp only [WaveEntry.check,decide_eq_true_eq] at hval
    have hcoef : (v.term.coefficient:ℝ) = (v.weight:ℝ)/weightScale := by exact_mod_cast hval.2.1
    have hre := (Complex.abs_re_le_norm _).trans h1
    change |((firstWave p).1:ℝ)/S - (phaseValue v.term u).re| ≤ e at hre
    have hpoly := angle_bound v.term.channel t ht
    have hp := mul_le_mul hre hpoly (abs_nonneg _) ((abs_nonneg _).trans hre)
    rw [← abs_mul,mul_one] at hp
    have hw := mul_le_mul_of_nonneg_left hp (abs_nonneg (v.weight:ℝ))
    rw [← abs_mul] at hw
    have hWv := (abs_le.mp hw).2
    have hhead : (v.weight:ℝ)*((firstWave p).1:ℝ) * v.term.channel.value t /
        ((weightScale:ℝ)*S) - |(v.weight:ℝ)|/weightScale*e ≤ v.term.value u t := by
      rw [phase_re] at hWv
      unfold DampedTerm.value
      rw [hcoef]
      field_simp at hWv ⊢
      linarith only [hWv]
    simp only [List.map_cons,List.sum_cons]
    apply le_trans _ (add_le_add hhead htail)
    apply le_of_eq
    cases hc : v.term.channel <;>
      simp only [channelSums,hc,ChannelSums.val,absWeight, List.map_cons,List.sum_cons,
        Int.cast_add,Int.cast_mul, Int.cast_abs, Rat.cast_div,Rat.cast_add,Rat.cast_abs,Rat.cast_intCast,Channel.value] <;> ring

private def fastEndpoint (κ penalty err total : ℚ) (z : ChannelSums) : Bool :=
  let den := (weightScale:ℚ)*S
  vertexCheck ((1-κ)/2 + (z.a:ℚ)/den - err*total - penalty) ((z.b:ℚ)/den) ((z.c:ℚ)/den)

private theorem fastEndpoint_sound (κ pen e : ℚ) (vs : List WaveEntry) (p : Option PackedWaveRow)
    (valid : ∀ v ∈ vs, v.check = true) (u t : ℝ) (ht : |t| ≤ 1)
    (bound : RowBound vs p u e)
    (check : fastEndpoint κ pen e (absWeight vs) (channelSums vs p) = true) :
    (pen:ℝ) ≤ (1-(κ:ℝ))/2 + (vs.map (fun v => v.term.value u t)).sum := by
  have h := vertexCheck_sound check ht
  have hb := row_estimate vs p u e t ht valid bound
  let z := channelSums vs p
  let d := (weightScale:ℝ)*S
  change 0 ≤ (((1-κ)/2+(z.a:ℚ)/((weightScale:ℚ)*S)-e*absWeight vs-pen:ℚ):ℝ)+
    (((z.b:ℚ)/((weightScale:ℚ)*S):ℚ):ℝ)*t+(((z.c:ℚ)/((weightScale:ℚ)*S):ℚ):ℝ)*((3*t^2-1)/2) at h
  push_cast at h
  change ((z.a:ℝ)+z.b*t+z.c*((3*t^2-1)/2))/d- _ ≤ _ at hb
  rw [add_div,add_div] at hb
  dsimp [d] at hb
  simp only [div_eq_mul_inv] at h hb
  linarith only [h,hb]

abbrev WaveStep := Fin 6 × PackedWaveRow

def checkWavePath (κ M total : ℚ) (vs : List WaveEntry)
    (finish : ℚ → ℚ → Option PackedWaveRow → Bool) (a e : ℚ)
    (p : Option PackedWaveRow) : List WaveStep → Bool
  | [] => finish a e p
  | (h,b)::xs =>
    let δ := gridJump h
    let pen := M*δ^2/8
    stepsOK h vs p (some b) &&
      fastEndpoint κ pen e total (channelSums vs p) &&
      fastEndpoint κ pen (e+waveIncrement) total (channelSums vs (some b)) &&
      checkWavePath κ M total vs finish (a+δ) (e+waveIncrement) (some b) xs

def waveEnd (a e : ℚ) (p : Option PackedWaveRow) (b f : ℚ) (q : Option PackedWaveRow) : Bool :=
  decide (b = a ∧ f = e ∧ q = p)

theorem checkWavePath_append {κ M total a e b f : ℚ} {vs : List WaveEntry}
    {p q : Option PackedWaveRow} {xs ys : List WaveStep} {finish : ℚ → ℚ → Option PackedWaveRow → Bool}
    (h : checkWavePath κ M total vs (waveEnd b f q) a e p xs = true)
    (g : checkWavePath κ M total vs finish b f q ys = true) :
    checkWavePath κ M total vs finish a e p (xs++ys) = true := by
  induction xs generalizing a e p with
  | nil =>
    simp only [checkWavePath,waveEnd,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact g
  | cons x xs ih =>
    obtain ⟨j,c⟩ := x
    simp only [List.cons_append,checkWavePath,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2⟩

def checkWaveGrid (κ : ℚ) (vs : List WaveEntry) (xs : List WaveStep) : Bool :=
  vs.all WaveEntry.check &&
    checkWavePath κ (curvature (vs.map WaveEntry.term)) (absWeight vs) vs (fun a _ _ => decide (a = 3)) 0 0 none xs

theorem checkWaveGrid_sound (κ : ℚ) (vs : List WaveEntry) (xs : List WaveStep)
    (check : checkWaveGrid κ vs xs = true) (u t : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 3)
    (ht : |t| ≤ 1) : 0 ≤ (1-(κ:ℝ))/2 + (vs.map (fun v => v.term.value u t)).sum := by
  simp only [checkWaveGrid,Bool.and_eq_true,List.all_eq_true] at check
  let ds := vs.map WaveEntry.term
  have rates : ∀ d ∈ ds, 0 ≤ d.rate := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    have h := check.1 v hv
    simp only [WaveEntry.check,decide_eq_true_eq] at h
    exact h.1
  have initial (ws : List WaveEntry) : RowBound ws none 0 0 := by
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
      checkWavePath κ (curvature ds) (absWeight vs) vs (fun a _ _ => decide (a = 3)) a e p ys = true →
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
    have hε : 0 ≤ waveIncrement := by norm_num [waveIncrement,stepError,scaleS]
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

structure WaveCertificate where
  exponent : ℚ
  kappa : ℚ
  dictionary : List DampedTerm
  waves : List WaveEntry
  path : List WaveStep

def checkWaveCert (c : WaveCertificate) : Bool :=
  tailCheck c.kappa (residualTerms c.exponent c.kappa c.dictionary) &&
    decide (c.waves.map WaveEntry.term = residualTerms c.exponent c.kappa c.dictionary) &&
    checkWaveGrid c.kappa c.waves c.path

theorem checkWaveCert_sound (c : WaveCertificate) (hc : checkWaveCert c = true)
    (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual c.exponent c.kappa c.dictionary u t := by
  simp only [checkWaveCert,Bool.and_eq_true,decide_eq_true_eq] at hc
  by_cases h : 3 ≤ u
  · exact certified_tail _ _ _ hc.1.1 u t h ht
  · have hp := checkWaveGrid_sound _ _ _ hc.2 u t ⟨hu,lt_of_not_ge h⟩ ht
    simpa only [scaledResidual,← hc.1.2,List.map_map, Function.comp_def] using hp

end W4Ionization.Universal
