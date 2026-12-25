module

public import FormalChemResearch.UniversalIonization.Screening.IntervalArith

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory

theorem residual_quadratic_nonneg {A B C t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hm : 0 ≤ A - B + C) (hp : 0 ≤ A + B + C)
    (hv : 0 < C → |B| ≤ 3*C → B^2 ≤ 6*C*(A-C/2)) :
    0 ≤ A + B*t + C*((3*t^2-1)/2) := by
  by_cases hc : 0 < C
  · by_cases hb : |B| ≤ 3*C
    · apply nonneg_of_mul_nonneg_right (a := 24*C) _ (by positivity)
      nlinarith only [sq_nonneg (6*C*t+2*B), hv hc hb]
    · rcases le_total 0 B with hB | hB
      · rw [abs_of_nonneg hB] at hb
        nlinarith only [hm, mul_nonneg (show 0 ≤ t+1 by linarith) (show 0 ≤ B-3*C by linarith),
          mul_nonneg hc.le (sq_nonneg (t+1))]
      · rw [abs_of_nonpos hB] at hb
        nlinarith only [hp, mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ -B-3*C by linarith),
          mul_nonneg hc.le (sq_nonneg (t-1))]
  · nlinarith only [mul_nonneg hm (sub_nonneg.mpr ht'),
        mul_nonneg hp (show 0 ≤ 1+t by linarith),
        mul_nonneg (show 0 ≤ -C by linarith)
          (mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by linarith))]

inductive Channel where
  | mono | dipole | quadrupole
  deriving DecidableEq, Repr

noncomputable def Channel.value : Channel → ℝ → ℝ
  | .mono, _ => 1
  | .dipole, t => t
  | .quadrupole, t => (3*t^2-1)/2

theorem angle_bound (l : Channel) (t : ℝ) (ht : |t| ≤ 1) : |l.value t| ≤ 1 := by
  cases l with
  | mono => simp [Channel.value]
  | dipole => exact ht
  | quadrupole =>
    rw [Channel.value, abs_le]
    have h := abs_le.mp ht
    constructor <;> nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr h.2)
      (show 0 ≤ 1+t by linarith [h.1])]

/-- After multiplication by exp(-(s-1)u), every nonconstant term has this form. -/
structure DampedTerm where
  channel : Channel
  rate : ℚ
  frequency : ℚ
  coefficient : ℚ
  deriving Repr

noncomputable def DampedTerm.value (d : DampedTerm) (u t : ℝ) : ℝ :=
  d.coefficient * Real.exp (-(d.rate:ℝ)*u) * Real.cos ((d.frequency:ℝ)*u) * d.channel.value t

def residualTerms (s κ : ℚ) (dictionary : List DampedTerm) : List DampedTerm :=
  [⟨.mono, 2*s, 0, 1/2⟩, ⟨.mono, 2*(s-1), 0, -κ/2⟩,
   ⟨.dipole, 2, 0, 1/2⟩, ⟨.dipole, 2*s+2, 0, 1/2⟩,
   ⟨.quadrupole, 4, 0, 1/2⟩, ⟨.quadrupole, 2*s+4, 0, 1/2⟩] ++
    dictionary.map (fun d => {d with rate := d.rate + (s-1), coefficient := -d.coefficient})

noncomputable def scaledResidual (s κ : ℚ) (dictionary : List DampedTerm) (u t : ℝ) : ℝ :=
  (1-(κ:ℝ))/2 + ((residualTerms s κ dictionary).map (fun d => d.value u t)).sum

def tailCheck (κ : ℚ) (ds : List DampedTerm) : Bool :=
  ds.all (fun d => decide (2 ≤ d.rate)) &&
    decide ((ds.map (fun d => |d.coefficient|)).sum/400 ≤ (1-κ)/2)

theorem certified_tail (s κ : ℚ) (dictionary : List DampedTerm)
    (hc : tailCheck κ (residualTerms s κ dictionary) = true)
    (u t : ℝ) (hu : 3 ≤ u) (ht : |t| ≤ 1) : 0 ≤ scaledResidual s κ dictionary u t := by
  let ds := residualTerms s κ dictionary
  change tailCheck κ ds = true at hc
  simp only [tailCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have he : Real.exp (-6) ≤ 1/400 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    rw [show (6:ℝ) = 3+3 by norm_num, Real.exp_add]
    nlinarith only [exp_three_gt_twenty, sq_nonneg (Real.exp 3-20)]
  have hd (d : DampedTerm) (h : 2 ≤ d.rate) : |d.value u t| ≤ |(d.coefficient:ℝ)|/400 := by
    have h' : (2:ℝ) ≤ d.rate := by exact_mod_cast h
    have hexp : Real.exp (-(d.rate:ℝ)*u) ≤ 1/400 := by
      apply le_trans (Real.exp_le_exp.mpr _) he
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ u by linarith), hu]
    simp only [DampedTerm.value, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (|(d.coefficient:ℝ)| * (1/400) * 1) * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact angle_bound _ _ ht
      _ = _ := by ring
  have lower (xs : List DampedTerm) (h : ∀ d ∈ xs, 2 ≤ d.rate) :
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

theorem secant_concavity_lower_bound {f f' f'' : ℝ → ℝ} {a b M2 : ℝ}
    (hab : a ≤ b) (hM2 : 0 ≤ M2)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, f'' x ≤ M2) :
    ∀ t ∈ Set.Icc a b, min (f a) (f b) - M2*(b-a)^2/8 ≤ f t := by
  let g x := f x - M2/2*(x-a)*(x-b)
  let g' x := f' x - M2/2*((x-a)+(x-b))
  have hg x (hx : x ∈ Set.Icc a b) : HasDerivAt g (g' x) x := by
    dsimp [g,g']
    convert (hf x hx).sub ((((hasDerivAt_id x).sub_const a).const_mul (M2/2)).mul
      ((hasDerivAt_id x).sub_const b)) using 1
    · rfl
    · dsimp; ring
  have hg' x (hx : x ∈ Set.Icc a b) : HasDerivAt g' (f'' x - M2) x := by
    dsimp [g']
    convert (hf' x hx).sub ((((hasDerivAt_id x).sub_const a).add
      ((hasDerivAt_id x).sub_const b)).const_mul (M2/2)) using 1
    · rfl
    · ring
  have hc : ConcaveOn ℝ (Set.Icc a b) g := concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc a b) (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hg' x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonpos.mpr (hbound x (interior_subset hx)))
  intro t ht
  have h := hc.min_le_of_mem_Icc (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) ht
  simp only [g,sub_self,mul_zero,zero_mul,sub_zero] at h
  nlinarith only [h, mul_nonneg hM2 (sq_nonneg (2*t-a-b))]

def rationalBounds (cosine : Bool) (x : ℚ) : ℚ × ℚ :=
  if 4*x.num.natAbs ≤ 2^20*x.den then
    let h := if cosine then cosFixed x.num x.den else expFixed x.num x.den
    (if cosine then (h.1:ℚ)/scaleS else max 0 ((h.1:ℚ)/scaleS), (h.2:ℚ)/scaleS)
  else if cosine then (-1,1) else (0,1)

private theorem rationalBounds_sound (b : Bool) (x : ℚ) (hx : b = false → x ≤ 0) :
    let v := if b then Real.cos (x:ℝ) else Real.exp (x:ℝ)
    ((rationalBounds b x).1:ℝ) ≤ v ∧ v ≤ ((rationalBounds b x).2:ℝ) := by
  have hd : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  by_cases hf : 4*x.num.natAbs ≤ 2^20*x.den
  · have hf' : 4*x.num.natAbs ≤ 2^20*(x.den:ℤ).toNat := by simpa using hf
    cases b
    · have h := expFixed_sound x.num _ hd hf'
      simp only [rationalBounds, ite_eq_left hf, Bool.false_eq_true, ite_false, Rat.cast_max,
        Rat.cast_zero, Rat.cast_div, Rat.cast_intCast, Rat.cast_def x]
      exact ⟨max_le (Real.exp_pos _).le h.1, h.2⟩
    · simpa only [rationalBounds, ite_eq_left hf, ite_true, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_def x, Int.cast_natCast] using cosFixed_sound x.num _ hd hf'
  · cases b
    · simp only [rationalBounds, ite_eq_right hf, Bool.false_eq_true, ite_false, Rat.cast_zero, Rat.cast_one]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by exact_mod_cast hx rfl)⟩
    · simp only [rationalBounds, ite_eq_right hf, ite_true, Rat.cast_neg, Rat.cast_one]
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

def termEstimate (d : DampedTerm) (u : ℚ) : ℚ × ℚ :=
  let e := rationalBounds false (-d.rate*u)
  let c := rationalBounds true (d.frequency*u)
  (d.coefficient*e.1*c.1, |d.coefficient| *((e.2-e.1)+(c.2-c.1)))

theorem termEstimate_sound (d : DampedTerm) (u : ℚ)
    (hu : 0 ≤ u) (hd : 0 ≤ d.rate) :
    |(d.coefficient:ℝ)*Real.exp (-(d.rate:ℝ)*(u:ℝ))*Real.cos ((d.frequency:ℝ)*(u:ℝ)) -
      ((termEstimate d u).1:ℝ)| ≤ ((termEstimate d u).2:ℝ) := by
  let e := rationalBounds false (-d.rate*u)
  let c := rationalBounds true (d.frequency*u)
  let E := Real.exp (-(d.rate:ℝ)*(u:ℝ))
  let C := Real.cos ((d.frequency:ℝ)*(u:ℝ))
  have hE : (e.1:ℝ) ≤ E ∧ E ≤ (e.2:ℝ) := by
    simpa [e, E] using rationalBounds_sound false (-d.rate*u) (by intro _; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hu)
  have hC : (c.1:ℝ) ≤ C ∧ C ≤ (c.2:ℝ) := by
    simpa [c, C] using rationalBounds_sound true (d.frequency*u) (by simp)
  have epos : 0 ≤ e.1 := by
    dsimp [e, rationalBounds]
    split
    · exact le_max_left _ _
    · decide
  have ele : (e.1:ℝ) ≤ 1 := hE.1.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg_nonpos.mpr hd) (by exact_mod_cast hu)))
  have hdiff : |E*C-(e.1:ℝ)*(c.1:ℝ)| ≤ ((e.2:ℝ)-e.1)+((c.2:ℝ)-c.1) := by
    rw [show E*C-(e.1:ℝ)*(c.1:ℝ) = (E-e.1)*C+e.1*(C-c.1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hE.1),
      abs_of_nonneg (show (0:ℝ) ≤ e.1 by exact_mod_cast epos), abs_of_nonneg (sub_nonneg.mpr hC.1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hE.1)
        (sub_nonneg.mpr (Real.abs_cos_le_one ((d.frequency:ℝ)*(u:ℝ)))),
      mul_nonneg (sub_nonneg.mpr ele) (sub_nonneg.mpr hC.1), hE.2, hC.2]
  change |(d.coefficient:ℝ)*E*C-((d.coefficient*e.1*c.1:ℚ):ℝ)| ≤
    ((|d.coefficient| *((e.2-e.1)+(c.2-c.1)):ℚ):ℝ)
  push_cast
  rw [show (d.coefficient:ℝ)*E*C-(d.coefficient:ℝ)*(e.1:ℝ)*(c.1:ℝ) =
       (d.coefficient:ℝ)*(E*C-(e.1:ℝ)*(c.1:ℝ)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)

structure Ordinates where
  a : ℚ
  b : ℚ
  c : ℚ
  err : ℚ

def estimateAt (u : ℚ) : List DampedTerm → Ordinates
  | [] => ⟨0,0,0,0⟩
  | d :: ds =>
    let v := estimateAt u ds
    let (m,e) := termEstimate d u
    match d.channel with
    | .mono => {v with a := v.a+m, err := v.err+e}
    | .dipole => {v with b := v.b+m, err := v.err+e}
    | .quadrupole => {v with c := v.c+m, err := v.err+e}

noncomputable def Ordinates.eval (v : Ordinates) (t : ℝ) : ℝ :=
  v.a+(v.b:ℝ)*t+(v.c:ℝ)*((3*t^2-1)/2)

set_option autoImplicit true
private theorem estimateAt_sound (ds : List DampedTerm) (u : ℚ) (hu : 0 ≤ u)
    (ht : |t| ≤ 1) (hr : ∀ d ∈ ds, 0 ≤ d.rate) :
    (estimateAt u ds).eval t - ((estimateAt u ds).err:ℝ) ≤ (ds.map (fun d => d.value u t)).sum := by
  induction ds with
  | nil => simp [estimateAt, Ordinates.eval]
  | cons d ds ih =>
    have hh := termEstimate_sound d u hu (hr d (by simp))
    have he := mul_le_mul hh (angle_bound d.channel t ht) (abs_nonneg _) (le_trans (abs_nonneg _) hh)
    rw [mul_one, ← abs_mul] at he
    have ht' := ih (fun e he => hr e (List.mem_cons_of_mem _ he))
    have h := (abs_le.mp he).1
    simp only [List.map_cons, List.sum_cons, DampedTerm.value] at ht' ⊢
    cases hch : d.channel <;>
      simp only [hch, estimateAt, Ordinates.eval, Channel.value, Rat.cast_add, mul_one] at h ht' ⊢ <;>
      linarith only [h, ht']

def vertexCheck (a b c : ℚ) : Bool := decide
  (0 ≤ a-b+c ∧ 0 ≤ a+b+c ∧ (0 < c → |b| ≤ 3*c → b^2 ≤ 6*c*(a-c/2)))

theorem vertexCheck_sound {a b c : ℚ} (h : vertexCheck a b c = true)
    (ht : |t| ≤ 1) : 0 ≤ (a:ℝ)+(b:ℝ)*t+(c:ℝ)*((3*t^2-1)/2) := by
  simp only [vertexCheck, decide_eq_true_eq] at h
  apply residual_quadratic_nonneg (abs_le.mp ht).1 (abs_le.mp ht).2
  · exact_mod_cast h.1
  · exact_mod_cast h.2.1
  · intro hc hb
    exact_mod_cast h.2.2 (by exact_mod_cast hc) (by exact_mod_cast hb)

def curvature (ds : List DampedTerm) : ℚ :=
  (ds.map (fun d => |d.coefficient| *(d.rate+|d.frequency|)^2)).sum

def endpointCheck (κ : ℚ) (ds : List DampedTerm) (u penalty : ℚ) : Bool :=
  let v := estimateAt u ds
  vertexCheck ((1-κ)/2+v.a-v.err-penalty) v.b v.c

private theorem endpoint_sound (κ : ℚ) (ds : List DampedTerm) (u p : ℚ) (hu : 0 ≤ u)
    (hr : ∀ d ∈ ds, 0 ≤ d.rate) (h : endpointCheck κ ds u p = true) (ht : |t| ≤ 1) :
    (p:ℝ) ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value u t)).sum := by
  let v := estimateAt u ds
  have hq := vertexCheck_sound h ht
  change 0 ≤ (((1-κ)/2+v.a-v.err-p:ℚ):ℝ)+(v.b:ℝ)*t+(v.c:ℝ)*((3*t^2-1)/2) at hq
  have he := estimateAt_sound ds u hu ht hr
  change v.eval t - (v.err:ℝ) ≤ _ at he
  dsimp [Ordinates.eval] at he
  push_cast at hq
  linarith only [hq,he]

noncomputable def wave (r f u : ℝ) := Real.exp (-r*u)*Real.cos (f*u)
noncomputable def wave' (r f u : ℝ) :=
  Real.exp (-r*u)*(-r*Real.cos (f*u)-f*Real.sin (f*u))
noncomputable def wave'' (r f u : ℝ) :=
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

private theorem wave_curvature {r f u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    |wave'' r f u| ≤ (r+|f|)^2 := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hu)
  have hcs : |r^2-f^2| ≤ r^2+f^2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg r,sq_nonneg f]
  rw [wave'', abs_mul, abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  rw [one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul hcs (Real.abs_cos_le_one (f*u)) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (f*u)) (by positivity : 0 ≤ 2*r*|f|)
  nlinarith only [h₁,h₂,sq_abs f]

theorem compact_cell_from_endpoints (ds : List DampedTerm) (κ a b : ℚ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : ∀ d ∈ ds, 0 ≤ d.rate)
    (u t : ℝ) (hu : u ∈ Set.Icc (a:ℝ) (b:ℝ)) (ht : |t| ≤ 1)
    (hL : ((curvature ds*(b-a)^2/8:ℚ):ℝ) ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value a t)).sum)
    (hH : ((curvature ds*(b-a)^2/8:ℚ):ℝ) ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value b t)).sum) :
    0 ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value u t)).sum := by
  let F (xs : List DampedTerm) (u : ℝ) := (xs.map (fun d => d.value u t)).sum
  let D (xs : List DampedTerm) (u : ℝ) := (xs.map (fun d =>
    ((d.coefficient:ℝ)*d.channel.value t)*wave' d.rate d.frequency u)).sum
  let DD (xs : List DampedTerm) (u : ℝ) := (xs.map (fun d =>
    ((d.coefficient:ℝ)*d.channel.value t)*wave'' d.rate d.frequency u)).sum
  have hd (xs : List DampedTerm) (x : ℝ) :
      HasDerivAt (F xs) (D xs x) x ∧ HasDerivAt (D xs) (DD xs x) x := by
    induction xs with
    | nil => simp [F,D,DD,hasDerivAt_const]
    | cons d xs ih =>
      have hv := wave_deriv d.rate d.frequency x
      have hval (z : ℝ) : d.value z t = ((d.coefficient:ℝ)*d.channel.value t)*wave d.rate d.frequency z := by
        dsimp [DampedTerm.value, wave]; ring
      exact ⟨by simpa only [F,D,List.map_cons,List.sum_cons,hval,Pi.add_def] using
        ((hv.1.const_mul ((d.coefficient:ℝ)*d.channel.value t)).add ih.1),
        (hv.2.const_mul ((d.coefficient:ℝ)*d.channel.value t)).add ih.2⟩
  have hbound (xs : List DampedTerm) (hs : ∀ d ∈ xs, 0 ≤ d.rate) (x : ℝ) (hx : 0 ≤ x) :
      DD xs x ≤ (curvature xs:ℝ) := by
    induction xs with
    | nil => simp [DD,curvature]
    | cons d xs ih =>
      have h := wave_curvature (r := (d.rate:ℝ)) (f := (d.frequency:ℝ)) (by exact_mod_cast hs d (by simp)) hx
      have he := angle_bound d.channel t ht
      have h₁ := mul_le_mul_of_nonneg_left he (abs_nonneg (d.coefficient:ℝ))
      rw [mul_one] at h₁
      have h₂ := mul_le_mul h₁ h (abs_nonneg _) (abs_nonneg _)
      rw [← abs_mul, ← abs_mul] at h₂
      simpa only [DD,curvature,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,
        Rat.cast_pow,Rat.cast_abs] using
        add_le_add ((le_abs_self _).trans h₂) (ih (fun e he => hs e (List.mem_cons_of_mem _ he)))
  have hM : (0:ℚ) ≤ curvature ds := List.sum_nonneg (by simp; intros; positivity)
  have hsec := secant_concavity_lower_bound (f := F ds) (f' := D ds) (f'' := DD ds)
    (by exact_mod_cast hab : (a:ℝ) ≤ b) (by exact_mod_cast hM : (0:ℝ) ≤ curvature ds)
    (fun x _ => (hd ds x).1) (fun x _ => (hd ds x).2)
    (fun x hx => hbound ds hr x ((by exact_mod_cast ha : (0:ℝ) ≤ a).trans hx.1)) u hu
  push_cast at hL hH
  change _ ≤ (1-(κ:ℝ))/2+F ds a at hL
  change _ ≤ (1-(κ:ℝ))/2+F ds b at hH
  change 0 ≤ (1-(κ:ℝ))/2+F ds u
  rcases le_total (F ds a) (F ds b) with h | h
  · rw [min_eq_left h] at hsec; linarith
  · rw [min_eq_right h] at hsec; linarith

private theorem compact_cell (ds : List DampedTerm) (κ a b : ℚ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : ∀ d ∈ ds, 0 ≤ d.rate)
    (hl : endpointCheck κ ds a (curvature ds*(b-a)^2/8) = true)
    (hh : endpointCheck κ ds b (curvature ds*(b-a)^2/8) = true)
    (u t : ℝ) (hu : u ∈ Set.Icc (a:ℝ) (b:ℝ)) (ht : |t| ≤ 1) :
    0 ≤ (1-(κ:ℝ))/2+(ds.map (fun d => d.value u t)).sum := by
  exact compact_cell_from_endpoints ds κ a b ha hab hr u t hu ht
    (endpoint_sound κ ds a _ ha hr hl ht) (endpoint_sound κ ds b _ (ha.trans hab) hr hh ht)

/-- Successive rational knots, with 0 implicit and 3 required as the final knot. -/
def checkCells (κ : ℚ) (ds : List DampedTerm) (M stop a : ℚ) : List ℚ → Bool
  | [] => decide (a = stop)
  | b :: bs =>
    let p := M*(b-a)^2/8
    decide (a ≤ b) && endpointCheck κ ds a p && endpointCheck κ ds b p && checkCells κ ds M stop b bs

theorem checkCells_append {κ M a b c : ℚ} {ds : List DampedTerm} {xs ys : List ℚ}
    (h : checkCells κ ds M b a xs = true) (g : checkCells κ ds M c b ys = true) :
    checkCells κ ds M c a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [checkCells,decide_eq_true_eq] at h
    simpa [h] using g
  | cons x xs ih =>
    simp only [List.cons_append,checkCells,Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

structure TaylorCertificate where
  exponent : ℚ
  kappa : ℚ
  dictionary : List DampedTerm
  knots : List ℚ

def checkTaylorCert (c : TaylorCertificate) : Bool :=
  let ds := residualTerms c.exponent c.kappa c.dictionary
  tailCheck c.kappa ds && checkCells c.kappa ds (curvature ds) 3 0 c.knots

theorem checkTaylorCert_sound {c : TaylorCertificate} (h : checkTaylorCert c = true)
    (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual c.exponent c.kappa c.dictionary u t := by
  let ds := residualTerms c.exponent c.kappa c.dictionary
  change (tailCheck c.kappa ds && checkCells c.kappa ds (curvature ds) 3 0 c.knots) = true at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  by_cases hu3 : 3 ≤ u
  · exact certified_tail _ _ _ h₁ u t hu3 ht
  have hr : ∀ d ∈ ds, 0 ≤ d.rate := by
    simp only [tailCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h₁
    exact fun d hd => (by norm_num : (0:ℚ) ≤ 2).trans (h₁.1 d hd)
  suffices H : ∀ (xs : List ℚ) (a : ℚ), 0 ≤ a → (a:ℝ) ≤ u →
      checkCells c.kappa ds (curvature ds) 3 a xs = true →
      0 ≤ scaledResidual c.exponent c.kappa c.dictionary u t by
    exact H c.knots 0 le_rfl (by simpa using hu) h₂
  intro xs
  induction xs with
  | nil =>
    intro a _ hα hc
    simp only [checkCells,decide_eq_true_eq] at hc
    subst a
    norm_num at hα
    exact (hu3 hα).elim
  | cons b xs ih =>
    intro a ha hα hc
    simp only [checkCells,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hb : u ≤ b
    · exact compact_cell ds c.kappa a b ha hc.1.1.1 hr hc.1.1.2 hc.1.2 u t ⟨hα,hb⟩ ht
    · exact ih b (ha.trans hc.1.1.1) (le_of_not_ge hb) hc.2

end AtomicIonization.Universal
