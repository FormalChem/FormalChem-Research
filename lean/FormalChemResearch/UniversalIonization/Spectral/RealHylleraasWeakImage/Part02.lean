module

public import FormalChemResearch.UniversalIonization.Spectral.RealHylleraasWeakImage.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Hylleraas
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {g : X → ℂ} {dg : K → X → ℂ}
variable {f y : X → ℝ} {d : K → X → ℝ}
private theorem slope_eq (n : ℕ) (a z : ℝ) :
    radialSlope n a z = (p1 n z - a*z^n)*Real.exp (-a*z) := by
  unfold radialSlope radialPrimitive p1
  ring
private theorem dd_eq (n : ℕ) (a z : ℝ) :
    n * radialSlope (n-1) a z - a * radialSlope n a z =
    (p2 n z - 2*a*p1 n z + a^2*z^n)*Real.exp (-a*z) := by
  have he : (n:ℝ)*p1 (n-1) z = p2 n z := by
    cases n <;> simp [p1,p2]
    ring
  simp only [slope_eq]
  rw [← he]
  unfold p1
  ring

def coeffSum (S T U i m k a X Y Z X1 X2 Y2 Z1 : ℝ) :=
  -a^2 * (S^2-T^2)*U*X*Y*Z + (2*a*(i+2+k)-8)*S*U*X*Y*Z
  - 2*a*T^2*U*X1*Y*Z + (m-i)*(m+i+3+2*k)*U*X*Y*Z
  + T^2*U*X2*Y*Z - S^2*U*X*Y2*Z
  - S^2*(k+1+2*m)*X*Y*Z1 + T^2*(k+1+2*i)*X*Y*Z1
  - 2*a*S*T^2*X*Y*Z1 + (S^2-T^2)*X*Y*Z

private theorem reduce_terms (S T U i m k a X Y Z X1 X2 Y1 Y2 Z1 Z2 : ℝ)
    (h1 : S * X1 = i*X) (h2 : S^2 * X2 = i*(i-1)*X)
    (h3 : T * Y1 = m*Y) (h4 : T^2 * Y2 = m*(m-1)*Y)
    (h5 : U * Z1 = k*Z) (h6 : U * Z2 = (k-1)*Z1) :
    -(weight S T U) * ((X2-2*a*X1+a^2*X)*Y*Z + X*Y2*Z + X*Y*Z2)
      - 4*S*U*(X1-a*X)*Y*Z + 4*T*U*X*Y1*Z - 2*(S^2-T^2)*X*Y*Z1
      - 2*S*(U^2-T^2)*(X1-a*X)*Y*Z1 - 2*T*(S^2-U^2)*X*Y1*Z1
      + (S^2-T^2-8*S*U)*X*Y*Z =
    coeffSum S T U i m k a X Y Z X1 X2 Y2 Z1 := by
  unfold coeffSum weight
  linear_combination
    (2*a*S*U*Y*Z - 4*U*Y*Z - 2*(U^2-T^2)*Y*Z1)*h1 -
    (U*Y*Z)*h2 + (4*U*X*Z - 2*(S^2-U^2)*X*Z1)*h3 +
    (U*X*Z)*h4 + ((-2*i+2*a*S+2*m)*U*X*Y)*h5 + ((T^2-S^2)*X*Y)*h6


def collected (w : Term) (S T U : ℝ) :=
  (w.c:ℝ) * Real.exp (-(w.a:ℝ)/100*S) *
    coeffSum S T U w.i (2*w.j) w.k (w.a/100) (S^w.i) (T^(2*w.j)) (U^w.k)
      (p1 w.i S) (p2 w.i S) (p2 (2*w.j) T) (p1 w.k U)

private theorem clear_collected (w : Term) (S T U : ℝ) :
    cleared w.sp w.tp w.up S T U = collected w S T U := by
  have h := reduce_terms S T U w.i ↑(2*w.j:ℕ) w.k (w.a/100) _ _ _ _ _ _ _ _ _
    (p1_mul w.i S) (p2_sq w.i S) (p1_mul (2*w.j) T) (p2_sq (2*w.j) T)
    (p1_mul w.k U) (p2_mul w.k U)
  push_cast at h
  unfold collected
  rw [← h]
  simp only [cleared,Term.sp,Term.tp,Term.up,Profile.dd,Profile.v,Profile.w,dd_eq]
  simp only [slope_eq,radialPrimitive,neg_zero,zero_mul,Real.exp_zero,neg_div]
  ring

private theorem ignore_zero (l : List Mono) (a : ℕ) (p : Triple) :
    polynomial (l.filter (fun m => m.c != 0)) a p = polynomial l a p := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    unfold polynomial at *
    by_cases hm : m.c = 0
    · have hz : m.value a p = 0 := by simp [Mono.value,hm]
      simp [hm,ih,hz]
    simp [hm,ih]

set_option maxHeartbeats 3500000 in
private theorem collected_eq (w : Term) (S T U : ℝ) (h : weight S T U ≠ 0) :
    weight S T U * polynomial w.image w.a (S,T,U) = collected w S T U := by
  have he (m : Mono) :
      weight S T U * m.value w.a (S,T,U) =
        (m.c:ℝ)/10000 * (S^m.i*T^(2*m.j)*U^m.k) * Real.exp (-(w.a:ℝ)/100*S) :=
    mul_div_cancel₀ _ h
  unfold Term.image
  dsimp only
  rw [ignore_zero]
  simp only [polynomial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    mul_add (weight S T U),he,add_zero,collected,coeffSum,p1,p2_even,
    show 2*(w.j+1) = 2*w.j+2 by omega,pow_add,pow_one]
  unfold p2
  push_cast
  ring

theorem Term.action (w : Term) {x : X} (hx : Regular x) :
    -(lap w.field.grad x)/2 + potential x * w.field.val x = w.rhs x := by
  have hp : 0 < weight (s x) (t x) (u x) := by
    obtain ⟨h1,h2,h3⟩ := hx.pos
    rw [weight_eq]
    positivity
  apply mul_left_cancel₀ hp.ne'
  rw [action_clear w hx,clear_collected]
  exact (collected_eq w _ _ _ hp.ne').symm


theorem Smooth.aesm (h : Smooth f) : AEStronglyMeasurable f volume := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (cut_smooth h n).continuous.aestronglyMeasurable)
  filter_upwards [regular_ae] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [χ_event hx] with n hn
  simp only [hn.1,one_mul]

def Slow (p : X → ℝ) := ∀ a : ℝ, 0 < a →
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |p x| ≤ M * Real.exp (a * s x)

theorem Slow.bounded {p : X → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, |p x| ≤ b) :
    Slow p := by
  intro a ha
  refine ⟨b,hb,fun x => (h x).trans ?_⟩
  exact le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr (mul_nonneg ha.le
    (add_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem Slow.const (c : ℝ) : Slow (fun _ => c) := Slow.bounded (abs_nonneg _) fun _ => le_rfl

theorem Slow.linear {p : X → ℝ} (h : ∀ x, |p x| ≤ s x) : Slow p := by
  intro a ha
  refine ⟨a⁻¹,by positivity,fun x => (h x).trans ?_⟩
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (a*s x)]

theorem Slow.add {p q : X → ℝ} (h : Slow p) (j : Slow q) :
    Slow (fun x => p x + q x) := by
  intro a ha
  obtain ⟨b,hb,u⟩ := h a ha
  obtain ⟨c,hc,v⟩ := j a ha
  exact ⟨b+c,by positivity,fun x => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (u x) (v x))⟩

theorem Slow.mul {p q : X → ℝ} (h : Slow p) (j : Slow q) :
    Slow (fun x => p x * q x) := by
  intro a ha
  obtain ⟨b,hb,u⟩ := h (a/2) (half_pos ha)
  obtain ⟨c,hc,v⟩ := j (a/2) (half_pos ha)
  refine ⟨b*c,by positivity,fun x => ?_⟩
  rw [abs_mul,show a*s x = a/2*s x + a/2*s x by ring,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul (u x) (v x) (abs_nonneg _) (by positivity)

theorem Slow.pow {p : X → ℝ} (h : Slow p) (n : ℕ) : Slow (fun x => p x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Slow.const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem Slow.diff {p : X → ℝ} (h : Slow p) (n : ℕ) : Slow (fun x => p1 n (p x)) :=
  (Slow.const _).mul (h.pow _)

theorem Slow.decay {p : X → ℝ} (h : Slow p) {a : ℝ} (ha : 0 < a)
    (sm : Smooth f) (he : ∀ x, f x = p x * Real.exp (-a * s x)) : MemLp f 2 := by
  obtain ⟨M,hM,hp⟩ := h (a/2) (half_pos ha)
  have ht := slater_memLp 0 (half_pos ha)
  refine (((memLp_tensor ht ht).comp_measurePreserving pt_mp).norm.const_mul M).mono sm.aesm ?_
  filter_upwards with x
  simp only [he,norm_mul,Real.norm_eq_abs (p _),Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg hM,Function.comp_apply,pt,slaterOrbital,radialPrimitive,
    pow_zero,one_mul,Complex.norm_real]
  apply (mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add,← Real.exp_add]
  unfold s r q
  congr 2
  ring

private theorem slow_s : Slow s := Slow.linear fun x => (abs_of_nonneg
  (show 0 ≤ s x from add_nonneg (norm_nonneg _) (norm_nonneg _))).le
private theorem slow_t : Slow t := Slow.linear fun x =>
  (abs_sub _ _).trans (by simp [s,r,q])
theorem slow_u : Slow u := Slow.linear fun x => by
  rw [u,abs_norm]
  exact norm_sub_le _ _

theorem slow_ds (k : K) : Slow (ds k) :=
  Slow.bounded zero_le_one fun _ => unit_le _ _
private theorem slow_dt (k : K) : Slow (dt k) := (Slow.const _).mul (slow_ds k)
theorem slow_du (k : K) : Slow (du k) := (Slow.const _).mul
  (Slow.bounded (p := fun x => unit (x 0-x 1) k.2) zero_le_one fun _ => unit_le _ _)

theorem Term.mem (w : Term) (ha : 0 < w.a) : MemLp w.field.val 2 := by
  have hp := ((Slow.const (w.c:ℝ)).mul ((slow_s.pow w.i).mul
    (slow_t.pow (2*w.j)))).mul (slow_u.pow w.k)
  refine hp.decay (a := (w.a:ℝ)/100) (by positivity) w.field.sm (fun x => ?_)
  rw [field_value,Term.value]
  change _ * Real.exp (-(w.a:ℝ)/100 * s x) = _
  simp only [stu,pt,s,t,r,q,u,neg_div]
  ring

theorem Term.grad_mem (w : Term) (ha : 0 < w.a) (k : K) : MemLp (w.field.grad k) 2 := by
  let a := (w.a:ℝ)/100
  have h := slow_s.pow w.i
  have j := slow_t.pow (2*w.j)
  have l := slow_u.pow w.k
  have g1 := ((slow_s.diff w.i).add ((Slow.const (-a)).mul h)).mul (slow_ds k)
  have g2 := (slow_t.diff (2*w.j)).mul (slow_dt k)
  have g3 := (slow_u.diff w.k).mul (slow_du k)
  have hp := (Slow.const (w.c:ℝ)).mul ((((g1.mul j).add (h.mul g2)).mul l).add
    ((h.mul j).mul g3))
  refine hp.decay (a := a) (by unfold a; positivity) (w.field.sg k) (fun x => ?_)
  simp only [Term.field,Field.mul,Field.eval,S,T,U12,Term.sp,Term.tp,Term.up,
    Profile.v,Profile.w,radialPrimitive,slope_eq,neg_zero,zero_mul,Real.exp_zero,a]
  ring


theorem Term.solution (w : Term) (hw : w ∈ trial) :
    Solution w.field.val w.rhs w.field.grad := by
  have ha : 0 < w.a := by
    have H : trial.all (fun v => 0 < v.a) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp H w hw)
  refine ⟨w.mem ha,w.grad_mem ha,?_,w.field.sm,w.field.sg,w.field.diff,regular_ae.mono
    (fun _ hx => w.action hx)⟩
  have hm : Measurable (polynomial w.image w.a) := by
    generalize w.image = l
    unfold polynomial
    induction l with
    | nil => simp [measurable_const]
    | cons m l ih =>
      have h : Measurable (m.value w.a) := by unfold Mono.value weight; fun_prop
      simp only [List.map_cons, List.sum_cons]
      exact h.add ih
  have h := (matrix_element _ _ (.inr rfl) (.inr rfl) w hw w hw).1
  have hv : MemLp (fun p => polynomial w.image w.a (stu p)) 2 := by
    apply (memLp_two_iff_integrable_sq
      (hm.comp (show Measurable stu by unfold stu; fun_prop)).aestronglyMeasurable).mpr
    simpa only [sq,Function.comp_apply] using h
  exact hv.comp_measurePreserving pt_mp

def Symm (f : X → ℝ) := ∀ x, f (x ∘ heSpinSwap) = f x

theorem Term.symmetric (w : Term) : Symm w.field.val := by
  intro x
  rw [field_value,field_value]
  simp only [Term.value,pt,stu,Function.comp_apply,heSpinSwap,Equiv.swap_apply_left,
    Equiv.swap_apply_right,add_comm ‖x 1‖,norm_sub_rev (x 1),pow_mul]
  rw [← neg_sub (‖x 0‖),neg_sq]

theorem poly_symmetric (l : List Mono) (a : ℕ) :
    Symm (fun x => polynomial l a (stu (pt x))) := by
  intro x
  unfold polynomial
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Mono.value,weight,pt,stu,Function.comp_apply,heSpinSwap,Equiv.swap_apply_left,
    Equiv.swap_apply_right,add_comm ‖x 1‖,norm_sub_rev (x 1),pow_mul]
  rw [← neg_sub (‖x 0‖),neg_sq]

def valueSum (l : List Term) (x : X) := (l.map fun w => w.field.val x).sum
def gradSum (l : List Term) (k : K) (x : X) := (l.map fun w => w.field.grad k x).sum
def imageSum (l : List Term) (x : X) := (l.map fun w => w.rhs x).sum

theorem list_solution (l : List Term) (hl : ∀ w ∈ l, w ∈ trial) :
    Solution (valueSum l) (imageSum l) (gradSum l) := by
  induction l with
  | nil =>
    change Solution (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    refine ⟨MemLp.zero',fun _ => MemLp.zero',MemLp.zero',fun _ _ => contDiffAt_const,
      fun _ _ _ => contDiffAt_const,fun k _ _ => D_const k (EventuallyEq.refl _ _),?_⟩
    filter_upwards with x
    have he (k : K) : D k (fun _ => 0) x = 0 := D_const k (EventuallyEq.refl _ _)
    simp [lap,he]
  | cons w l ih =>
    exact (w.solution (hl _ List.mem_cons_self)).add
      (ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)))

theorem trial_solution : Solution (valueSum trial) (imageSum trial) (gradSum trial) :=
  list_solution trial (fun _ h => h)

theorem valueSum_eq : valueSum trial =ᵐ[volume] fun x => tau (pt x) := by
  filter_upwards [pt_mp.quasiMeasurePreserving.ae tau_eq] with x hx
  simpa only [valueSum,field_value] using hx.symm

theorem valueSum_symm : Symm (valueSum trial) := fun x =>
  congrArg List.sum (List.map_congr_left (fun w _ => w.symmetric x))

theorem imageSum_symm : Symm (imageSum trial) := fun x =>
  congrArg List.sum (List.map_congr_left (fun w _ => poly_symmetric w.image w.a x))

theorem imageSum_eq (x : X) : imageSum trial x = image (pt x) := rfl


/- Spin singlet embedding into the sector L² space and the weak graph. -/
def asLp {p : X → ℝ} (h : MemLp p 2) : L :=
  (h.ofReal (K := ℂ)).toLp _

theorem asLp_ae {p : X → ℝ} (h : MemLp p 2) :
    (asLp h : X → ℂ) =ᵐ[volume] fun x => ↑(p x) := (h.ofReal (K := ℂ)).coeFn_toLp

theorem component_ae {p : X → ℝ} (h : MemLp p 2) (z : ℂ) :
    (fun x => (z • asLp h) x) =ᵐ[volume] fun x => z * (p x : ℂ) := by
  filter_upwards [Lp.coeFn_smul z (asLp h),asLp_ae h] with x hx hy
  exact hx.trans (congrArg (z * ·) hy)

def singlet {p : X → ℝ} (h : MemLp p 2) (hs : Symm p) : fermionSpace 2 := by
  let F : SectorHilbert 2 := WithLp.toLp 2 fun i => heSingletSpin i • asLp h
  refine ⟨F,(mem_fermionSpace_ae F).mpr ?_⟩
  intro π i
  filter_upwards [(permuteConfiguration_preserving π).quasiMeasurePreserving.ae
    (component_ae h (heSingletSpin (i ∘ π))),component_ae h (heSingletSpin i)] with x hx hy
  rw [permuteConfiguration_apply] at hx
  change (heSingletSpin (i ∘ π) • asLp h) (x ∘ π) = _ * (heSingletSpin i • asLp h) x
  rw [hx,hy]
  rcases he_two_perms π with rfl | rfl
  · simp
  rw [heSingletSpin_swap,hs]
  simp [heSpinSwap,Equiv.Perm.sign_swap (show (0:Fin 2) ≠ 1 by decide)]

theorem singlet_ae {p : X → ℝ} (h : MemLp p 2) (hs : Symm p) (i : Spins 2) :
    (fun x => (singlet h hs).val i x) =ᵐ[volume] fun x => heSingletSpin i * (p x : ℂ) :=
  component_ae h _

def Solution.spatial (h : Solution f y d) : U :=
  let v : WeakGraphAmbient X K := WithLp.toLp 2 fun k => match k with
    | none => asLp h.mem
    | some j => asLp (h.grad j)
  ⟨v,(mem_weakGraph _ _).mpr fun j => (h.test.weak j).congr_ae
    (asLp_ae h.mem).symm (asLp_ae (h.grad j)).symm⟩

def Solution.graph (h : Solution f y d) (hs : Symm f) : fermionGraph 2 :=
  ⟨WithLp.toLp 2 (fun i => heSingletSpin i • h.spatial), (singlet h.mem hs).property⟩

theorem Solution.graph_value (h : Solution f y d) (hs : Symm f) :
    fermionGraphValue 2 (h.graph hs) = singlet h.mem hs := rfl

theorem Solution.grad_ae (h : Solution f y d) (hs : Symm f) (i : Spins 2) (k : K) :
    (graphComponent i (some k) (h.graph hs) : X → ℂ) =ᵐ[volume]
      fun x => heSingletSpin i * (d k x : ℂ) := component_ae (h.grad k) _

def pairInt (g : X → ℂ) (f : X → ℝ) := ∫ x, g x * (f x : ℂ)
def quotient (f a : X → ℝ) (x : X) := f x / a x

theorem Solution.pairing (h : Solution f y d) (ht : Test g dg) :
    (1/2:ℂ) * (∑ k, pairInt (dg k) (d k)) -
      2 * (pairInt g (quotient f r) + pairInt g (quotient f q)) + pairInt g (quotient f u) =
      pairInt g y := by
  have hi : pairInt g (lap d) = -∑ k, pairInt (dg k) (d k) :=
    ht.ibp id d h.grad h.smoothGrad (lap d) h.lapMem (Eventually.of_forall fun _ => rfl)
  have h1 : MemLp (quotient f r) 2 :=
    h.divMem A 0 (by intro a; simp [A,electronProjection,direction])
  have h2 : MemLp (quotient f q) 2 :=
    h.divMem B 1 (by intro a; simp [B,electronProjection,direction])
  have h3 : MemLp (quotient f u) 2 :=
    h.divMem R 0 (by intro a; simp [A,B,R,electronProjection,direction])
  have integ (p : X → ℝ) (hp : MemLp p 2) : Integrable (fun x => g x * (p x : ℂ)) :=
    ht.mem.integrable_mul hp.ofReal
  have i1 := integ _ h1
  have i2 := integ _ h2
  have i3 := integ _ h3
  have il := integ _ h.lapMem
  rw [show ∑ k, pairInt (dg k) (d k) = -pairInt g (lap d) by rw [hi,neg_neg]]
  unfold pairInt
  have ineg : Integrable (fun x => (1/2:ℂ) * -(g x * (lap d x : ℂ))) :=
    il.neg.const_mul _
  have inuc : Integrable (fun x => (2:ℂ) * (g x * (quotient f r x : ℂ) +
      g x * (quotient f q x : ℂ))) := (i1.add i2).const_mul _
  have ik : Integrable (fun x => (1/2:ℂ) * -(g x * (lap d x : ℂ)) -
      2 * (g x * (quotient f r x : ℂ) + g x * (quotient f q x : ℂ))) :=
    ineg.sub inuc
  rw [← integral_neg,← integral_const_mul,← integral_add i1 i2,← integral_const_mul,
    ← integral_sub ineg inuc,← integral_add ik i3]
  apply integral_congr_ae
  filter_upwards [h.eq] with x hx
  rw [← hx]
  simp only [quotient,r,q,u,potential]
  push_cast
  ring

private theorem slot_inner {F G : L} {p : X → ℝ} {z : ℂ}
    (h : (F : X → ℂ) =ᵐ[volume] fun x => z * (p x : ℂ)) :
    ⟪F,G⟫_ℂ = conj z * pairInt G p := by
  rw [L2.inner_def,pairInt,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [RCLike.inner_apply,hx,map_mul,Complex.conj_ofReal]
  ring

private theorem root_inner {F G V : L} {p a : X → ℝ} {z : ℂ}
    (ha : ∀ x, 0 ≤ a x)
    (h : (F : X → ℂ) =ᵐ[volume] fun x => z * (p x : ℂ) / (Real.sqrt (a x) : ℂ))
    (j : (G : X → ℂ) =ᵐ[volume] fun x => V x / (Real.sqrt (a x) : ℂ)) :
    ⟪F,G⟫_ℂ = conj z * pairInt V (quotient p a) := by
  rw [L2.inner_def,pairInt,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h,j] with x hx hy
  simp only [RCLike.inner_apply,hx,hy,map_div₀,map_mul,Complex.conj_ofReal,quotient,
    Complex.ofReal_div,div_mul_div_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt (ha x)]
  ring


def slotForm (F G : fermionGraph 2) (i : Spins 2) : ℂ :=
  1/2 * (∑ k : K, ⟪graphComponent i (some k) F, graphComponent i (some k) G⟫_ℂ) -
    2 * (∑ j, ⟪graphNuclear i j F, graphNuclear i j G⟫_ℂ) +
      ⟪graphPair i 0 1 (by decide) F, graphPair i 0 1 (by decide) G⟫_ℂ

private theorem slots (F G : fermionGraph 2) :
    ⟪F,coulombFormOperator 2 2 G⟫_ℂ = ∑ i, slotForm F G i := by
  unfold coulombFormOperator slotForm
  simp only [add_apply,sub_apply,smul_apply,sum_apply,inner_add_right,inner_sub_right,
    inner_smul_right,inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    Complex.ofReal_ofNat,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two, lt_self_iff_false, ↓reduceDIte,
    show (0 : Fin 2) < 1 by decide, show ¬(1 : Fin 2) < 0 by decide,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    zero_apply, inner_zero_right, add_zero, zero_add]

attribute [local irreducible] graphComponent graphNuclear graphPair fermionGraphValue
  coulombFormOperator graphFormVector formEnergy

private theorem graph_test (F : fermionGraph 2) (i : Spins 2) :
    Test (graphComponent i none F) (fun k => graphComponent i (some k) F) := by
  refine ⟨Lp.memLp _,fun _ => Lp.memLp _,?_⟩
  intro k
  rw [graphComponent_apply,graphComponent_apply]
  exact (mem_weakGraph _ _).mp (F.val i).property k

theorem Solution.value_ae (h : Solution f y d) (hf : Symm f) (i : Spins 2) :
    (graphComponent i none (h.graph hf) : X → ℂ) =ᵐ[volume]
      fun x => heSingletSpin i * (f x : ℂ) := by
  rw [graphComponent_apply,← fermionGraphValue_apply,h.graph_value]
  exact singlet_ae h.mem hf i

theorem Solution.nucleus (h : Solution f y d) (hf : Symm f)
    (G : fermionGraph 2) (i : Spins 2) (j : Fin 2) :
    ⟪graphNuclear i j (h.graph hf), graphNuclear i j G⟫_ℂ =
      conj (heSingletSpin i) * pairInt (graphComponent i none G)
        (quotient f (fun x => ‖x j‖)) := by
  refine root_inner (F := graphNuclear i j (h.graph hf)) (G := graphNuclear i j G)
    (V := graphComponent i none G) (z := heSingletSpin i) (p := f) (a := fun x => ‖x j‖)
    (fun _ => norm_nonneg _) ?_ (graphNuclear_ae i j G)
  filter_upwards [graphNuclear_ae i j (h.graph hf),h.value_ae hf i] with x hx hh
  rw [hx,hh]

theorem Solution.pair (h : Solution f y d) (hf : Symm f)
    (G : fermionGraph 2) (i : Spins 2) :
    ⟪graphPair i 0 1 (by decide) (h.graph hf), graphPair i 0 1 (by decide) G⟫_ℂ =
      conj (heSingletSpin i) * pairInt (graphComponent i none G) (quotient f u) := by
  refine root_inner (F := graphPair i 0 1 (by decide) (h.graph hf))
    (G := graphPair i 0 1 (by decide) G) (V := graphComponent i none G)
    (p := f) (z := heSingletSpin i) (a := u)
    (fun _ => norm_nonneg _) ?_ (graphPair_ae i 0 1 (by decide) G)
  filter_upwards [graphPair_ae i 0 1 (by decide) (h.graph hf),h.value_ae hf i] with x hx hh
  unfold u
  rw [hx,hh]

private theorem factor_slot (z a b c d e : ℂ) (h : 1/2*a - 2*(b+c) + d = e) :
    1/2*(z*a) - 2*(z*b + z*c) + z*d = z*e := by rw [← h]; ring

theorem Solution.slot (h : Solution f y d) (hf : Symm f) (hy : Symm y)
    (G : fermionGraph 2) (i : Spins 2) :
    slotForm (h.graph hf) G i =
      ⟪(singlet h.out hy).val i, (fermionGraphValue 2 G).val i⟫_ℂ := by
  have hg (k : K) :
      ⟪graphComponent i (some k) (h.graph hf),graphComponent i (some k) G⟫_ℂ =
        conj (heSingletSpin i) * pairInt (graphComponent i (some k) G) (d k) :=
    slot_inner (F := graphComponent i (some k) (h.graph hf))
      (G := graphComponent i (some k) G) (p := d k) (z := heSingletSpin i) (h.grad_ae hf i k)
  have ho := slot_inner (F := (singlet h.out hy).val i) (G := (fermionGraphValue 2 G).val i)
    (p := y) (z := heSingletSpin i) (singlet_ae h.out hy i)
  rw [fermionGraphValue_apply,← graphComponent_apply] at ho ⊢
  have hk : (∑ k : K, ⟪graphComponent i (some k) (h.graph hf),
      graphComponent i (some k) G⟫_ℂ) =
      conj (heSingletSpin i) * ∑ k : K, pairInt (graphComponent i (some k) G) (d k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hg k
  have hn : (∑ j, ⟪graphNuclear i j (h.graph hf),graphNuclear i j G⟫_ℂ) =
      conj (heSingletSpin i) * pairInt (graphComponent i none G) (quotient f r) +
      conj (heSingletSpin i) * pairInt (graphComponent i none G) (quotient f q) :=
    (Fin.sum_univ_two _).trans (congrArg₂ (· + ·)
      (h.nucleus hf G i 0) (h.nucleus hf G i 1))
  have ht := congrArg₂ (fun (a b : ℂ) => 1/2*a - 2*b) hk hn
  have hs := congrArg₂ (· + ·) ht (h.pair hf G i)
  exact hs.trans ((factor_slot _ _ _ _ _ _ (h.pairing (graph_test G i))).trans ho.symm)

theorem Solution.weakImage (h : Solution f y d) (hf : Symm f) (hy : Symm y) :
    HeWeakImage (h.graph hf) (singlet h.out hy) := by
  intro G
  have he : ⟪coulombFormOperator 2 2 G,h.graph hf⟫_ℂ =
      ⟪G,coulombFormOperator 2 2 (h.graph hf)⟫_ℂ :=
    (coulombFormOperator_selfAdjoint 2 2).isSymmetric G (h.graph hf)
  have H : ⟪h.graph hf,coulombFormOperator 2 2 G⟫_ℂ =
      ⟪singlet h.out hy,fermionGraphValue 2 G⟫_ℂ := by
    rw [slots]
    change _ = ⟪(singlet h.out hy).val,(fermionGraphValue 2 G).val⟫_ℂ
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => h.slot hf hy G i
  exact he.symm.trans ((inner_conj_symm (𝕜 := ℂ) (coulombFormOperator 2 2 G)
    (h.graph hf)).symm.trans ((congrArg (conj : ℂ → ℂ) H).trans
      (inner_conj_symm (𝕜 := ℂ) (fermionGraphValue 2 G) (singlet h.out hy))))

theorem term_weakImage (w : Term) (hw : w ∈ trial) :
    HeWeakImage ((w.solution hw).graph w.symmetric)
      (singlet (w.solution hw).out (poly_symmetric w.image w.a)) :=
  (w.solution hw).weakImage w.symmetric (poly_symmetric w.image w.a)

theorem trial_weakImage :
    HeWeakImage (trial_solution.graph valueSum_symm) (singlet trial_solution.out imageSum_symm) :=
  trial_solution.weakImage valueSum_symm imageSum_symm


/- Ordered distance monomials with independent positive nuclear exponents.
The spatial identity holds without symmetry. Exchange symmetrization provides
the spin singlet on which the fermion operator is defined. -/

theorem Slow.transfer {p b : X → ℝ} (hb : Slow b)
    (e : ∀ x, |p x| ≤ |b x|) : Slow p := by
  intro a ha
  obtain ⟨M,hM,j⟩ := hb a ha
  exact ⟨M,hM,fun x => (e x).trans (j x)⟩

theorem Slow.replace {p b : X → ℝ} (hb : Slow b) (e : ∀ x, p x = b x) :
    Slow p := hb.transfer fun x => by rw [e x]

private theorem slow_sum {ι : Type} (l : Finset ι) (p : ι → X → ℝ) (h : ∀ i, Slow (p i)) :
    Slow (fun x => ∑ i ∈ l, p i x) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Slow.const 0
  | @insert i l hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

def V (x : X) := weight (s x) (t x) (u x) / s x

theorem V_zero {x : X} (h : ¬Regular x) : V x = 0 := by
  rw [V,weight_eq]
  by_cases h0 : x 0 = 0
  · simp [r,h0]
  by_cases h1 : x 1 = 0
  · simp [q,h1]
  have h2 : x 0 - x 1 = 0 := by by_contra hh; exact h ⟨h0,h1,hh⟩
  simp [u,h2]

theorem slow_r : Slow r := Slow.linear fun x => by simp [s,r,q]
theorem slow_q : Slow q := Slow.linear fun x => by simp [s,r,q]

private theorem slow_V_div (z a b : X → ℝ) (ha : Slow a)
    (hz : ∀ x, Regular x → 0 < z x) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ s x)
    (he : ∀ x, r x*q x*u x = z x*a x*b x) : Slow (fun x => V x / z x) := by
  refine ((Slow.const 4).mul ha).transfer fun x => ?_
  by_cases hx : Regular x
  · have hs : 0 < s x := add_pos hx.pos.1 hx.pos.2.1
    have hd : V x / z x = 4*a x*(b x/s x) := by
      have hh := hz x hx
      rw [V,weight_eq,show 4*r x*q x*u x = 4*(r x*q x*u x) by ring,he]
      field_simp
    rw [hd,abs_mul,abs_of_nonneg (div_nonneg (hb x).1 hs.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hs).mpr (hb x).2)
  rw [V_zero hx,zero_div,abs_zero]
  exact abs_nonneg _

theorem V_r : Slow (fun x => V x / r x) :=
  slow_V_div r q u slow_q (fun _ h => h.pos.1)
    (fun _ => ⟨norm_nonneg _,norm_sub_le _ _⟩) (fun _ => rfl)
theorem V_q : Slow (fun x => V x / q x) :=
  slow_V_div q r u slow_r (fun _ h => h.pos.2.1)
    (fun _ => ⟨norm_nonneg _,norm_sub_le _ _⟩) (fun _ => by ring)
theorem V_u : Slow (fun x => V x / u x) :=
  slow_V_div u r q slow_r (fun _ h => h.pos.2.2)
    (fun _ => ⟨norm_nonneg _,le_add_of_nonneg_left (norm_nonneg _)⟩) (fun _ => by ring)

private theorem slow_V : Slow V := by
  refine (V_u.mul slow_u).replace fun x => ?_
  by_cases hx : Regular x
  · rw [div_mul_cancel₀ _ hx.pos.2.2.ne']
  simp [V_zero hx]

private theorem slow_potential : Slow (fun x => V x * potential x) :=
  ((((Slow.const (-2)).mul V_r).add ((Slow.const (-2)).mul V_q)).add V_u).replace
    (by intro x; unfold potential r q u; ring)

private theorem smooth_D {p : X → ℝ} (hp : Smooth p) (k : K) : Smooth (D k p) := by
  intro x hx
  have hf := (hp x hx).fderiv_right (m := ∞) (by simp)
  apply (hf.clm_apply (contDiffAt_const (c := dir k))).congr_of_eventuallyEq
  have hg : ∀ᶠ y in 𝓝 x, Regular y := by
    exact (A.continuous.continuousAt.eventually_ne hx.1).and
      ((B.continuous.continuousAt.eventually_ne hx.2.1).and
        (R.continuous.continuousAt.eventually_ne hx.2.2))
  filter_upwards [hg] with z hz
  exact ((hp z hz).differentiableAt (by simp)).lineDeriv_eq_fderiv

private theorem V_mem {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => Real.exp (-a * s x) / V x) 2 := by
  have hm : Measurable (fun x => Real.exp (-a * s x) / V x) := by
    unfold V weight s t u r q
    fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have H := (kernel_integral 2 0 0 (by decide) (add_pos ha ha)).1
  refine (pt_mp.integrable_comp_of_integrable H).congr ?_
  filter_upwards with x
  change kernel 2 0 0 (a+a) (s x,t x,u x) = _
  simp only [kernel,V,pow_zero,mul_zero,mul_one,show -(a+a)*s x = -a*s x + -a*s x by ring,
    Real.exp_add,div_div_eq_mul_div]
  ring

private theorem slow_mem {p b : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hb : ∀ x, a * s x ≤ b x) (hp : Smooth p)
    (h : Slow (fun x => V x * p x * Real.exp (b x))) : MemLp p 2 := by
  obtain ⟨M,hM,hx⟩ := h (a/2) (half_pos ha)
  refine ((V_mem (half_pos ha)).const_mul M).mono hp.aesm ?_
  filter_upwards [regular_ae] with x hr
  have hv : 0 < V x := by
    obtain ⟨h1,h2,h3⟩ := hr.pos
    rw [V,weight_eq,s]
    positivity
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  have hi := hx x
  rw [abs_mul,abs_mul,abs_of_pos hv,abs_of_pos (Real.exp_pos _)] at hi
  have h' := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb x))
    (mul_nonneg hv.le (abs_nonneg (p x)))).trans hi
  rw [← mul_div_assoc,le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (a*s x))
  rw [mul_assoc M, ← Real.exp_add, show -(a/2)*s x + a*s x = a/2*s x by ring,mul_comm |p x|]
  exact h'

structure Weighted (F : Field) (b : X → ℝ) : Prop where
  val : Slow (fun x => F.val x * Real.exp (b x))
  grad : ∀ k, Slow (fun x => F.grad k x * Real.exp (b x))
  laplace : Slow (fun x => V x * lap F.grad x * Real.exp (b x))

theorem Weighted.mul {F G : Field} {a b : X → ℝ} (h : Weighted F a)
    (j : Weighted G b) : Weighted (F.mul G) (fun x => a x + b x) := by
  refine ⟨(h.val.mul j.val).replace ?_,fun k =>
    (((h.grad k).mul j.val).add (h.val.mul (j.grad k))).replace ?_, ?_⟩
  · intro x; rw [Real.exp_add]; simp only [Field.mul]; ring
  · intro x; rw [Real.exp_add]; simp only [Field.mul]; ring
  have hd := slow_sum Finset.univ _ (fun k => (h.grad k).mul (j.grad k))
  refine (((h.laplace.mul j.val).add (h.val.mul j.laplace)).add
    (((Slow.const 2).mul slow_V).mul hd)).replace fun x => ?_
  by_cases hx : Regular x
  · rw [lap_mul _ _ hx,Real.exp_add]
    have hi : ∑ k, F.grad k x * Real.exp (a x) * (G.grad k x * Real.exp (b x)) =
        dot F.grad G.grad x * Real.exp (a x) * Real.exp (b x) := by
      rw [dot,Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hi]
    ring
  simp [V_zero hx]

def Field.hamiltonian (F : Field) (x : X) := -(lap F.grad x)/2 + potential x * F.val x

theorem Weighted.solution {F : Field} {b : X → ℝ} (h : Weighted F b)
    {a : ℝ} (ha : 0 < a) (hb : ∀ x, a*s x ≤ b x) : Solution F.val F.hamiltonian F.grad := by
  refine ⟨slow_mem ha hb F.sm ((slow_V.mul h.val).replace (fun _ => by ring)),
    fun k => slow_mem ha hb (F.sg k) ((slow_V.mul (h.grad k)).replace (fun _ => by ring)),
    slow_mem ha hb ?_ ?_,F.sm,F.sg,F.diff,Eventually.of_forall fun _ => rfl⟩
  · intro x hx
    have hl : ContDiffAt ℝ ∞ (lap F.grad) x :=
      ContDiffAt.sum fun k _ => smooth_D (F.sg k) k x hx
    have h1 : ContDiffAt ℝ ∞ r x := A.contDiff.contDiffAt.norm ℝ hx.1
    have h2 : ContDiffAt ℝ ∞ q x := B.contDiff.contDiffAt.norm ℝ hx.2.1
    have h3 := u_smooth x hx
    have hv : ContDiffAt ℝ ∞ potential x :=
      ((contDiffAt_const.div h1 hx.pos.1.ne').sub
        (contDiffAt_const.div h2 hx.pos.2.1.ne')).add
          (contDiffAt_const.div h3 hx.pos.2.2.ne')
    exact (hl.neg.div_const _).add (hv.mul (F.sm x hx))
  exact (((Slow.const (-1/2)).mul h.laplace).add (slow_potential.mul h.val)).replace
    (fun x => by unfold Field.hamiltonian; ring)

theorem eval_weighted (F : Field) (p : Profile) (hv : Slow F.val)
    (hg : ∀ k, Slow (F.grad k)) (hl : Slow (fun x => V x * lap F.grad x)) :
    Weighted (F.eval p) (fun x => p.e * F.val x) := by
  have h0 := hv.pow p.n
  have h1 := hv.diff p.n
  have h2 : Slow (fun x => p2 p.n (F.val x)) :=
    (Slow.const _).mul (hv.pow _)
  have hw := (Slow.const p.c).mul (h1.add ((Slow.const (-p.e)).mul h0))
  have hd := (Slow.const p.c).mul
    ((h2.add ((Slow.const (-2*p.e)).mul h1)).add ((Slow.const (p.e^2)).mul h0))
  have hj : Slow (dot F.grad F.grad) := slow_sum Finset.univ _ (fun k => (hg k).mul (hg k))
  refine ⟨((Slow.const p.c).mul h0).replace ?_,
    fun k => (hw.mul (hg k)).replace ?_, ((slow_V.mul (hd.mul hj)).add (hw.mul hl)).replace ?_⟩
  · intro x
    simp only [Field.eval,Profile.v,radialPrimitive,neg_mul,Real.exp_neg]
    field_simp
  · intro x
    simp only [Field.eval,Profile.w,slope_eq,neg_mul,Real.exp_neg]
    field_simp
    ring
  intro x
  by_cases hx : Regular x
  · rw [lap_eval F p hx]
    simp only [Profile.dd,Profile.w,dd_eq]
    simp only [slope_eq,neg_mul,Real.exp_neg]
    field_simp
    ring
  simp [V_zero hx]

def dr (i : Fin 2) (k : K) (x : X) := if k.1 = i then ds k x else 0
theorem dr_smooth (i : Fin 2) (k : K) : Smooth (dr i k) := by
  by_cases h : k.1 = i
  · unfold dr
    simp only [h,↓reduceIte]
    exact ds_smooth k
  · intro x _
    unfold dr
    simp only [h,↓reduceIte]
    exact contDiffAt_const

def radius (i : Fin 2) : Field where
  val x := ‖x i‖
  grad := dr i
  sm x hx := (electronProjection i).contDiff.contDiffAt.norm ℝ (hx.ne i)
  sg := dr_smooth i
  diff k x hx := by
    have he := (radial_D (electronProjection i) k (if k.1 = i then 1 else 0)
      (by by_cases h : k.1 = i
          · simp [electronProjection,dir,direction,h]
          · simp [electronProjection,dir,direction,h,Ne.symm h])
      (x := x) (hx.ne i)).1.lineDeriv
    change lineDeriv ℝ (fun y => ‖electronProjection i y‖) x (dir k) = dr i k x
    rw [he]
    by_cases h : k.1 = i <;> simp [dr,ds,h,electronProjection]

end
end AtomicIonization.Unconditional.Hylleraas
