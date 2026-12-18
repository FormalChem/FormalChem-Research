import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeTempleMain
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeOddPolarizability

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter HeSpatial
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace HeMoment
open Hylleraas

/- Multiplication by the square of the Jacobian cancels the singular
   denominator in the kernel. The second difference cancels the base
   angular integral, leaving two rational terms. -/
private def mon (i j k : ℕ) (a : ℝ) (p : P) : ℝ :=
  (stu p).1^i * (stu p).2.1^(2*j) * (stu p).2.2^k * Real.exp (-a*(stu p).1)

private def den (j k : ℕ) := (2*j+1)*(2*j+1+(k+2))

private theorem ordinary (i j k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (mon i j k a) ∧
    (∫ p, mon i j k a p) = Real.pi^2 *
      (((i+2*j+k+5).factorial : ℝ) / a^(i+2*j+k+6) *
        (2 / den j k - 2 / den (j+1) k)) := by
  have h₀ := kernel_integral (i+4) j (k+2) (by omega) ha
  have h₁ := kernel_integral (i+2) (j+1) (k+2) (by omega) ha
  have h₂ := kernel_integral i (j+2) (k+2) (by omega) ha
  have he : mon i j k a =ᵐ[volume] fun p =>
      kernel (i+4) j (k+2) a (stu p) - 2 * kernel (i+2) (j+1) (k+2) a (stu p) +
      kernel i (j+2) (k+2) a (stu p) := by
    filter_upwards [weight_pos_ae] with p hp
    simp only [mon,kernel,mul_add,pow_add]
    field_simp
    unfold weight
    ring
  refine ⟨(((h₀.1.sub (h₁.1.const_mul 2)).add h₂.1).congr he.symm), ?_⟩
  rw [integral_congr_ae he,integral_add (h₀.1.sub' (h₁.1.const_mul 2)) h₂.1,
    integral_sub h₀.1 (h₁.1.const_mul 2),integral_const_mul,h₀.2,h₁.2,h₂.2]
  simp only [moment,show i+4+2*j+(k+2) = i+2*j+k+6 by omega,
    show i+2+2*(j+1)+(k+2) = i+2*j+k+6 by omega,
    show i+2*(j+2)+(k+2) = i+2*j+k+6 by omega,
    show i+2*j+k+6-1 = i+2*j+k+5 by omega]
  have step (m : ℕ) : (angle (m+1) (k+2)).val =
      (angle m (k+2)).val - 2 / (den m k : ℝ) := by
    rw [angle,Coeff.val_affine]
    unfold den
    push_cast
    ring
  rw [step (j+1),step j]
  ring

/- Each signed rational contribution is rounded upwards separately.
   All calculations below use the raw (unscaled) trial coefficients. -/
private def top (w : Term) : ℤ :=
  w.c * (w.i+2*w.j+w.k+5).factorial * 100^(w.i+2*w.j+w.k+6) * 2

private def bot (w : Term) (j : ℕ) : ℕ :=
  w.a^(w.i+2*w.j+w.k+6) * den j w.k

private def up (x : ℤ) (y : ℕ) : ℤ := x / (y : ℤ) + 1
private def upper (w : Term) :=
  up (top w) (bot w w.j) + up (-(top w)) (bot w (w.j+1))

private theorem up_le (x : ℤ) {y : ℕ} (hy : 0 < y) :
    (x:ℝ) / y ≤ (up x y : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Int.lt_ediv_add_one_mul_self x (show (0:ℤ) < y by exact_mod_cast hy)).le

private def Bound (f : P → ℝ) (b : ℤ) : Prop :=
  Integrable f ∧ (∫ p, f p) ≤ Real.pi^2 * b

private theorem single (w : Term) (ha : 0 < w.a) :
    Bound (fun p => w.value (stu p)) (upper w) := by
  have h := ordinary w.i w.j w.k (show 0 < (w.a:ℝ)/100 by positivity)
  have e (p : P) : w.value (stu p) = w.c * mon w.i w.j w.k ((w.a:ℝ)/100) p := by
    simp only [Term.value,mon,neg_div,mul_assoc]
  simp_rw [e]
  refine ⟨h.1.const_mul _, ?_⟩
  have hb (j : ℕ) : 0 < bot w j := by unfold bot den; positivity
  rw [integral_const_mul,h.2,upper,Int.cast_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (up_le (top w) (hb w.j)) (up_le (-top w) (hb (w.j+1)))) (sq_nonneg Real.pi))
  apply le_of_eq
  rw [div_pow]
  simp only [top,bot,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    Int.cast_pow,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private def times (w v : Term) : Term :=
  ⟨w.i+v.i,w.j+v.j,w.k+v.k,w.a+v.a,w.c*v.c⟩

private theorem times_value (w v : Term) (p : Triple) :
    (times w v).value p = w.value p * v.value p := by
  simp only [Term.value,times,Int.cast_mul,Nat.cast_add,mul_add,pow_add,
    show -((w.a:ℝ)+v.a)/100*p.1 = -(w.a:ℝ)/100*p.1 + -(v.a:ℝ)/100*p.1 by ring,
    Real.exp_add]
  ring

private def total (f : Term → ℤ) (l : List Term) := (l.map f).sum
private def poly (l : List Term) (p : P) := (l.map fun w => w.value (stu p)).sum

private theorem plus {f g : P → ℝ} {z t : ℤ}
    (h : Bound f z) (k : Bound g t) : Bound (fun p => f p + g p) (z+t) := by
  refine ⟨h.1.add k.1, ?_⟩
  rw [integral_add h.1 k.1,Int.cast_add,mul_add]
  exact add_le_add h.2 k.2

private theorem sum_bound (l : List Term) (f : Term → P → ℝ) (z : Term → ℤ)
    (h : ∀ w ∈ l, Bound (f w) (z w)) :
    Bound (fun p => (l.map fun w => f w p).sum) (total z l) := by
  induction l with
  | nil => simp [Bound,total]
  | cons w l ih =>
    exact plus (h w List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

private def matrix (l m q : List Term) :=
  total (fun w => total (fun v => total (fun b => upper (times (times w v) b)) q) m) l

private theorem matrix_bound (l m q : List Term) (hl : l.all (fun w => 0 < w.a) = true) :
    Bound (fun p => poly l p * poly m p * poly q p) (matrix l m q) := by
  have e (p : P) : poly l p * poly m p * poly q p =
      (l.map fun w => (m.map fun v => (q.map fun b =>
        (times (times w v) b).value (stu p)).sum).sum).sum := by
    simp_rw [times_value, List.sum_map_mul_left q (fun b => b.value (stu p)),
      List.sum_map_mul_right m (fun v => _ * v.value (stu p)),
      List.sum_map_mul_left m (fun v => v.value (stu p)),
      List.sum_map_mul_right l (fun w => w.value (stu p) * _),
      List.sum_map_mul_right l (fun w => w.value (stu p))]
    rfl
  simp_rw [e]
  refine sum_bound l (fun w p => (m.map fun v => (q.map fun b =>
      (times (times w v) b).value (stu p)).sum).sum) _ fun w hw => ?_
  refine sum_bound m (fun v p => (q.map fun b =>
      (times (times w v) b).value (stu p)).sum) _ fun v _ => ?_
  refine sum_bound q (fun b p => (times (times w v) b).value (stu p)) _ fun b _ => ?_
  have hw' : 0 < w.a := of_decide_eq_true (List.all_eq_true.mp hl w hw)
  exact single _ (by simp only [times]; omega)

private def unitNeg : List Term := [⟨0,0,0,0,-1⟩]

-- 256 times the average under electron exchange.
private def r0 : List Term := [⟨0,0,0,0,256⟩]
private def r2 : List Term := [⟨2,0,0,0,64⟩,⟨0,1,0,0,64⟩]
private def r4 : List Term := [⟨4,0,0,0,16⟩,⟨2,1,0,0,96⟩,⟨0,2,0,0,16⟩]
private def r6 : List Term := [⟨6,0,0,0,4⟩,⟨4,1,0,0,60⟩,⟨2,2,0,0,60⟩,⟨0,3,0,0,4⟩]
private def r8 : List Term :=
  [⟨8,0,0,0,1⟩,⟨6,1,0,0,28⟩,⟨4,2,0,0,70⟩,⟨2,3,0,0,28⟩,⟨0,4,0,0,1⟩]

-- Powers of the length of the vector dipole.
private def d2 : List Term := [⟨2,0,0,0,1⟩,⟨0,1,0,0,1⟩,⟨0,0,2,0,-1⟩]
private def d4 : List Term :=
  [⟨4,0,0,0,1⟩,⟨2,1,0,0,2⟩,⟨0,2,0,0,1⟩,⟨2,0,2,0,-2⟩,⟨0,1,2,0,-2⟩,⟨0,0,4,0,1⟩]

private def aList := (⟨0,0,0,200,-20000000⟩ : Term) :: trial
private def bList : List Term := [⟨0,0,0,200,5000000⟩]
private def minusTwoB : List Term := [⟨0,0,0,200,-10000000⟩]
private def diffMatrix (q r s : List Term) :=
  matrix aList aList q + matrix aList minusTwoB r + matrix bList bList s

private theorem trial_pos : trial.all (fun w => 0 < w.a) = true := by decide +kernel

section
set_option maxHeartbeats 6000000

private theorem mass_check : matrix trial trial unitNeg ≤ -8990000000000 := by decide +kernel
private theorem radius_check : matrix trial trial r2 ≤ 2761728000000000 := by decide +kernel
private theorem fourth_check : matrix trial trial r4 ≤ 9205760000000000 := by decide +kernel
private theorem vector_check : matrix trial trial d2 ≤ 20290430000000 := by decide +kernel
private theorem vector_fourth_check : matrix trial trial d4 ≤ 98890000000000 := by decide +kernel
private theorem diff_check : diffMatrix r0 r2 r4 ≤ 94359040000000 := by decide +kernel
private theorem diff_radius_check : diffMatrix r2 r4 r6 ≤ 62138880000000 := by decide +kernel
private theorem diff_fourth_check : diffMatrix r4 r6 r8 ≤ 230144000000000 := by decide +kernel

end


private theorem raw_lower : 8990000000000 * Real.pi^2 ≤ normSq := by
  have h := (matrix_bound trial trial unitNeg trial_pos).2.trans
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr mass_check) (sq_nonneg _))
  have he : (fun p => poly trial p * poly trial p * poly unitNeg p) =ᵐ[volume]
      fun p => -(tau p * tau p) := by
    filter_upwards [tau_eq] with p hp
    rw [hp]
    simp [poly,unitNeg,Term.value]
  rw [integral_congr_ae he,integral_neg,← normSq,Int.cast_neg,Int.cast_ofNat] at h
  linarith only [h]

private def Estimate (f : P → ℝ) (b : ℝ) : Prop :=
  Integrable f ∧ (∫ p, f p) ≤ b

private theorem scaled {g : P → ℝ} {z t : ℤ} (h : Bound g z) (hz : z ≤ t)
    (f : P → ℝ) (b k : ℝ) (hb : 0 ≤ b) (hk : 0 < k)
    (ht : (t:ℝ) ≤ k*b*8990000000000)
    (he : ∀ p, k * f p = Hylleraas.scale ^ 2 * g p) : Estimate f b := by
  have e : f = fun p => (Hylleraas.scale ^ 2 * g p) / k := by
    ext p
    rw [eq_div_iff hk.ne',mul_comm,he]
  rw [e]
  refine ⟨(h.1.const_mul _).div_const _, ?_⟩
  rw [integral_div,integral_const_mul,scale_sq,div_le_iff₀ hk,
    inv_mul_le_iff₀ norm_pos]
  calc
    _ ≤ Real.pi^2 * (z:ℝ) := h.2
    _ ≤ Real.pi^2 * (k*b*8990000000000) :=
      mul_le_mul_of_nonneg_left ((Int.cast_le.mpr hz).trans ht) (sq_nonneg _)
    _ = (8990000000000 * Real.pi^2) * (b*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right raw_lower (by positivity)

private theorem averaged {g : P → ℝ} {z t : ℤ} (h : Bound g z) (hz : z ≤ t)
    (f : P → ℝ) (b : ℝ) (hf : Continuous f) (hn : ∀ p, 0 ≤ f p) (hb : 0 ≤ b)
    (ht : (t:ℝ) ≤ 256*b*8990000000000)
    (he : ∀ p, 128 * (f p + f p.swap) = Hylleraas.scale ^ 2 * g p) :
    Estimate f b := by
  have h' := scaled h hz (fun p => f p + f p.swap) (2*b) 128 (by positivity)
    (by norm_num) (by linarith only [ht]) he
  have hi : Integrable f := h'.1.mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn p)]
    exact le_add_of_nonneg_right (hn p.swap))
  have hj : Integrable (fun p : P => f p.swap) := hi.swap
  have hs : (∫ p : P, f p.swap) = ∫ p, f p := integral_prod_swap f
  have hh := h'.2
  rw [integral_add hi hj,hs] at hh
  exact ⟨hi,by linarith only [hh]⟩

private theorem poly_swap (l : List Term) (p : P) : poly l p.swap = poly l p := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [Term.value,stu,Prod.fst_swap,Prod.snd_swap,add_comm ‖p.2‖ ‖p.1‖,
    norm_sub_rev p.2 p.1,← neg_sub ‖p.1‖ ‖p.2‖,pow_mul,neg_sq]

private theorem poly_cont (l : List Term) : Continuous (poly l) := by
  unfold poly
  induction l with
  | nil => simp [continuous_const]
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (show Continuous (fun p => w.value (stu p)) by unfold Term.value stu; fun_prop).add ih

private def T (p : P) : ℂ := he22Spatial p.1 p.2

-- p.2 is the projected electron. The free coefficient of its 1s orbital
-- absorbs the trial normalization, so B need not have unit norm.
private def B (p : P) : ℂ := ↑(Hylleraas.scale * ((4 + ‖p.1‖^2) * poly bList p) : ℝ)
private def D (p : P) := T p - B p

private theorem T_sq (p : P) : ‖T p‖ ^ 2 = Hylleraas.scale ^ 2 * (poly trial p)^2 := by
  change ‖((Hylleraas.scale * poly trial p : ℝ) : ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

private theorem T_cont : Continuous T :=
  Complex.continuous_ofReal.comp (continuous_const.mul (poly_cont trial))

private theorem B_cont : Continuous B := by
  have := poly_cont bList
  unfold B
  fun_prop

private theorem D_cont : Continuous D := T_cont.sub B_cont

private def Radial (q : List Term) (n : ℕ) : Prop :=
  ∀ p : P, poly q p = 128 * (‖p.1‖^n + ‖p.2‖^n)

private theorem radial0 : Radial r0 0 := by
  intro p
  norm_num [poly,r0,Term.value,stu]

private theorem radial2 : Radial r2 2 := by
  intro p
  norm_num [poly,r2,Term.value,stu]
  ring

private theorem radial4 : Radial r4 4 := by
  intro p
  norm_num [poly,r4,Term.value,stu]
  ring

private theorem radial6 : Radial r6 6 := by
  intro p
  norm_num [poly,r6,Term.value,stu]
  ring

private theorem radial8 : Radial r8 8 := by
  intro p
  norm_num [poly,r8,Term.value,stu]
  ring

private theorem trial_radius {q : List Term} {n : ℕ} {t : ℤ} (hr : Radial q n)
    (hc : matrix trial trial q ≤ t) (b : ℝ) (hb : 0 ≤ b)
    (ht : (t:ℝ) ≤ 256*b*8990000000000) :
    Estimate (fun p => ‖p.1‖^n * ‖T p‖^2) b := by
  refine averaged (matrix_bound trial trial q trial_pos) hc _ _
    ((continuous_fst.norm.pow n).mul (T_cont.norm.pow 2)) (fun p => by positivity) hb ht ?_
  intro p
  rw [T_sq,T_sq,poly_swap,hr p,Prod.fst_swap]
  ring

private theorem trial_r2 : Estimate (fun p => ‖p.1‖^2 * ‖T p‖^2) (6/5) :=
  trial_radius radial2 radius_check _ (by norm_num) (by norm_num)

private theorem trial_r4 : Estimate (fun p => ‖p.1‖^4 * ‖T p‖^2) 4 :=
  trial_radius radial4 fourth_check _ (by norm_num) (by norm_num)

private theorem a_value (p : P) : poly aList p = poly trial p - 4 * poly bList p := by
  simp only [poly,aList,bList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [Term.value]
  push_cast
  ring

private theorem neg_value (p : P) : poly minusTwoB p = -2 * poly bList p := by
  simp only [poly,minusTwoB,bList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Term.value]
  push_cast
  ring

private theorem D_sq (p : P) :
    ‖D p‖ ^ 2 = Hylleraas.scale ^ 2 * (poly aList p - ‖p.1‖^2 * poly bList p)^2 := by
  change ‖((Hylleraas.scale * poly trial p : ℝ) : ℂ) - B p‖ ^ 2 = _
  rw [B,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,a_value]
  ring

-- The exchange average of r^(2l) (A - r² b)² uses three radial weights.
private theorem diff_radius {q r s : List Term} {n : ℕ} {t : ℤ} (hq : Radial q n)
    (hr : Radial r (n+2)) (hs : Radial s (n+4)) (hc : diffMatrix q r s ≤ t)
    (b : ℝ) (hb : 0 ≤ b) (ht : (t:ℝ) ≤ 256*b*8990000000000) :
    Estimate (fun p => ‖p.1‖^n * ‖D p‖^2) b := by
  have ha : aList.all (fun w => 0 < w.a) = true := by decide +kernel
  have h := plus (plus (matrix_bound aList aList q ha) (matrix_bound aList minusTwoB r ha))
    (matrix_bound bList bList s (by decide))
  refine averaged h hc _ _ ((continuous_fst.norm.pow n).mul (D_cont.norm.pow 2))
    (fun p => by positivity) hb ht ?_
  intro p
  simp only [D_sq,poly_swap,Prod.fst_swap,hq p,hr p,hs p,neg_value,pow_add]
  ring

private theorem diff_mass : Estimate (fun p => ‖D p‖^2) (41/1000) := by
  simpa only [pow_zero,one_mul] using
    diff_radius radial0 radial2 radial4 diff_check (41/1000) (by norm_num) (by norm_num)

private theorem diff_r2 : Estimate (fun p => ‖p.1‖^2 * ‖D p‖^2) (27/1000) :=
  diff_radius radial2 radial4 radial6 diff_radius_check _ (by norm_num) (by norm_num)

private theorem diff_r4 : Estimate (fun p => ‖p.1‖^4 * ‖D p‖^2) (1/10) :=
  diff_radius radial4 radial6 radial8 diff_fourth_check _ (by norm_num) (by norm_num)

private theorem d2_val (p : P) : poly d2 p = ‖p.1+p.2‖^2 := by
  norm_num [poly,d2,Term.value,stu,norm_sub_sq_real,norm_add_sq_real]
  ring

private theorem d4_val (p : P) : poly d4 p = ‖p.1+p.2‖^4 := by
  rw [show ‖p.1+p.2‖^4 = (‖p.1+p.2‖^2)^2 by ring,← d2_val]
  norm_num [poly,d4,d2,Term.value,stu]
  ring

private def vector (n : ℕ) (p : P) := ‖p.1+p.2‖^n * ‖T p‖^2

private theorem vec2 : Estimate (vector 2) (2257/1000) := by
  refine scaled (matrix_bound trial trial d2 trial_pos) vector_check _ _ 1 (by norm_num)
    (by norm_num) (by norm_num) fun p => ?_
  rw [vector,d2_val,T_sq]
  ring

private theorem vec4 : Estimate (vector 4) 11 := by
  refine scaled (matrix_bound trial trial d4 trial_pos) vector_fourth_check _ _ 1 (by norm_num)
    (by norm_num) (by norm_num) fun p => ?_
  rw [vector,d4_val,T_sq]
  ring

private def axisMoment (n : ℕ) (i : Fin 3) (p : P) :=
  (p.1 i + p.2 i)^2 * vector n p

private theorem equal_axes (n : ℕ) (i : Fin 3) :
    (∫ p, axisMoment n i p) = ∫ p, axisMoment n 2 p := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i (2 : Fin 3))
  have he (x : Space) : e x i = x 2 := by
    change x ((Equiv.swap i (2 : Fin 3)).symm i) = x 2
    simp
  let E := e.toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving (E.prodCongr E) := e.measurePreserving.prod e.measurePreserving
  rw [← h.integral_comp' (axisMoment n i)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  have hs : stu (e p.1,e p.2) = stu p := by
    simp only [stu,← map_sub,e.norm_map]
  change axisMoment n i (e p.1,e p.2) = _
  simp only [axisMoment,vector,he,← map_add,e.norm_map,T_sq,poly,hs]

private theorem sum_axes (n : ℕ) (p : P) :
    ∑ i, axisMoment n i p = vector (n+2) p := by
  have e : ∑ i, (p.1 i + p.2 i)^2 = ‖p.1+p.2‖^2 := by
    simpa only [PiLp.add_apply,Real.norm_eq_abs,sq_abs] using
      (EuclideanSpace.norm_sq_eq (p.1+p.2)).symm
  simp only [axisMoment,← Finset.sum_mul,e,vector,pow_add]
  ring

private theorem axis_bound (n : ℕ) {b : ℝ} (h : Estimate (vector (n+2)) b) :
    Estimate (axisMoment n 2) (b/3) := by
  have hc := T_cont
  have hn (i : Fin 3) (p : P) : 0 ≤ axisMoment n i p := by
    unfold axisMoment vector
    positivity
  have hi (i) : Integrable (axisMoment n i) := by
    refine h.1.mono' (show Continuous (axisMoment n i) by
      unfold axisMoment vector; fun_prop).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (hn i p),← sum_axes]
    exact Finset.single_le_sum (fun j _ => hn j p) (Finset.mem_univ i)
  have he := h.2
  simp_rw [← sum_axes n] at he
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  simp only [equal_axes n,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at he
  exact ⟨hi _,by linarith only [he]⟩

private theorem dipole2 : heDipoleSq he22Spatial ≤ 2257/3000 := by
  have h := (axis_bound 0 vec2).2
  simp only [axisMoment,vector,pow_zero,one_mul,T] at h
  exact h.trans (by norm_num)

-- Bound the fourth component moment by averaging Dᵢ² |D|² over the axes.
private theorem dipole4 :
    Estimate (fun p => (p.1 2 + p.2 2)^4 * ‖T p‖^2) (11/3) := by
  have h := axis_bound 2 vec4
  have he (p : P) : (p.1 2 + p.2 2)^4 * ‖T p‖^2 ≤ axisMoment 2 2 p := by
    have hn : (p.1 2 + p.2 2)^2 ≤ ‖p.1+p.2‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [PiLp.add_apply,Real.norm_eq_abs,sq_abs] using
        (Finset.single_le_sum (f := fun i => ‖(p.1+p.2) i‖^2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ (2 : Fin 3)))
    unfold axisMoment vector
    rw [show (p.1 2+p.2 2)^4 = (p.1 2+p.2 2)^2*(p.1 2+p.2 2)^2 by ring,mul_assoc]
    gcongr
  have hi : Integrable (fun p : P => (p.1 2 + p.2 2)^4 * ‖T p‖^2) := by
    have := T_cont
    refine h.1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact he p
  exact ⟨hi,(integral_mono hi h.1 he).trans h.2⟩

open OAI.Coulomb (fiberContract fiberContract_memLp tensorPair_memLp integral_tensorPair
  inner_toLp_complex norm_toLp_sq_complex integrable_star_mul memLp_fiber_ae)

private def contraction (f : P → ℂ) := fiberContract (μ := volume) he1sOrbital f

private theorem one_mass :
    (∫ x, star (he1sOrbital x) * he1sOrbital x) = 1 := by
  rw [← inner_toLp_complex he1sOrbital_mem he1sOrbital_mem,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,norm_toLp_sq_complex he1sOrbital_mem,
    he1sOrbital_mass,Complex.ofReal_one]

private theorem projection_le {f : P → ℂ} (hf : MemLp f 2) :
    (∫ p, ‖f p - contraction f p.1 * he1sOrbital p.2‖^2) ≤ ∫ p, ‖f p‖^2 := by
  let a := contraction f
  let v := fun p : P => a p.1 * he1sOrbital p.2
  have ha : MemLp a 2 := fiberContract_memLp he1sOrbital_mem hf
  have hv : MemLp v 2 := tensorPair_memLp ha he1sOrbital_mem
  have he : ⟪hv.toLp v,hf.toLp f⟫_ℂ = ↑(∫ x, ‖a x‖^2) := by
    rw [inner_toLp_complex]
    refine (integral_tensorPair ha he1sOrbital_mem hf).trans ?_
    change (∫ x, star (a x) * a x) = _
    rw [← inner_toLp_complex ha ha,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,norm_toLp_sq_complex ha]
  have hm : (∫ p, ‖v p‖^2) = ∫ x, ‖a x‖^2 := by
    simp only [v,norm_mul,mul_pow]
    rw [Measure.volume_eq_prod,integral_prod_mul (fun x => ‖a x‖^2) (fun x => ‖he1sOrbital x‖^2),
      he1sOrbital_mass,mul_one]
  change (∫ p, ‖(f-v) p‖^2) ≤ _
  rw [← norm_toLp_sq_complex (hf.sub hv),MemLp.toLp_sub hf hv,norm_sub_sq (𝕜 := ℂ),
    inner_re_symm,he,norm_toLp_sq_complex hf,norm_toLp_sq_complex hv,hm]
  change (∫ p, ‖f p‖^2) - 2 * (∫ x, ‖a x‖^2) + (∫ x, ‖a x‖^2) ≤ _
  linarith only [show 0 ≤ ∫ x, ‖a x‖^2 from integral_nonneg fun _ => sq_nonneg _]

private theorem B_separable (x : Space) : ∃ c : ℂ, ∀ y, B (x,y) = c * he1sOrbital y := by
  refine ⟨↑(Hylleraas.scale * ((4+‖x‖^2) * 5000000) * Real.exp (-2*‖x‖) /
    Real.sqrt (8/Real.pi) : ℝ), fun y => ?_⟩
  rw [B,he1sOrbital,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  norm_num [poly,bList,Term.value,stu]
  rw [show -(2 * (‖x‖ + ‖y‖)) = -(2 * ‖x‖) + -(2 * ‖y‖) by ring,Real.exp_add,
    ← mul_assoc _ (Real.sqrt 8 / Real.sqrt Real.pi) _,div_mul_cancel₀ _ (by positivity)]
  ring

variable {φ : Wave}

private def residual (φ : Wave) (p : P) := φ p.1 p.2 - B p

private theorem weighted_projection (h : IsHeGroundSpatialSinglet φ)
    (w : Space → ℝ) (hw : MemLp (fun p : P => (w p.1 : ℂ) * residual φ p) 2) :
    (∫ p : P, w p.1 ^ 2 * ‖heQ1s φ p.2 p.1‖^2) ≤
      ∫ p : P, w p.1 ^ 2 * ‖residual φ p‖^2 := by
  let f := fun p : P => (w p.1 : ℂ) * residual φ p
  have hs := (he_ground_spatial_iff.mp h).1
  have hc : ∀ᵐ x : Space, ∀ y, f (x,y) - contraction f x * he1sOrbital y =
      (w x:ℂ) * heQ1s φ y x := by
    filter_upwards [memLp_fiber_ae h.mem] with x hx
    obtain ⟨c,hc⟩ := B_separable x
    have hi : Integrable (fun y => star (he1sOrbital y) * φ x y) :=
      integrable_star_mul he1sOrbital_mem hx
    have hj := (integrable_star_mul he1sOrbital_mem he1sOrbital_mem).const_mul c
    have e : contraction f x =
        (w x:ℂ) * ((∫ y, star (he1sOrbital y) * φ y x) - c) := by
      change (∫ y, star (he1sOrbital y) * f (x,y)) = _
      have id (y : Space) : star (he1sOrbital y) * f (x,y) =
          (w x:ℂ) * (star (he1sOrbital y) * φ x y -
            c * (star (he1sOrbital y) * he1sOrbital y)) := by
        simp only [f,residual,hc]
        ring
      simp_rw [id,← hs x]
      rw [integral_const_mul,integral_sub hi hj,integral_const_mul,
        one_mass,mul_one]
    intro y
    rw [e]
    simp only [f,residual,hc,hs x,heQ1s,heProj1s]
    ring
  have hp := projection_le (f := f) hw
  have eq : (fun p : P => ‖f p - contraction f p.1 * he1sOrbital p.2‖^2) =ᵐ[volume]
      fun p => w p.1 ^ 2 * ‖heQ1s φ p.2 p.1‖^2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space))).ae hc] with p hx
    rw [show f p - contraction f p.1 * he1sOrbital p.2 = _ from hx p.2,scaled_norm_sq]
  rw [integral_congr_ae eq] at hp
  simpa only [f,scaled_norm_sq] using hp

private theorem gap : 2/5 < heBareGap := by
  unfold heBareGap
  linarith only [real_he_22_upper]

private theorem radius (h : IsHeGroundSpatialSinglet φ)
    (hd : l2Distance φ he22Spatial ≤ 3/500) :
    heOneElectronR2 φ < 13/10 ∧ heOneElectronR4 φ ≤ 9 := by
  have hn : 0 ≤ heOneElectronR2 φ := integral_nonneg fun _ => by positivity
  have hm := h.bare_moments
  have hg : heOneElectronR2 φ ≤ 15/4 := by
    apply hm.1.trans
    rw [div_le_iff₀ heBareGap_pos]
    linarith only [gap]
  have hv : heR2Variance φ ≤ 5 * heOneElectronR2 φ := by
    apply hm.2.1.trans
    rw [div_le_iff₀ heBareGap_pos]
    linarith only [mul_le_mul_of_nonneg_right gap.le hn]
  unfold heR2Variance at hv
  have h₁ : Real.sqrt (heOneElectronR4 φ) ≤ 6 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [hv,hg,pow_le_pow_left₀ hn hg 2]⟩
  have h₂ : Real.sqrt (heOneElectronR4 he22Spatial) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,trial_r4.2.trans (by norm_num)⟩
  have ht : heOneElectronR2 he22Spatial ≤ 6/5 := trial_r2.2
  have hr := h.compare_radius he22Spatial_memLp trial_r4.1 hd
  have hb : heOneElectronR2 φ < 13/10 := by linarith only [hr,ht,h₁,h₂]
  exact ⟨hb,by linarith only [hb,hv,pow_le_pow_left₀ hn hb.le 2]⟩

private theorem dipole (h : IsHeGroundSpatialSinglet φ)
    (hd : l2Distance φ he22Spatial ≤ 3/500) : heDipoleSq φ < 4/5 := by
  have h₁ : Real.sqrt (heDipoleFourth φ) ≤ 28/5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num,h.bare_moments.2.2.2.trans ?_⟩
    rw [div_le_iff₀ (pow_pos heBareGap_pos _)]
    linarith only [pow_le_pow_left₀ (by norm_num) gap.le 2]
  have h₂ : Real.sqrt (heDipoleFourth he22Spatial) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,dipole4.2.trans (by norm_num)⟩
  have hr := h.compare_dipole he22Spatial_memLp dipole4.1 hd
  linarith only [hr,dipole2,h₁,h₂]

private theorem D_mem : MemLp D 2 :=
  (memLp_two_iff_integrable_sq_norm D_cont.aestronglyMeasurable).mpr diff_mass.1

private theorem residual_mem (h : IsHeGroundSpatialSinglet φ) : MemLp (residual φ) 2 := by
  have he : residual φ = (fun p : P => φ p.1 p.2) - T + D := by
    ext p
    simp [residual,D,sub_add_sub_cancel]
  rw [he]
  exact (h.mem.sub he22Spatial_memLp).add D_mem

private theorem residual_close (φ : Wave) :
    Real.sqrt (∫ p, ‖residual φ p - D p‖^2) = l2Distance φ he22Spatial := by
  simp only [residual,D,sub_sub_sub_cancel_right,T,l2Distance]

private theorem occupancy (h : IsHeGroundSpatialSinglet φ)
    (hd : l2Distance φ he22Spatial ≤ 3/500) : heProjectedOccupancy φ < 19/400 := by
  have hm := residual_mem h
  have hw : MemLp (fun p : P => ((1:ℝ):ℂ) * residual φ p) 2 := by simpa using hm
  have hp := weighted_projection h (fun _ => 1) hw
  simp only [one_pow,one_mul] at hp
  have hs : heProjectedOccupancy φ = ∫ p : P, ‖heQ1s φ p.2 p.1‖^2 :=
    (integral_prod_swap (fun p : P => ‖heQ1s φ p.1 p.2‖^2)).symm
  rw [hs]
  apply lt_of_le_of_lt hp
  have h₁ : ‖hm.toLp _ - D_mem.toLp _‖ ≤ 3/500 := by
    rw [← MemLp.toLp_sub hm D_mem,← Real.sqrt_sq (norm_nonneg _),
      norm_toLp_sq_complex (hm.sub D_mem)]
    exact (residual_close φ).trans_le hd
  have h₂ : ‖D_mem.toLp _‖ ≤ 21/100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [norm_toLp_sq_complex D_mem]
    exact diff_mass.2.trans (by norm_num)
  have h₃ : ‖hm.toLp _‖ ≤ 27/125 := by
    linarith only [h₁,h₂,norm_le_norm_sub_add (hm.toLp _) (D_mem.toLp _)]
  rw [← norm_toLp_sq_complex hm]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) (by norm_num)

private theorem residual_point (x y z : ℂ) :
    ‖x-z‖^2 ≤ 4 * ‖x‖^2 + 4 * ‖y‖^2 + 2 * ‖y-z‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  have k := pow_le_pow_left₀ (norm_nonneg _) (show ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ by
    simpa only [dist_eq_norm] using dist_triangle x y z) 2
  linarith only [h,k,sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x-y‖-‖y-z‖)]

private theorem residual_r4 (h : IsHeGroundSpatialSinglet φ) (hr : heOneElectronR4 φ ≤ 9) :
    Estimate (fun p => ‖p.1‖^4 * ‖residual φ p‖^2) 64 := by
  let f := fun p : P => ‖p.1‖^4 * ‖φ p.1 p.2‖^2
  let g := fun p : P => ‖p.1‖^4 * ‖T p‖^2
  let k := fun p : P => ‖p.1‖^4 * ‖D p‖^2
  have hf : Integrable f := h.radius_fourth_integrable
  have hg : Integrable g := trial_r4.1
  have hk : Integrable k := diff_r4.1
  have hj : Integrable (fun p => 4*f p + 4*g p) := (hf.const_mul 4).add (hg.const_mul 4)
  have hu : Integrable (fun p => 4*f p + 4*g p + 2*k p) := hj.add (hk.const_mul 2)
  have he (p : P) : ‖p.1‖^4 * ‖residual φ p‖^2 ≤ 4*f p + 4*g p + 2*k p := by
    unfold f g k residual D
    linarith only [mul_le_mul_of_nonneg_left (residual_point (φ p.1 p.2) (T p) (B p))
      (pow_nonneg (norm_nonneg p.1) 4)]
  have hi : Integrable (fun p : P => ‖p.1‖^4 * ‖residual φ p‖^2) := by
    refine hu.mono' ((continuous_fst.norm.pow 4).aestronglyMeasurable.mul
      ((residual_mem h).aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact he p
  refine ⟨hi,(integral_mono hi hu he).trans ?_⟩
  rw [integral_add hj (hk.const_mul 2),
    integral_add (hf.const_mul 4) (hg.const_mul 4),integral_const_mul,integral_const_mul,
    integral_const_mul]
  have ht : (∫ p, g p) ≤ 4 := trial_r4.2
  have hd : (∫ p, k p) ≤ 1/10 := diff_r4.2
  change (∫ p, f p) ≤ 9 at hr
  linarith only [ht,hd,hr]

private theorem cross (h : IsHeGroundSpatialSinglet φ) (hr : heOneElectronR4 φ ≤ 9)
    (hd : l2Distance φ he22Spatial ≤ 3/500) : heCrossProjectedR2 φ < 41/500 := by
  have hm := residual_mem h
  have hi := residual_r4 h hr
  have h₂ : Integrable (fun p : P => ‖p.1‖^2 * ‖residual φ p‖^2) := by
    refine (hm.norm.integrable_sq.add hi.1).mono'
      ((continuous_fst.norm.pow 2).aestronglyMeasurable.mul
        (hm.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards with p
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ‖p.1‖^2 *
      ‖residual φ p‖^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show ‖p.1‖^2 ≤ 1 + ‖p.1‖^4 by nlinarith [sq_nonneg (‖p.1‖^2-1)])
      (sq_nonneg ‖residual φ p‖)]
  have hw := weight_mem hm (w := fun p => ‖p.1‖) continuous_fst.norm h₂
  apply lt_of_le_of_lt (weighted_projection h (fun x => ‖x‖) hw)
  have e (x : Space) : (‖x‖^2)^2 = ‖x‖^4 := by ring
  have hc := moment_comparison hm D_mem (w := fun p => ‖p.1‖^2) (by fun_prop)
    (by simpa only [e] using hi.1) (by simpa only [e] using diff_r4.1)
  simp only [e,residual_close] at hc
  have hg : Real.sqrt (∫ p : P, ‖p.1‖^4 * ‖residual φ p‖^2) ≤ 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hi.2.trans (by norm_num)⟩
  have ht : Real.sqrt (∫ p : P, ‖p.1‖^4 * ‖D p‖^2) ≤ 1/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,diff_r4.2.trans (by norm_num)⟩
  refine hc.trans_lt ((add_le_add diff_r2.2
    (mul_le_mul hd (add_le_add hg ht) (by positivity) (by norm_num))).trans_lt ?_)
  norm_num

end HeMoment

open HeMoment in
theorem real_he_projected_moments :
    ∃ φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ,
      IsHeGroundSpatialSinglet φ ∧
      heProjectedOccupancy φ < (19 / 400 : ℝ) ∧
      heCrossProjectedR2 φ < (41 / 500 : ℝ) ∧
      heOneElectronR2 φ < (13 / 10 : ℝ) ∧
      heDipoleSq φ < (4 / 5 : ℝ) ∧
      heOddPolarizability φ < (4 : ℝ) := by
  obtain ⟨Φ,hn,he,_,hd⟩ := real_he_ground_simple_and_close
  obtain ⟨φ,h,hm⟩ := he_ground_spatial_of_graph hn he
  have ht : SpinValue he22NormalizedValue he22Spatial := he22NormalizedValue_ae
  have hclose := (spin_distance hm.spinValue ht).trans_le hd
  obtain ⟨hr,hr4⟩ := HeMoment.radius h hclose
  have hdip := HeMoment.dipole h hclose
  refine ⟨φ,h,occupancy h hclose,HeMoment.cross h hr4 hclose,hr,hdip,
    (heOddPolarizability_bare h).trans_lt ?_⟩
  rw [div_lt_iff₀ heBareGap_pos]
  linarith only [hdip,HeMoment.gap]

end
end W4Ionization.Unconditional
