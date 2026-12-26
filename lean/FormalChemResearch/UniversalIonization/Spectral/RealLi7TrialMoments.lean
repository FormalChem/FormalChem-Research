module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7TrialArithmetic
public import FormalChemResearch.UniversalIonization.Spectral.RealHe22Trial
public import FormalChemResearch.UniversalIonization.Spectral.RealHeGroundMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Li7
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace Trial

-- Error accounting for balanced base B. Terms above the selected digit
-- contribute multiples of B, lower terms contribute less than half a unit.
def Near (v w k : ℤ) : Prop :=
  |w| ≤ k ∧ ∃ z : ℤ, |v - (w + z*B)*B^target| * B ≤ k * B^target

private theorem base_pos : 1 ≤ B := by decide +kernel
private theorem place_pos : 0 < B^target := pow_pos (by have := base_pos; omega) _

private theorem Near.add {v w k x y r : ℤ} (h : Near v w k) (g : Near x y r) :
    Near (v+x) (w+y) (k+r) := by
  obtain ⟨hv,a,ha⟩ := h
  obtain ⟨hx,b,hb⟩ := g
  refine ⟨(abs_add_le _ _).trans (add_le_add hv hx),a+b,?_⟩
  rw [show v+x-(w+y+(a+b)*B)*B^target =
      (v-(w+a*B)*B^target)+(x-(y+b*B)*B^target) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by have := base_pos; omega : 0 ≤ B)).trans ?_
  rw [add_mul,add_mul k r]
  exact add_le_add ha hb

private theorem Near.mono {v w k l : ℤ} (h : Near v w k) (hl : k ≤ l) : Near v w l :=
  ⟨h.1.trans hl,h.2.imp fun _ hz => hz.trans (mul_le_mul_of_nonneg_right hl place_pos.le)⟩

private theorem Near.zero : Near 0 0 0 := ⟨by simp,0,by simp⟩

private theorem Near.result {v w k : ℤ} (h : Near v w k) (hk : 2*k < B) : digit v = w := by
  obtain ⟨hw,z,hz⟩ := h
  have hp := place_pos
  have hb := base_pos
  have hlt : 2 * |v - (w + z*B)*B^target| < B^target := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ B by omega)
    linarith only [hz,mul_lt_mul_of_pos_right hk hp]
  have hm := abs_le.mp hw
  have hp' := neg_le_abs (v - (w + z*B)*B^target)
  have hp'' := le_abs_self (v - (w + z*B)*B^target)
  unfold digit
  rw [(Int.ediv_eq_iff_of_pos hp).mpr (show (w+z*B)*B^target ≤ v+B^target/2 ∧
    v+B^target/2 < (w+z*B)*B^target+B^target from by omega)]
  rw [add_right_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem near_single (n : ℕ) (c k : ℤ) (hc : |c| ≤ k) :
    Near (c*B^n) (if n = target then c else 0) k := by
  have hb := base_pos
  have hn := (abs_nonneg c).trans hc
  have hk := mul_nonneg hn place_pos.le
  rcases lt_trichotomy n target with h|h|h
  · refine ⟨by rw [ite_eq_right h.ne,abs_zero]; exact hn,0,?_⟩
    rw [ite_eq_right h.ne,zero_mul,add_zero,zero_mul,sub_zero,abs_mul,
      abs_of_nonneg (pow_nonneg (by omega : 0 ≤ B) n),mul_assoc,← pow_succ]
    exact mul_le_mul hc (pow_le_pow_right₀ hb h) (by positivity) hn
  · subst n
    exact ⟨by simpa using hc,0,by simpa using hk⟩
  · refine ⟨by rw [ite_eq_right h.ne',abs_zero]; exact hn,c * B^(n-target-1),?_⟩
    rw [ite_eq_right h.ne',zero_add,mul_assoc c,← pow_succ,mul_assoc,← pow_add,
      show n-target-1+1+target=n by omega,sub_self,abs_zero,zero_mul]
    exact hk

private theorem select (n i : ℕ) (hi : i < n) (v : ℕ → ℤ) (w k : ℤ)
    (h : ∀ j < n, Near (v j) (if j=i then w else 0) k) :
    Near ((List.range n).map v).sum w (n*k) := by
  have aux (xs : List ℕ) (hs : ∀ j ∈ xs, j < n) :
      Near (xs.map v).sum (xs.map fun j => if j=i then w else 0).sum (xs.length*k) := by
    induction xs with
    | nil => simpa using Near.zero
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,
        one_mul,add_comm ((xs.length:ℤ)*k)]
      exact (h a (hs a List.mem_cons_self)).add (ih fun j hj => hs j (List.mem_cons_of_mem _ hj))
  have key (m : ℕ) : ((List.range m).map fun j => if j=i then w else 0).sum =
      if i < m then w else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      split_ifs <;> omega
  simpa only [key,ite_eq_left hi,List.length_range] using aux (List.range n)
    (fun _ hj => List.mem_range.mp hj)

def Pick (f : Coeff → ℤ) := f = Coeff.c ∨ f = Coeff.l ∨ f = Coeff.p

private theorem angle_size {j l : ℕ} (hj : j < 9) (hl : l < 13) {f : Coeff → ℤ} (hf : Pick f) :
    |f (angle j l)| ≤ 2^52 := by
  have h : ∀ j : Fin 9, ∀ l : Fin 13,
      (angle j l).c.natAbs ≤ 2^52 ∧ (angle j l).l.natAbs ≤ 2^52 ∧
      (angle j l).p.natAbs ≤ 2^52 := by decide +kernel
  have hh := h ⟨j,hj⟩ ⟨l,hl⟩
  dsimp only at hh
  rcases hf with rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> omega

private theorem radial_size (a d : ℕ) (hd : d < 23) : |radial a d| ≤ 2^645 := by
  have h : ∀ i : Fin 23, common * fact (i.val-1) * 2^i.val ≤ 2^645 := by decide +kernel
  have hh := h ⟨d,hd⟩
  unfold radial
  rw [Int.ofNat_eq_natCast,abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_le_self common (a^d)))).trans hh

private theorem contraction (a d j l : ℕ) (hd : d < 23) (hj : j < 9) (hl : l < 13)
    (c : ℤ) (hc : |c| ≤ 2^153) {f : Coeff → ℤ} (hf : Pick f) :
    Near (c*B^(slot d j l)*rad a*ang f) (c * radial a d * f (angle j l)) (2^864) := by
  unfold rad ang
  rw [← List.sum_map_mul_left (List.range 23),← List.sum_map_mul_right]
  refine Near.mono (select 23 d hd _ _ (9*(13*2^850)) ?_) (by decide +kernel)
  intro e he
  rw [← List.sum_map_mul_left]
  refine select 9 j hj _ _ (13*2^850) ?_
  intro i hi
  rw [← List.sum_map_mul_left]
  refine select 13 l hl _ _ (2^850) ?_
  intro k hk
  let n := slot d j l + 117*(22-e) + (116-(13*i+k))
  have hn : n = target ↔ e=d ∧ i=j ∧ k=l := by unfold n slot target; omega
  have hbound : |c * radial a e * f (angle i k)| ≤ 2^850 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hc (radial_size a e he) (abs_nonneg _) (by positivity))
      (angle_size hi hk hf) (abs_nonneg _) (by positivity)).trans (by decide +kernel)
  have h := near_single n _ _ hbound
  simp only [hn] at h
  convert h using 1
  · unfold n
    rw [pow_add,pow_add]
    ring
  · by_cases he' : e = d <;> by_cases hi' : i = j <;> by_cases hk' : k = l <;>
      simp [he',hi',hk']

def Coeff.val (z : Coeff) : ℝ := z.c + z.l * Real.log 2 + z.p * Real.pi^2
def normal : ℝ := Real.pi^2 / (10000^2 * angularScale * (common:ℝ))

theorem normal_pos : 0 < normal := by
  have h : 0 < common := by decide +kernel
  have h' : 0 < angularScale := by decide +kernel
  unfold normal
  positivity

def asAngle (z : Coeff) : Hylleraas.Coeff :=
  ⟨z.c / (angularScale:ℚ),z.l / (angularScale:ℚ),z.p / (angularScale:ℚ)⟩

private theorem angle_eq (j l : ℕ) (hj : j < 9) (hl : l < 13) :
    (angle j l).val = angularScale * (Hylleraas.angle j l).val := by
  have h : ∀ i : Fin 9, ∀ k : Fin 13, asAngle (angle i k) = Hylleraas.angle i k := by
    decide +kernel
  have he : asAngle (angle j l) = Hylleraas.angle j l := h ⟨j,hj⟩ ⟨l,hl⟩
  have ha : (angularScale:ℝ) ≠ 0 := by norm_num [angularScale]
  rw [← he]
  simp only [asAngle,Coeff.val,Hylleraas.Coeff.val]
  push_cast
  field_simp

private theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact,ih,Nat.factorial_succ]

def Eval (F : HeSpatial.P → ℝ) (v k : ℤ) : Prop :=
  Integrable F ∧ ∃ z : Coeff, (∫ p, F p) = normal * z.val ∧
    ∀ f, Pick f → Near (v * ang f) (f z) k

private theorem eval_sum {α : Type} (xs : List α) (F : α → HeSpatial.P → ℝ) (v : α → ℤ)
    {k n : ℤ} (hk : 0 ≤ k) (hn : (xs.length:ℤ) ≤ n)
    (h : ∀ x ∈ xs, Eval (F x) (v x) k) :
    Eval (fun p => (xs.map fun x => F x p).sum) (xs.map v).sum (n*k) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨by simp,⟨0,0,0⟩,by simp [Coeff.val],fun f hf => ?_⟩
    rcases hf with rfl|rfl|rfl <;> simpa using Near.zero.mono (mul_nonneg hn hk)
  | cons a xs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hn
    obtain ⟨ha,x,hx,h1⟩ := h a List.mem_cons_self
    obtain ⟨hs,y,hy,h2⟩ := ih (n := n-1) (by omega) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.sum_cons]
    refine ⟨ha.add hs,⟨x.c+y.c,x.l+y.l,x.p+y.p⟩,?_,fun f hf => ?_⟩
    · rw [integral_add ha hs,hx,hy]
      simp only [Coeff.val,Int.cast_add]
      ring
    have hz := (h1 f hf).add (h2 f hf)
    rw [show k+(n-1)*k = n*k by ring,← add_mul] at hz
    rcases hf with rfl|rfl|rfl <;> exact hz

def Mono.poly (m : Mono) (p : Hylleraas.Triple) := (m.c:ℝ)*p.1^m.i*p.2.1^(2*m.j)*p.2.2^m.k
def Mono.value (m : Mono) (a : ℕ) (p : Hylleraas.Triple) :=
  m.poly p / 10000 * Real.exp (-(a:ℝ)/2*p.1) / Hylleraas.weight p.1 p.2.1 p.2.2
def block (b : Block) (p : HeSpatial.P) :=
  (b.2.map fun m => m.value b.1 (Hylleraas.stu p)).sum
def wave (x : List Block) (p : HeSpatial.P) := (x.map fun b => block b p).sum
def testPoly (t : List Mono) (p : HeSpatial.P) := (t.map fun r => r.poly (Hylleraas.stu p)).sum

def Good (w : Mono) :=
  0 < w.deg ∧ w.deg ≤ 9 ∧ w.j ≤ 3 ∧ w.k ≤ 6 ∧ |w.c| ≤ 2^75
def Small (r : Mono) := r.deg ≤ 4 ∧ r.j ≤ 2 ∧ r.k = 0 ∧ |r.c| ≤ 8

private theorem eval_atom (a b : ℕ) (ha : 0 < a+b) (hd : (a+b)^22 ∣ common)
    (m n r : Mono) (hm : Good m) (hn : Good n) (hr : Small r) :
    Eval (fun p => m.value a (Hylleraas.stu p) * n.value b (Hylleraas.stu p) *
      r.poly (Hylleraas.stu p))
      (m.c * B^m.code * (n.c * B^n.code) * rad (a+b) * (r.c * B^r.code)) (2^864) := by
  let i := m.i+n.i+r.i
  let j := m.j+n.j+r.j
  let l := m.k+n.k+r.k
  let d := m.deg+n.deg+r.deg
  let c := m.c*n.c*r.c
  unfold Good at hm hn
  unfold Small at hr
  have hj : j < 9 := by unfold j; omega
  have hl : l < 13 := by unfold l; omega
  have hd₁ : 0 < d := by unfold d; omega
  have hd₂ : d ≤ 22 := by unfold d; omega
  have hdeg : i+2*j+l=d := by unfold i j l d Mono.deg; ring
  have hx : 0 < ((a+b:ℕ):ℝ) := by exact_mod_cast ha
  have hk := Hylleraas.kernel_integral i j l (hdeg.symm ▸ hd₁) (show 0 < ((a+b:ℕ):ℝ)/2 by positivity)
  have he (p : Hylleraas.Triple) : m.value a p * n.value b p * r.poly p =
      ((c:ℝ)/10000^2)*Hylleraas.kernel i j l (((a+b:ℕ):ℝ)/2) p := by
    simp only [Mono.value,Mono.poly,Hylleraas.kernel,i,j,l,c,Nat.cast_add,Int.cast_mul,mul_add,pow_add,
      show -(((a:ℝ)+b)/2)*p.1 = -(a:ℝ)/2*p.1 + -(b:ℝ)/2*p.1 by ring,Real.exp_add]
    ring
  simp_rw [he]
  let z := angle j l
  let h := c * radial (a+b) d
  refine ⟨hk.1.const_mul _,⟨h*z.c,h*z.l,h*z.p⟩,?_,fun f hf => ?_⟩
  · have hv : (Coeff.mk (h*z.c) (h*z.l) (h*z.p)).val = (h:ℝ)*z.val := by
      simp only [Coeff.val,Int.cast_mul]; ring
    have heq : ((common/(a+b)^d:ℕ):ℝ) = (common:ℝ)/((a+b:ℕ):ℝ)^d := by
      rw [eq_div_iff (by positivity),← Nat.cast_pow,← Nat.cast_mul,
        Nat.div_mul_cancel (dvd_trans (pow_dvd_pow _ hd₂) hd)]
    rw [integral_const_mul,hk.2,hv,angle_eq j l hj hl]
    have hc : (common:ℝ) ≠ 0 := by exact_mod_cast (show common ≠ 0 by decide +kernel)
    have hs : (angularScale:ℝ) ≠ 0 := by norm_num [angularScale]
    unfold normal Hylleraas.moment h radial
    rw [hdeg,fact_eq,Int.cast_mul c, Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,heq,div_pow]
    field_simp
  · have hc : |c| ≤ 2^153 := by
      unfold c
      rw [abs_mul,abs_mul]
      exact (mul_le_mul (mul_le_mul hm.2.2.2.2 hn.2.2.2.2 (abs_nonneg _) (by positivity))
        hr.2.2.2 (abs_nonneg _) (by positivity)).trans (by decide +kernel)
    have heq : slot d j l = m.code+n.code+r.code := by unfold slot d j l Mono.code; unfold slot; ring
    have hz := contraction (a+b) d j l (by omega) hj hl c hc hf
    rw [heq,pow_add,pow_add] at hz
    rw [show m.c*B^m.code*(n.c*B^n.code)*rad (a+b)*(r.c*B^r.code) =
        c*(B^m.code*B^n.code*B^r.code)*rad (a+b) by unfold c; ring]
    rcases hf with rfl|rfl|rfl <;> exact hz

private theorem valid_mono {b : Block} (h : valid b = true) :
    0 < b.1 ∧ b.2.length ≤ 660 ∧ ∀ m ∈ b.2, Good m := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,fun m hm => ?_⟩
  have hv := h.2 m hm
  unfold Good
  rw [abs_le]
  omega

private theorem small_test {t : List Mono} (ht : t = one ∨ t = second ∨ t = fourth) :
    t.length ≤ 3 ∧ ∀ r ∈ t, Small r := by
  rcases ht with rfl|rfl|rfl <;> simp [one,second,fourth,Small,Mono.deg]

private theorem eval_pair (p q : Block) (hp : valid p = true) (hq : valid q = true)
    (hd : (p.1+q.1)^22 ∣ common) (t : List Mono) (ht : t = one ∨ t = second ∨ t = fourth) :
    Eval (fun x => block p x * block q x * testPoly t x)
      (pack p.2 * pack q.2 * rad (p.1+q.1) * pack t) (660*(660*(3*2^864))) := by
  obtain ⟨ha,lp,mp⟩ := valid_mono hp
  obtain ⟨_,lq,mq⟩ := valid_mono hq
  obtain ⟨lt,mt⟩ := small_test ht
  have h := eval_sum p.2
    (fun m x => m.value p.1 (Hylleraas.stu x) * block q x * testPoly t x)
    (fun m => m.c*B^m.code*pack q.2*rad (p.1+q.1)*pack t)
    (k := 660*(3*2^864)) (n := 660) (by positivity) (by exact_mod_cast lp) (by
      intro m hm
      have g := eval_sum q.2
        (fun n x => m.value p.1 (Hylleraas.stu x) * n.value q.1 (Hylleraas.stu x) * testPoly t x)
        (fun n => m.c*B^m.code*(n.c*B^n.code)*rad (p.1+q.1)*pack t)
        (k := 3*2^864) (n := 660) (by positivity) (by exact_mod_cast lq) (by
          intro n hn
          have z := eval_sum t _ _ (k := 2^864) (n := 3) (by positivity) (by exact_mod_cast lt)
            (fun r hr => eval_atom p.1 q.1 (by omega) hd m n r (mp m hm) (mq n hn) (mt r hr))
          simpa only [List.sum_map_mul_left,testPoly,pack] using z)
      simpa only [List.sum_map_mul_right,List.sum_map_mul_left,block,pack] using g)
  simpa only [List.sum_map_mul_right,block,pack] using h

theorem wave_integral (x y : List Block) (t : List Mono) (h : fits x y = true)
    (ht : t = one ∨ t = second ∨ t = fourth) :
    Integrable (fun p => wave x p * wave y p * testPoly t p) ∧
    (∫ p, wave x p * wave y p * testPoly t p) = normal * (integrate x y t).val := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have aux := eval_sum x (fun p z => block p z * wave y z * testPoly t z)
    (fun p => (y.map fun q => pack p.2 * pack q.2 * rad (p.1+q.1)).sum * pack t)
    (k := 3*(660*(660*(3*2^864)))) (n := 3) (by positivity) (by exact_mod_cast h.1.1.1.1) (by
      intro p hp
      have g := eval_sum y (fun q z => block p z * block q z * testPoly t z)
        (fun q => pack p.2 * pack q.2 * rad (p.1+q.1) * pack t)
        (k := 660*(660*(3*2^864))) (n := 3) (by positivity) (by exact_mod_cast h.1.1.1.2)
        (fun q hq => eval_pair p q (h.1.1.2 p hp) (h.1.2 q hq)
          (Nat.dvd_of_mod_eq_zero (eq_of_beq (h.2 p hp q hq))) t ht)
      simpa only [List.sum_map_mul_right,List.sum_map_mul_left,wave] using g)
  simp only [List.sum_map_mul_right] at aux
  obtain ⟨hi,z,hz,he⟩ := aux
  refine ⟨hi,?_⟩
  have eq : integrate x y t = z := by
    unfold integrate read product
    rw [(he Coeff.c (.inl rfl)).result (by decide +kernel),
        (he Coeff.l (.inr (.inl rfl))).result (by decide +kernel),
        (he Coeff.p (.inr (.inr rfl))).result (by decide +kernel)]
  rw [eq]
  exact hz

private theorem checked :
    fits states states = true ∧ fits states images = true ∧ fits images images = true ∧
    fits states hydrogen = true ∧ integrate states states one = massSum ∧
    integrate states images one = energySum ∧ integrate images images one = imageSum ∧
    integrate states hydrogen one = ggSum ∧ integrate states states second = secondSum ∧
    integrate states states fourth = fourthSum ∧ bounds = true := by
  have h := trial_arithmetic
  simp only [trialCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  exact h.2

private theorem unweighted {x y : List Block} (h : fits x y = true) {z : Coeff}
    (e : integrate x y one = z) :
    Integrable (fun p => wave x p * wave y p) ∧ (∫ p, wave x p * wave y p) = normal * z.val := by
  have h' := wave_integral x y one h (.inl rfl)
  rw [e] at h'
  simpa [testPoly,one,Mono.poly] using h'

def den : ℝ := normal * massSum.c
def scale : ℝ := (Real.sqrt den)⁻¹

theorem mass_pos : 0 < (massSum.c:ℝ) := by
  exact_mod_cast (show 0 < massSum.c by decide +kernel)
theorem den_pos : 0 < den := mul_pos normal_pos mass_pos
theorem scale_sq : scale^2 = den⁻¹ := by rw [scale,inv_pow,Real.sq_sqrt den_pos.le]

private theorem rational (z : Coeff) (h : z.l = 0 ∧ z.p = 0) : z.val = z.c := by
  simp [Coeff.val,h.1,h.2]

theorem raw_mass : (∫ p, wave states p * wave states p) = den := by
  rw [(unweighted checked.1 checked.2.2.2.2.1).2,rational massSum (by decide +kernel)]
  rfl

theorem raw_pair : (∫ p, wave states p * wave images p) = normal * energySum.c := by
  rw [(unweighted checked.2.1 checked.2.2.2.2.2.1).2,rational energySum (by decide +kernel)]

theorem raw_square : Integrable (fun p => wave images p * wave images p) ∧
    (∫ p, wave images p * wave images p) = normal * imageSum.val :=
  unweighted checked.2.2.1 checked.2.2.2.2.2.2.1

theorem raw_gg : (∫ p, wave states p * wave hydrogen p) = normal * ggSum.c := by
  rw [(unweighted checked.2.2.2.1 checked.2.2.2.2.2.2.2.1).2,rational ggSum (by decide +kernel)]

theorem raw_second : Integrable (fun p => wave states p * wave states p * testPoly second p) ∧
    (∫ p, wave states p * wave states p * testPoly second p) = normal * secondSum.c := by
  have h := wave_integral states states second checked.1 (.inr (.inl rfl))
  rw [checked.2.2.2.2.2.2.2.2.1,rational secondSum (by decide +kernel)] at h
  exact h

theorem raw_fourth : Integrable (fun p => wave states p * wave states p * testPoly fourth p) ∧
    (∫ p, wave states p * wave states p * testPoly fourth p) = normal * fourthSum.c := by
  have h := wave_integral states states fourth checked.1 (.inr (.inr rfl))
  rw [checked.2.2.2.2.2.2.2.2.2.1,rational fourthSum (by decide +kernel)] at h
  exact h

def Mono.term (w : Mono) (a : ℕ) : Hylleraas.Term := ⟨w.i,w.j,w.k,50*a,w.c⟩
def terms : List Hylleraas.Term := data.flatMap fun b => b.2.map fun m => m.term b.1
def amplitude (p : HeSpatial.P) :=
  (terms.map fun w => w.value (Hylleraas.stu p)).sum

theorem sum_flat {α β : Type} (xs : List α) (f : α → List β) (g : β → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem sum_data (F : ℕ → Mono → List Mono) (g : Hylleraas.Term → ℝ) (p : HeSpatial.P)
    (h : ∀ a w, ((F a w).map fun m => m.value a (Hylleraas.stu p)).sum = g (w.term a)) :
    wave (data.map fun b => (b.1,b.2.flatMap (F b.1))) p = (terms.map g).sum := by
  simp only [wave,block,terms,List.map_map,Function.comp_def,sum_flat,h]

private theorem mass_value (a : ℕ) (w : Mono) (p : Hylleraas.Triple)
    (h : Hylleraas.weight p.1 p.2.1 p.2.2 ≠ 0) :
    ((mass w).map fun m => m.value a p).sum = (w.term a).value p := by
  simp only [mass,Mono.value,Mono.poly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Mono.term,Hylleraas.Term.value,mul_add,pow_add,pow_one]
  push_cast
  rw [show -((50:ℝ)*a)/100 = -(a:ℝ)/2 by ring]
  field_simp
  unfold Hylleraas.weight
  ring

theorem states_ae : wave states =ᵐ[volume] amplitude := by
  filter_upwards [Hylleraas.weight_pos_ae] with p hp
  exact sum_data (fun _ => mass) (fun w => w.value (Hylleraas.stu p)) p
    (fun a w => mass_value a w _ hp.ne')

theorem hydrogen_ae : ∀ᵐ p : HeSpatial.P,
    wave hydrogen p = Real.exp (-3*(‖p.1‖+‖p.2‖)) := by
  filter_upwards [Hylleraas.weight_pos_ae] with p hp
  simp only [hydrogen,wave,block,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [mass_value 6 _ _ hp.ne']
  norm_num [Mono.term,Hylleraas.Term.value,Hylleraas.stu]

theorem amplitude_symm (p : HeSpatial.P) : amplitude p.swap = amplitude p := by
  unfold amplitude
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [Hylleraas.Term.value,Hylleraas.stu,Prod.fst_swap,Prod.snd_swap,
    add_comm ‖p.2‖,norm_sub_rev p.2,pow_mul]
  rw [← neg_sub (‖p.1‖),neg_sq]

theorem amplitude_measurable : Measurable amplitude := by
  unfold amplitude
  generalize terms = l
  induction l with
  | nil => simp [measurable_const]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    have hm : Measurable (fun p => a.value (Hylleraas.stu p)) := by
      unfold Hylleraas.Term.value Hylleraas.stu
      fun_prop
    exact hm.add ih

section
open Hylleraas

private theorem mono_mem (m : Hylleraas.Mono) (a : ℕ) (ha : 0 < a)
    (hm : 0 < m.degree) :
    MemLp (fun p => m.value a (stu p)) 2 := by
  have h : Measurable (fun p => m.value a (stu p)) := by
    unfold Hylleraas.Mono.value stu weight
    fun_prop
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  have hv : 0 < (a:ℝ) := by exact_mod_cast ha
  have hk := kernel_integral (m.i+m.i) (m.j+m.j) (m.k+m.k)
    (by unfold Hylleraas.Mono.degree at hm; omega) (show 0 < (a:ℝ)/100 + a/100 by positivity)
  refine (hk.1.const_mul ((m.c:ℝ)^2/10000^2)).congr ?_
  filter_upwards with p
  simp only [Hylleraas.Mono.value,kernel,mul_add,pow_add,
    show -((a:ℝ)/100+a/100)*(stu p).1 =
      -(a:ℝ)/100*(stu p).1 + -(a:ℝ)/100*(stu p).1 by ring,Real.exp_add]
  ring

private theorem term_solution (w : Hylleraas.Term) (hw : w ∈ terms) :
    Solution w.field.val w.rhs w.field.grad := by
  have H : terms.all (fun v => 0 < v.a && v.image.all fun m => 0 < m.degree) = true := by
    decide +kernel
  have h := List.all_eq_true.mp H w hw
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨w.mem h.1,w.grad_mem h.1,?_,w.field.sm,w.field.sg,w.field.diff,
    regular_ae.mono fun _ hx => w.action hx⟩
  have poly_mem (l : List Hylleraas.Mono) (hl : ∀ m ∈ l, 0 < m.degree) :
      MemLp (fun p => polynomial l w.a (stu p)) 2 := by
    induction l with
    | nil => exact MemLp.zero'
    | cons m l ih =>
      exact (mono_mem m _ h.1 (hl m List.mem_cons_self)).add
        (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))
  exact (poly_mem _ h.2).comp_measurePreserving pt_mp

private theorem list_sol (l : List Hylleraas.Term) (hl : ∀ w ∈ l, w ∈ terms) :
    Solution (valueSum l) (Hylleraas.imageSum l) (gradSum l) := by
  induction l with
  | nil =>
    change Solution (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    have he (k : K) (x : X) : D k (fun _ => 0) x = 0 := deriv_const _ _
    refine ⟨MemLp.zero',fun _ => MemLp.zero',MemLp.zero',fun _ _ => contDiffAt_const,
      fun _ _ _ => contDiffAt_const,fun k x _ => he k x,?_⟩
    filter_upwards with x
    simp [lap,he]
  | cons w l ih =>
    exact (term_solution w (hl w List.mem_cons_self)).add
      (ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)))

theorem solution : Solution (valueSum terms) (Hylleraas.imageSum terms) (gradSum terms) :=
  list_sol _ fun _ h => h

theorem value_symm : Symm (valueSum terms) := fun x =>
  congrArg List.sum (List.map_congr_left (fun w _ => w.symmetric x))

theorem output_symm : Symm (Hylleraas.imageSum terms) := fun x =>
  congrArg List.sum (List.map_congr_left (fun w _ => poly_symmetric w.image w.a x))

theorem value_eq (x : X) : valueSum terms x = amplitude (pt x) := by
  simp only [valueSum,amplitude,field_value]

theorem value_ae : valueSum terms =ᵐ[volume] fun x => wave states (pt x) := by
  filter_upwards [pt_mp.quasiMeasurePreserving.ae states_ae] with x hx
  exact (value_eq x).trans hx.symm

def graph : fermionGraph 2 := solution.graph value_symm
theorem graph_val : fermionGraphValue 2 graph = Hylleraas.singlet solution.mem value_symm :=
  solution.graph_value value_symm

theorem graph_mass : ‖fermionGraphValue 2 graph‖^2 = den := by
  rw [graph_val,norm_sq_eq_re_inner (𝕜 := ℂ),singlet_inner,← raw_mass]
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => wave states p * wave states p))
  exact integral_congr_ae (value_ae.mono fun _ hx => congrArg (fun z => z*z) hx)

end
end Trial

open Trial

def trialPhi : HeSpatial.Wave := fun x y => ↑(scale * amplitude (x,y))
def trialU : HeSpatial.H1 := (scale:ℂ) • solution.spatial
def trialG : fermionGraph 2 := (scale:ℂ) • graph

theorem trial_rep : HeSpatial.Represents trialU trialPhi := by
  filter_upwards [Lp.coeFn_smul (scale:ℂ) (Hylleraas.asLp solution.mem),
    Hylleraas.asLp_ae solution.mem] with x hx hy
  change ((scale:ℂ) • Hylleraas.asLp solution.mem) x = ↑(scale * amplitude (Hylleraas.pt x))
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,value_eq,Complex.ofReal_mul]

theorem trial_symm (x y : Space) : trialPhi x y = trialPhi y x := by
  unfold trialPhi
  rw [show amplitude (x,y) = amplitude (y,x) from amplitude_symm (y,x)]

theorem trial_exchange : HeSpatial.exchange trialU = trialU :=
  HeSpatial.rep_exchange trial_rep trial_symm

theorem trial_lift : HeSpatial.lift trialU = trialG := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  rw [HeSpatial.lift_slot,HeSpatial.slot,trial_exchange]
  change _ = (scale:ℂ) • heSingletSpin i • solution.spatial
  unfold heSingletSpin HeSpatial.c trialU
  split_ifs <;> simp [smul_comm (scale:ℂ)]

theorem trial_norm : ‖fermionGraphValue 2 trialG‖^2 = 1 := by
  rw [trialG,map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    scale_sq,graph_mass,inv_mul_cancel₀ den_pos.ne']

theorem trialU_norm : ‖HeSpatial.val trialU‖^2 = 1 :=
  by rw [← HeSpatial.lift_mass,trial_lift,trial_norm]

theorem trial_measurable : Measurable (fun p : HeSpatial.P => trialPhi p.1 p.2) :=
  Complex.continuous_ofReal.measurable.comp (measurable_const.mul amplitude_measurable)

/-- Integral of the unnormalized 55-term trial with the physical denominator. -/
theorem trial_raw_norm :
    (∫ p, (amplitude p / 10^14)^2) =
      Real.pi^2 * (381339283566015164201126571913601204927766722227331993365768539250655219787212265098304781702265540287 /
        125524811297195693163756840979111399346208625953918508184371200000000000000000000000000000000000000000000 : ℝ) := by
  have h : (∫ p, amplitude p ^ 2) = den := by
    rw [← raw_mass]
    apply integral_congr_ae
    filter_upwards [states_ae] with p hp
    rw [hp,sq]
  simp_rw [div_pow,integral_div,h,den,normal]
  unfold angularScale common massSum
  push_cast
  ring

theorem trial_norm_integral : (∫ p : HeSpatial.P, ‖trialPhi p.1 p.2‖^2) = 1 := by
  calc
    _ = ∫ p, scale^2 * (wave states p * wave states p) := by
      apply integral_congr_ae
      filter_upwards [states_ae] with p hp
      rw [hp,trialPhi,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq (amplitude p)]
    _ = 1 := by
      rw [integral_const_mul,scale_sq,raw_mass,inv_mul_cancel₀ den_pos.ne']

theorem trial_mem : MemLp (fun p : HeSpatial.P => trialPhi p.1 p.2) 2 :=
  (memLp_two_iff_integrable_sq_norm trial_measurable.aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (trial_norm_integral.trans_ne one_ne_zero))

private theorem moment_exact (n : ℕ) (t : List Mono) (a : ℝ) (ha : 0 < a) (c : ℤ)
    (he : ∀ p : HeSpatial.P, testPoly t p = a * (‖p.1‖^n + ‖p.2‖^n))
    (h : Integrable (fun p => wave states p * wave states p * testPoly t p) ∧
       (∫ p, wave states p * wave states p * testPoly t p) = normal * c) :
    Integrable (fun p : HeSpatial.P => ‖p.1‖^n * ‖trialPhi p.1 p.2‖^2) ∧
    (∫ p : HeSpatial.P, ‖p.1‖^n * ‖trialPhi p.1 p.2‖^2) = c / (2*a*(massSum.c:ℝ)) := by
  let A := fun p : HeSpatial.P => ‖p.1‖^n * ‖trialPhi p.1 p.2‖^2
  have eq : (fun p => A p + A p.swap) =ᵐ[volume]
      fun p => scale^2/a * (wave states p * wave states p * testPoly t p) := by
    filter_upwards [states_ae] with p hp
    simp only [A,Prod.fst_swap,Prod.snd_swap,he,hp,trialPhi,
      show amplitude (p.2,p.1) = amplitude (p.1,p.2) from amplitude_symm p,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    field_simp
  have hi : Integrable (fun p => A p + A p.swap) := (h.1.const_mul (scale^2/a)).congr eq.symm
  have hA : Integrable A := by
    refine hi.mono' ((measurable_fst.norm.pow_const n).mul
      (trial_measurable.norm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with p
    have hn (x) : 0 ≤ A x := by unfold A; positivity
    rw [Real.norm_of_nonneg (hn p)]
    exact le_add_of_nonneg_right (hn _)
  have hB : Integrable (fun p : HeSpatial.P => A p.swap) := by
    refine (hi.sub hA).congr ?_
    filter_upwards with p
    exact add_sub_cancel_left _ _
  have swap : (∫ p : HeSpatial.P, A p.swap) = ∫ p, A p := integral_prod_swap A
  have key := integral_congr_ae eq
  rw [integral_add hA hB,swap,integral_const_mul,h.2,scale_sq,den] at key
  refine ⟨hA,?_⟩
  change (∫ p, A p) = _
  have hm := mass_pos
  have hn := normal_pos
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul,key]
  field_simp

theorem trial_r2_exact :
    Integrable (fun p : HeSpatial.P => ‖p.1‖^2 * ‖trialPhi p.1 p.2‖^2) ∧
    heOneElectronR2 trialPhi = secondSum.c / (4*(massSum.c:ℝ)) := by
  have h := moment_exact 2 second 2 (by norm_num) secondSum.c (by
    intro p
    simp [testPoly,second,Mono.poly,Hylleraas.stu]
    ring) raw_second
  norm_num at h
  exact h

theorem trial_r4_exact :
    Integrable (fun p : HeSpatial.P => ‖p.1‖^4 * ‖trialPhi p.1 p.2‖^2) ∧
    heOneElectronR4 trialPhi = fourthSum.c / (16*(massSum.c:ℝ)) := by
  have h := moment_exact 4 fourth 8 (by norm_num) fourthSum.c (by
    intro p
    simp [testPoly,fourth,Mono.poly,Hylleraas.stu]
    ring) raw_fourth
  norm_num at h
  exact h

/-- Tensor square of the normalized hydrogenic 1s orbital at charge three. -/
def gg (p : HeSpatial.P) : ℂ := ↑(27/Real.pi * Real.exp (-3*(‖p.1‖+‖p.2‖)))
def pairMass (φ : HeSpatial.Wave) : ℝ :=
  ‖∫ p : HeSpatial.P, conj (gg p) * φ p.1 p.2‖^2

theorem gg_mass : (∫ p, ‖gg p‖^2) = 1 := by
  let g (x : Space) := 27/Real.pi * Real.exp (-6*‖x‖)
  have hg : (∫ x, g x) = 1 := by
    have h := space_moment 0 (show (0:ℝ) < 6 by norm_num)
    norm_num [Nat.factorial] at h
    have h' : (∫ x : Space, Real.exp (-6*‖x‖)) = Real.pi/27 := by
      norm_num [neg_mul] at h ⊢
      rw [h]
      ring
    unfold g
    rw [integral_const_mul,h',← inv_div,inv_mul_cancel₀ (by positivity)]
  have he : (∫ p, ‖gg p‖^2) = ∫ p : HeSpatial.P, g p.1 * g p.2 := by
    apply integral_congr_ae
    filter_upwards with p
    rw [gg,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq (Real.exp _),← Real.exp_add]
    unfold g
    rw [mul_mul_mul_comm (27/Real.pi) _ (27/Real.pi),← Real.exp_add,← sq]
    congr 2
    ring
  exact (he.trans (integral_prod_mul g g)).trans (by rw [hg,one_mul])

theorem trial_gg_overlap :
    (∫ p : HeSpatial.P, conj (gg p) * trialPhi p.1 p.2) =
      ↑(27/Real.pi * scale * (normal * (ggSum.c:ℝ))) := by
  rw [← raw_gg,← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [states_ae,hydrogen_ae] with p hs hh
  rw [gg,Complex.conj_ofReal,trialPhi,hs,hh,← Complex.ofReal_mul]
  congr 1
  ring

theorem trial_pair_exact : pairMass trialPhi =
    729*(ggSum.c:ℝ)^2 / ((massSum.c:ℝ) * (common:ℝ) * angularScale * 10^8) := by
  rw [pairMass,trial_gg_overlap,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    mul_pow,scale_sq,den,mul_pow]
  have hm := mass_pos
  have hp := Real.pi_pos
  have hc : 0 < (common:ℝ) := by exact_mod_cast (show 0 < common by decide +kernel)
  have hs : 0 < (angularScale:ℝ) := by norm_num [angularScale]
  unfold normal
  field_simp
  ring

theorem pairMass_inner {v : HeSpatial.L}
    (hv : (v : Hylleraas.X → ℂ) =ᵐ[volume] fun x => gg (Hylleraas.pt x)) :
    ‖⟪v, HeSpatial.val trialU⟫_ℂ‖^2 = pairMass trialPhi := by
  rw [L2.inner_def,pairMass]
  congr 2
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => conj (gg p) * trialPhi p.1 p.2))
  apply integral_congr_ae
  filter_upwards [hv,trial_rep] with x hx hy
  rw [RCLike.inner_apply,hx,hy,mul_comm]
  rfl

theorem li_trial_moments :
    heOneElectronR2 trialPhi ≤ 44628/100000 ∧ heOneElectronR4 trialPhi ≤ 53/100 ∧
    96894/100000 ≤ pairMass trialPhi := by
  rw [trial_r2_exact.2,trial_r4_exact.2,trial_pair_exact]
  norm_num [massSum,secondSum,fourthSum,ggSum,common,angularScale]

end
end AtomicIonization.Unconditional.Li7
