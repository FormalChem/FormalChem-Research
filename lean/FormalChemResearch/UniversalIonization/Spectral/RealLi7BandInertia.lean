module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7One
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7BandArithmetic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


abbrev Nodes := Fin 152 → ℝ

namespace Li7.Band

/-- The denominator in each branch of down is positive. -/
theorem division_error (n d : ℤ) (hd : 0 < d) :
    |((n / d : ℤ) : ℝ) - (n:ℝ)/d| < 1 := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : 0 ≤ (↑(n % d) : ℝ) := by exact_mod_cast Int.emod_nonneg n hd.ne'
  have h₂ : (↑(n % d) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos n hd
  have h₃ : (↑(n % d) : ℝ) + d * (↑(n/d) : ℝ) = n := by
    exact_mod_cast Int.emod_add_mul_ediv n d
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ h]
    linarith
  rw [sub_lt_comm,lt_div_iff₀ h]
  linarith

theorem down_error (p x y : ℤ) (hp : p ≠ 0) :
    |(down p x y : ℝ) + (x:ℝ)*y/p| < 1 := by
  unfold down
  split
  · next h => simpa only [Int.cast_mul,Int.cast_neg,div_neg,sub_neg_eq_add] using
      division_error (x*y) (-p) (by omega)
  · next h => simpa only [Int.cast_mul,Int.cast_neg,neg_div,sub_neg_eq_add] using
      division_error (-(x*y)) p (by omega)

private theorem two (p x y : ℤ) (hp : p ≠ 0) (u v : ℝ) :
    2 * ((down p x y:ℝ) + (x:ℝ)*y/p) * u * v ≤ u^2 + v^2 := by
  have h := (abs_lt.mp (down_error p x y hp))
  rcases le_total 0 (u*v) with he | he
  · linarith only [mul_le_mul_of_nonneg_right h.2.le he,sq_nonneg (u-v)]
  linarith only [mul_le_mul_of_nonpos_right h.1.le he,sq_nonneg (u+v)]

private theorem one (p x : ℤ) (hp : p ≠ 0) (u : ℝ) :
    ((down p x x:ℝ) + (x:ℝ)*x/p) * u^2 ≤ u^2 := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (abs_lt.mp (down_error p x x hp)).2.le (sq_nonneg u)

def corner (b : Border) (l t m : ℝ) : ℝ :=
  b.a*l^2 + 2*b.h*l*t + 2*b.c*l*m + b.d*t^2 + 2*b.e*t*m + b.f*m^2

theorem corner_nonneg {b : Border} (h : ok b = true) (l t m : ℝ) : 0 ≤ corner b l t m := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,gt_iff_lt] at h
  have ha : 0 < (b.a:ℝ) := by exact_mod_cast h.1.1
  have hd : (b.h:ℝ)*b.h < (b.a:ℝ)*b.d := by exact_mod_cast h.1.2
  have hf : (b.a:ℝ)*b.e*b.e + b.d*(b.c:ℝ)*b.c + b.f*(b.h:ℝ)*b.h <
      (b.a:ℝ)*b.d*b.f + 2*b.h*b.c*(b.e:ℝ) := by exact_mod_cast h.2
  have hp := sub_pos.mpr hd
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hp)
  unfold corner
  linarith only [mul_nonneg hp.le (sq_nonneg ((b.a:ℝ)*l+b.h*t+b.c*m)),
    sq_nonneg (((b.a:ℝ)*b.d-b.h*b.h)*t+(b.a*b.e-(b.h:ℝ)*b.c)*m),
    mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hf.le)) (sq_nonneg m)]

def carry (d x y z : ℤ) (v l t m : ℝ) : ℝ :=
  d*v^2 + 2*v*(x*l + y*t + z*m)

def rowsForm : List Row → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | r :: rs, v, l, t, m => carry r.d r.l r.t r.m (v 0) l t m + 2*r.q*v 0*v 1 +
      rowsForm rs (fun i => v (i+1)) l t m

def form (rs : List Row) (b : Border) (d x y z : ℤ) (v : ℕ → ℝ) (l t m : ℝ) : ℝ :=
  rowsForm rs v l t m + corner b l t m + carry d x y z (v 0) l t m

/-- The diagonal loss four absorbs one diagonal and three off-diagonal errors
for each neighbor of the eliminated node. -/
private theorem rounding (b : Border) (p q x y z : ℤ) (hp : p ≠ 0) (v l t m : ℝ) :
    corner (step b p x y z) l t m +
      carry (down p q q - 4) (down p x q) (down p y q) (down p z q) v l t m ≤
    corner b l t m - (q*v+x*l+y*t+z*m)^2 / (p:ℝ) := by
  simp only [corner,step,carry,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  simp only [div_eq_mul_inv]
  have h := one p q hp v
  have hx := one p x hp l
  have hy := one p y hp t
  have hz := one p z hp m
  have hxl := two p x q hp l v
  have hyt := two p y q hp t v
  have hzm := two p z q hp m v
  have hxy := two p x y hp l t
  have hxz := two p x z hp l m
  have hyz := two p y z hp t m
  simp only [div_eq_mul_inv] at h hx hy hz hxl hyt hzm hxy hxz hyz
  linarith only [h,hx,hy,hz,hxl,hyt,hzm,hxy,hxz,hyz]

private theorem pivot (p : ℤ) (hp : p ≠ 0) (u w : ℝ)
    (h : p < 0 → (p:ℝ)*u+w = 0) : -(w^2 / (p:ℝ)) ≤ p*u^2 + 2*u*w := by
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have e : p*u^2 + 2*u*w + w^2 / (p:ℝ) = ((p:ℝ)*u+w)^2 / (p:ℝ) := by
    field_simp
    ring
  suffices 0 ≤ ((p:ℝ)*u+w)^2 / (p:ℝ) by linarith only [e,this]
  by_cases he : p < 0
  · rw [h he]; simp
  exact div_nonneg (sq_nonneg _) (by exact_mod_cast le_of_not_gt he)

abbrev V := ℝ × ℝ × ℝ
abbrev Fn := V →ₗ[ℝ] ℝ

/-- Each negative pivot adds one homogeneous equation. On their common
kernel the original quadratic form dominates the final positive corner. -/
theorem walk_sound (rs : List Row) (b : Border) (d i j k : ℤ) (neg : ℕ)
    (h : walk b d i j k neg rs = true) (v : ℕ → Fn) (l t m : Fn) (hend : v rs.length = 0) :
    neg ≤ 2 ∧ ∃ A B : Fn, (1 ≤ neg → A = 0) ∧ (2 ≤ neg → B = 0) ∧
      ∀ u : V, A u = 0 → B u = 0 →
        0 ≤ form rs b d i j k (fun a => v a u) (l u) (t u) (m u) := by
  induction rs generalizing b d i j k neg v with
  | nil =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.le,0,0,fun _ => rfl,fun _ => rfl,fun u _ _ => ?_⟩
    simp only [List.length_nil] at hend
    simpa only [form,rowsForm,zero_add,hend,LinearMap.zero_apply,carry,mul_zero,zero_mul,
      zero_pow (by decide : 2 ≠ 0),add_zero] using corner_nonneg h.2 (l u) (t u) (m u)
  | cons r rs ih =>
    let p := r.d+d
    let x := r.l+i
    let y := r.t+j
    let z := r.m+k
    simp only [walk,Bool.and_eq_true,bne_iff_ne] at h
    have hp : p ≠ 0 := h.1
    obtain ⟨hn,A,B,ha,hb,hs⟩ := ih _ _ _ _ _ _ h.2 (fun a => v (a+1)) hend
    let C : Fn := (p:ℝ) • v 0 + (r.q:ℝ) • v 1 + (x:ℝ) • l + (y:ℝ) • t + (z:ℝ) • m
    have key (u : V) (hu : A u = 0) (hv : B u = 0) (hc : p < 0 → C u = 0) :
        0 ≤ form (r::rs) b d i j k (fun a => v a u) (l u) (t u) (m u) := by
      have hpiv := pivot p hp (v 0 u) (r.q*v 1 u+x*l u+y*t u+z*m u) (by
        intro hneg
        have he := hc hneg
        simp only [C,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at he
        linarith only [he])
      have hr := rounding b p r.q x y z hp (v 1 u) (l u) (t u) (m u)
      have hh := hs u hu hv
      simp only [form,rowsForm] at hh ⊢
      change 0 ≤ rowsForm rs (fun a => v (a+1) u) (l u) (t u) (m u) +
        corner (step b p x y z) (l u) (t u) (m u) +
        carry (down p r.q r.q - 4) (down p x r.q) (down p y r.q) (down p z r.q)
          (v 1 u) (l u) (t u) (m u) at hh
      simp only [carry,x,y,z,p,Int.cast_add] at hh hr hpiv ⊢
      linarith only [hh,hr,hpiv]
    change neg + (if p < 0 then 1 else 0) ≤ 2 at hn
    by_cases he : p < 0
    · have hA := ha (by change 1 ≤ neg + (if p < 0 then 1 else 0); rw [ite_eq_left he]; omega)
      rw [ite_eq_left he] at hn
      by_cases hn' : neg = 0
      · exact ⟨by omega,C,B,by omega,by omega,fun u hu hv =>
          key u (by rw [hA]; rfl) hv (fun _ => hu)⟩
      have hB := hb (by change 2 ≤ neg + (if p < 0 then 1 else 0); rw [ite_eq_left he]; omega)
      exact ⟨by omega,0,C,fun _ => rfl,by omega,fun u _ hv =>
        key u (by rw [hA]; rfl) (by rw [hB]; rfl) (fun _ => hv)⟩
    rw [ite_eq_right he,add_zero] at hn
    exact ⟨hn,A,B,fun h' => ha (by omega),fun h' => hb (by omega),
      fun u hu hv => key u hu hv (fun hneg => (he hneg).elim)⟩


def cross : List Row → (ℕ → ℝ) → ℝ
  | [],_ => 0
  | r::rs,v => r.m*v 0 + cross rs (fun i => v (i+1))

theorem rows_delta (rs : List Row) (v : ℕ → ℝ) (l t m : ℝ) :
    rowsForm rs v l t m = rowsForm rs v l t 0 + 2*m*cross rs v := by
  induction rs generalizing v with
  | nil => simp [rowsForm,cross]
  | cons r rs ih =>
    rw [rowsForm,rowsForm,cross,ih (fun i => v (i+1))]
    unfold carry
    ring

def total (b : Border) (rs : List Row) (v : ℕ → ℝ) (l t m : ℝ) :=
  rowsForm rs v l t m + corner b l t m

theorem minimizes (b : Border) (hf : 0 < (b.f:ℝ)) (rs : List Row)
    (v : ℕ → ℝ) (l t m : ℝ) :
    total b rs v l t (-(cross rs v+b.c*l+b.e*t)/b.f) ≤ total b rs v l t m := by
  let w := cross rs v+b.c*l+b.e*t
  have he (x : ℝ) : total b rs v l t x =
      total b rs v l t 0 + 2*w*x + b.f*x^2 := by
    unfold total
    rw [rows_delta rs v l t x]
    unfold w corner
    ring
  rw [he,he m]
  change _ + 2*w*(-w/b.f) + b.f*(-w/b.f)^2 ≤ _
  field_simp
  nlinarith only [sq_nonneg (w+b.f*m)]

theorem rows_zero (rs : List Row) (l t m : ℝ) :
    rowsForm rs (fun _ => 0) l t m = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [rowsForm,carry,ih]

theorem cross_zero (rs : List Row) : cross rs (fun _ => 0) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [cross,ih]

theorem neg_border (b : Border) (ha : (b.a:ℝ) < 0)
    (hd : (b.h:ℝ)*b.h < (b.a:ℝ)*b.d) (l t : ℝ)
    (h : 0 ≤ corner b l t 0) : l = 0 ∧ t = 0 := by
  have hh := mul_nonpos_of_nonpos_of_nonneg ha.le h
  unfold corner at hh
  have ht : t = 0 := by
    by_contra ht
    linarith only [hh,sq_nonneg ((b.a:ℝ)*l+b.h*t),
      mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero ht)]
  subst t
  refine ⟨?_,rfl⟩
  by_contra hl
  unfold corner at h
  linarith only [h,mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hl)]

private theorem solve (A B : Fn)
    (h : ∀ l t : ℝ, A (0,l,t) = 0 → B (0,l,t) = 0 → l = 0 ∧ t = 0) :
    ∃ l t : ℝ, A (1,l,t) = 0 ∧ B (1,l,t) = 0 := by
  let F := A.prod B
  let G : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := F.comp (LinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hi : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    rintro ⟨l,t⟩ he
    obtain ⟨hl,ht⟩ := h l t (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact Prod.ext hl ht
  obtain ⟨⟨l,t⟩,he⟩ := (LinearMap.injective_iff_surjective.mp hi) (-F (1,0,0))
  change F (0,l,t) = -F (1,0,0) at he
  have hz : F (1,l,t) = 0 := by
    rw [show ((1,l,t) : V) = (0,l,t)+(1,0,0) by simp,map_add,he,neg_add_cancel]
  exact ⟨l,t,congrArg Prod.fst hz,congrArg Prod.snd hz⟩

theorem sound {b : Border} {rs : List Row} (h : validate b rs = true) (x : ℕ → ℝ)
    (hend : x rs.length = 0) : ∃ l t : ℝ, ∀ m : ℝ, 0 ≤ total b rs x l t m := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,gt_iff_lt] at h
  have ha : (b.a:ℝ) < 0 := by exact_mod_cast h.1.1.1
  have hd : (b.h:ℝ)*b.h < (b.a:ℝ)*b.d := by exact_mod_cast h.1.1.2
  have hf : 0 < (b.f:ℝ) := by exact_mod_cast h.1.2
  let S : Fn := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L : Fn := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let T : Fn := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let M : Fn := (-(b.f:ℝ)⁻¹) • (cross rs x • S + (b.c:ℝ) • L + (b.e:ℝ) • T)
  let v (i : ℕ) : Fn := x i • S
  obtain ⟨_,A,B,_,_,hs⟩ := walk_sound rs b 0 0 0 0 0 h.2 v L T M (by simp [v,hend])
  have key (s l t : ℝ) (hA : A (s,l,t) = 0) (hB : B (s,l,t) = 0) :
      0 ≤ total b rs (fun i => x i * s) l t (-(cross rs x*s+b.c*l+b.e*t)/b.f) := by
    have he : M (s,l,t) = -(cross rs x*s+b.c*l+b.e*t)/b.f := by
      change -(b.f:ℝ)⁻¹ * (cross rs x*s+b.c*l+b.e*t) = _
      ring
    rw [← he]
    have hh := hs _ hA hB
    simp only [form,carry,Int.cast_zero,zero_mul,add_zero,mul_zero] at hh
    exact hh
  obtain ⟨l,t,hl,ht⟩ := solve A B (fun l t hA hB => by
    have hh := key 0 l t hA hB
    simp only [mul_zero,zero_add] at hh
    have hm := minimizes b hf rs (fun _ => 0) l t 0
    rw [cross_zero,zero_add] at hm
    exact neg_border b ha hd l t (by simpa only [total,rows_zero,zero_add] using hh.trans hm))
  refine ⟨l,t,fun m => ?_⟩
  have hh := key 1 l t hl ht
  simp only [mul_one] at hh
  exact hh.trans (minimizes b hf rs x l t m)

def extend (x : Nodes) (i : ℕ) := if hi : i < 152 then x ⟨i,hi⟩ else 0

end Li7.Band

def meshForm (x : Nodes) (l t m : ℝ) : ℝ :=
  Li7.Band.total Li7.Band.border Li7.Band.rows (Li7.Band.extend x) l t m / 10^20

theorem li_band_inertia (x : Nodes) : ∃ l t : ℝ, ∀ m : ℝ, 0 ≤ meshForm x l t m := by
  have h := Li7.radial_inertia
  simp only [Li7.radCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,t,he⟩ := Li7.Band.sound h.2 (Li7.Band.extend x)
    (by rw [h.1.1];simp [Li7.Band.extend])
  exact ⟨l,t,fun m => div_nonneg (he m) (by norm_num)⟩

end
end AtomicIonization.Unconditional
