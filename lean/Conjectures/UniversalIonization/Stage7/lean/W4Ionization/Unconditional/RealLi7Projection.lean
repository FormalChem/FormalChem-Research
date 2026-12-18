import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7Kernel
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Mean
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7TrialMoments

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open HeSpatial

namespace LiSTO

abbrev Term := ℕ × ℤ

/-- Doubled Slater exponents, with the common factor in the coefficients
cancelled by normalization. -/
def data : List Term := [(4,3399318),(5,75521489),(6,-9857801),(8,23030727),
  (12,9523730),(18,-1617463)]

def term (t : Term) (r : ℝ) : ℝ := t.2 * Real.exp (-(t.1:ℝ)/2 * r)
def raw (ts : List Term) (r : ℝ) : ℝ := (ts.map fun t => term t r).sum
def rate (t u : Term) : ℚ := ((t.1:ℚ)+u.1)/2
def entry (n : ℕ) (t u : Term) : ℚ :=
  t.2 * (u.2:ℚ) * ((n+2).factorial:ℚ) / rate t u ^ (n+3)
def gram (n : ℕ) (ts us : List Term) : ℚ :=
  (ts.map fun t => (us.map fun u => entry n t u).sum).sum
def moment (n : ℕ) : ℚ := gram n data data

theorem exponent {t : Term} (ht : t ∈ data) : 0 < t.1 := by
  have h : ∀ t ∈ data, 0 < t.1 := by decide
  exact h t ht

theorem continuous_raw (ts : List Term) : Continuous (raw ts) := by
  induction ts with
  | nil => rw [show raw [] = fun _ => (0:ℝ) by funext x; simp [raw]]; exact continuous_const
  | cons t ts ih =>
    have hc : Continuous (term t) := by unfold term;fun_prop
    rw [show raw (t::ts) = term t + raw ts by funext x; simp [raw]]
    exact hc.add ih

theorem pair_int (n : ℕ) {t u : Term} (ht : t ∈ data) (hu : u ∈ data) :
    Integrable (fun x : Space => ‖x‖^n * (term t ‖x‖ * term u ‖x‖)) ∧
    (∫ x : Space, ‖x‖^n * (term t ‖x‖ * term u ‖x‖)) =
      4 * Real.pi * (entry n t u : ℝ) := by
  have hp : 0 < (rate t u:ℝ) := by
    have h₁ := exponent ht
    have h₂ := exponent hu
    unfold rate
    push_cast
    positivity
  have he (r : ℝ) : r^n * (term t r * term u r) =
      ((t.2:ℝ)*u.2)*(r^n * Real.exp (-(rate t u:ℝ)*r)) := by
    rw [term,term,mul_mul_mul_comm,← Real.exp_add]
    have h : -(t.1:ℝ)/2*r + -(u.1:ℝ)/2*r = -(rate t u:ℝ)*r := by
      unfold rate
      push_cast
      ring
    rw [h]
    ring
  simp only [he]
  constructor
  · exact (Integrable.of_integral_ne_zero ((space_moment n hp).trans_ne (by positivity))).const_mul _
  rw [integral_const_mul,space_moment n hp]
  unfold entry
  push_cast
  ring

private theorem row_int (n : ℕ) {t : Term} (ht : t ∈ data) (us : List Term) (hu : us ⊆ data) :
    Integrable (fun x : Space => ‖x‖^n * (term t ‖x‖ * raw us ‖x‖)) ∧
    (∫ x : Space, ‖x‖^n * (term t ‖x‖ * raw us ‖x‖)) =
      4 * Real.pi * ((us.map fun u => entry n t u).sum : ℚ) := by
  induction us with
  | nil => simp [raw]
  | cons u us ih =>
    obtain ⟨hi,he⟩ := ih (fun _ h => hu (List.mem_cons_of_mem _ h))
    obtain ⟨hj,hf⟩ := pair_int n ht (hu (List.mem_cons_self ..))
    have h (r) : raw (u::us) r = term u r + raw us r := by simp [raw]
    simp only [h,mul_add,List.map_cons,List.sum_cons,Rat.cast_add]
    exact ⟨hj.add hi,by rw [integral_add hj hi,hf,he]⟩

theorem gram_int (n : ℕ) (ts us : List Term) (ht : ts ⊆ data) (hu : us ⊆ data) :
    Integrable (fun x : Space => ‖x‖^n * (raw ts ‖x‖ * raw us ‖x‖)) ∧
    (∫ x : Space, ‖x‖^n * (raw ts ‖x‖ * raw us ‖x‖)) =
      4 * Real.pi * (gram n ts us : ℝ) := by
  induction ts with
  | nil => simp [raw,gram]
  | cons t ts ih =>
    obtain ⟨hi,he⟩ := ih (fun _ h => ht (List.mem_cons_of_mem _ h))
    obtain ⟨hj,hf⟩ := row_int n (ht (List.mem_cons_self ..)) us hu
    have h (r) : raw (t::ts) r = term t r + raw ts r := by simp [raw]
    have e : gram n (t::ts) us = (us.map fun u => entry n t u).sum + gram n ts us :=
      by simp [gram]
    simp only [h,add_mul,mul_add,e,Rat.cast_add]
    exact ⟨hj.add hi,by rw [integral_add hj hi,hf,he]⟩

set_option maxRecDepth 8000 in
theorem moment_bounds :
    0 < moment 0 ∧ moment 1 * 1000 < moment 0 * 573 ∧
    moment 0 * 4454 < moment 2 * 10000 ∧ moment 2 * 10000 < moment 0 * 4455 ∧
    moment 3 * 10000 < moment 0 * 4400 ∧ moment 4 * 10000 < moment 0 * 5274 ∧
    moment 5 * 10000 < moment 0 * 7442 ∧ moment 6 * 10000 < moment 0 * 12084 := by
  decide +kernel

theorem positive : 0 < (moment 0:ℝ) := by exact_mod_cast moment_bounds.1

def scale : ℝ := (Real.sqrt (4 * Real.pi * moment 0))⁻¹
def orbital (x : Space) : ℂ := ↑(scale * raw data ‖x‖)

theorem formula (n : ℕ) :
    Integrable (fun x : Space => ‖x‖^n * ‖orbital x‖^2) ∧
      (∫ x : Space, ‖x‖^n * ‖orbital x‖^2) = (moment n:ℝ) / moment 0 := by
  have h := gram_int n data data (List.Subset.refl _) (List.Subset.refl _)
  have he (x : Space) : ‖x‖^n * ‖orbital x‖^2 =
      scale^2 * (‖x‖^n * (raw data ‖x‖ * raw data ‖x‖)) := by
    rw [orbital,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  simp only [he]
  refine ⟨h.1.const_mul _,?_⟩
  have hp := positive
  rw [integral_const_mul,h.2,scale,inv_pow,Real.sq_sqrt (by positivity)]
  unfold moment at *
  field_simp

theorem mass : (∫ x, ‖orbital x‖^2) = 1 := by
  simpa only [pow_zero,one_mul,div_self positive.ne'] using (formula 0).2

theorem mem : MemLp orbital 2 := by
  have hc : Continuous orbital := by
    have h := continuous_raw data
    unfold orbital
    fun_prop
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (mass.trans_ne one_ne_zero))

def p : Orb := mem.toLp orbital

theorem p_ae : (p : Space → ℂ) =ᵐ[volume] orbital := mem.coeFn_toLp
theorem p_norm : ‖p‖^2 = 1 := (OAI.Coulomb.norm_toLp_sq_complex mem).trans mass
theorem p_real : ∀ᵐ x, star (p x) = p x := by
  filter_upwards [p_ae] with x hx
  rw [hx,orbital,Complex.star_def,Complex.conj_ofReal]

theorem p_moment (n : ℕ) :
    Integrable (fun x : Space => ‖x‖^n * ‖p x‖^2) ∧
    (∫ x : Space, ‖x‖^n * ‖p x‖^2) = (moment n:ℝ) / moment 0 := by
  have h : (fun x : Space => ‖x‖^n * ‖p x‖^2) =ᵐ[volume] fun x => ‖x‖^n * ‖orbital x‖^2 :=
    p_ae.mono fun _ hx => by simp only [hx]
  exact ⟨(formula n).1.congr h.symm,(integral_congr_ae h).trans (formula n).2⟩

theorem p_bounds :
    (∫ x, ‖x‖ * ‖p x‖^2) ≤ 573/1000 ∧
    4454/10000 ≤ rSq p ∧ rSq p ≤ 4455/10000 ∧
    (∫ x, ‖x‖^4 * ‖p x‖^2) ≤ 5274/10000 := by
  have h1 := (p_moment 1).2
  simp only [pow_one] at h1
  rw [h1,rSq,(p_moment 2).2,(p_moment 4).2]
  have h := moment_bounds
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_div_iff₀ positive (by norm_num),mul_comm (573:ℝ)]
    exact_mod_cast h.2.1.le
  · rw [div_le_div_iff₀ (by norm_num) positive,mul_comm (4454:ℝ)]
    exact_mod_cast h.2.2.1.le
  · rw [div_le_div_iff₀ positive (by norm_num),mul_comm (4455:ℝ)]
    exact_mod_cast h.2.2.2.1.le
  rw [div_le_div_iff₀ positive (by norm_num),mul_comm (5274:ℝ)]
  exact_mod_cast h.2.2.2.2.2.1.le

def chi (φ : Wave) := (Rφ φ).adjoint p
def alpha : ℝ := (⟪Rφ Li7.trialPhi p,p⟫_ℂ).re
def sigma (φ : Wave) : Orb →L[ℂ] Orb :=
  γ φ - (innerSL ℂ (chi φ)).smulRight (chi φ)

theorem sigma_form (φ : Wave) (v : Orb) :
    (⟪v,sigma φ v⟫_ℂ).re = ‖Rφ φ v‖^2 - ‖⟪p,Rφ φ v⟫_ℂ‖^2 := by
  change (⟪v,γ φ v - ⟪chi φ,v⟫_ℂ • chi φ⟫_ℂ).re = _
  rw [inner_sub_right,γ_inner,inner_smul_right,← inner_conj_symm (𝕜 := ℂ) v (chi φ),
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re,Complex.ofReal_re,
    norm_sq_eq_re_inner (𝕜 := ℂ) (Rφ φ v),chi,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem sigma_nonneg (φ : Wave) (v : Orb) : 0 ≤ (⟪v,sigma φ v⟫_ℂ).re := by
  rw [sigma_form,sub_nonneg]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) p (Rφ φ v)) 2
  rwa [mul_pow,p_norm,one_mul] at h

theorem trial_overlap :
    alpha = (∫ q : P, waveFn Li7.trialPhi q * (star (p q.1) * p q.2)).re := by
  rw [alpha,Rφ_pairing Li7.trial_mem]

end LiSTO

namespace LiProjection

open Li7.Trial
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

structure Mon where
  i : ℕ
  j : ℕ
  c : ℤ

abbrev Poly := List Mon

def times (v w : Mon) : Mon := ⟨v.i+w.i,v.j+w.j,v.c*w.c⟩
def mul (p q : Poly) : Poly := p.flatMap fun v => q.map (times v)
def sub (p q : Poly) : Poly := p ++ q.map fun m => { m with c := -m.c }
def bin (a b : ℤ) (i : ℕ) : Poly :=
  (List.range (i+1)).map fun j => ⟨j,i-j,a^j*b^(i-j)*i.choose j⟩
def Y : Poly := [⟨0,1,1⟩]
def full (w : Mono) : Poly :=
  mul Y (sub (mul (bin 1 1 (w.i+w.k+2)) (bin 1 (-1) (2*w.j)))
    (mul (bin 1 1 w.i) (bin 1 (-1) (2*w.j+w.k+2))))
def tail (w : Mono) : Poly :=
  mul (bin 1 1 1) (mul (bin 2 1 w.i)
    [⟨0,2*w.j+w.k+2,(-1:ℤ)^(2*w.j+w.k+2) - (-1:ℤ)^(2*w.j)⟩])

def small := 1167463440
def large := 191874428151392394598823334315661361226855166224000
def S := 840 * small^10
def D := large^20
def fm (d a j : ℕ) : ℤ := ↑((d / a^(j+1)) * j.factorial * 2^(j+1) : ℕ)

abbrev Uni := List (ℕ × ℤ)
def reduce (a : ℕ) (c : ℤ) (p : Poly) : Uni :=
  p.map fun m => (m.i,c * m.c * fm (small^10) a m.j)
def raw (f : Mono → Poly) (b : Block) (z : LiSTO.Term) : Uni :=
  b.2.flatMap fun w => reduce (b.1+z.1) (w.c*z.2*(↑(840/(w.k+2) : ℕ):ℤ)) (f w)

def coeff (xs : Uni) (i : ℕ) :=
  (xs.map fun x => if x.1 = i then x.2 else 0).sum
def collect (a : ℕ) (xs : Uni) : Poly :=
  (List.range 10).map fun i => ⟨i,a,coeff xs i⟩
def result (b : Block) : Poly :=
  collect b.1 (LiSTO.data.flatMap (raw full b)) ++
    LiSTO.data.flatMap fun z => collect (2*b.1+z.1) (raw tail b z)
def projected : Poly := (Li7.Trial.data.flatMap result).filter (fun m => m.c != 0)
def sto : Poly := LiSTO.data.map fun z => ⟨1,z.1,z.2⟩
def gram (p q : Poly) :=
  (p.map fun v => (q.map fun w => v.c*w.c*fm D (v.j+w.j) (v.i+w.i)).sum).sum
def mix := gram projected sto
def norm := gram projected projected
def ok (p q : Poly) :=
  p.all fun v => q.all fun w => decide (0 < v.j+w.j ∧ large % (v.j+w.j) = 0 ∧ v.i+w.i < 20)

open Set
abbrev dr := HydrogenAngular.dr

def eval (p : Poly) (x y : ℝ) := (p.map fun m => (m.c:ℝ)*x^m.i*y^m.j).sum
def uv (p : Uni) (x : ℝ) := (p.map fun m => (m.2:ℝ)*x^m.1).sum
def ex (a : ℕ) (x : ℝ) := Real.exp (-(a:ℝ)/2*x)
def radial (p : Poly) (x : ℝ) := (p.map fun m => (m.c:ℝ)*x^m.i*ex m.j x).sum

theorem eval_mul (p q : Poly) (x y : ℝ) :
    eval (mul p q) x y = eval p x y * eval q x y := by
  induction p with
  | nil => simp [eval,mul]
  | cons v p ih =>
    have he (m : Mon) : ((times v m).c:ℝ)*x^(times v m).i*y^(times v m).j =
        (v.c*x^v.i*y^v.j)*((m.c:ℝ)*x^m.i*y^m.j) := by
      simp only [times,Int.cast_mul,pow_add];ring
    simp only [eval,mul,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,
      he,List.sum_append,List.map_cons,List.sum_cons,add_mul,List.sum_map_mul_left] at ih ⊢
    rw [ih]

theorem eval_sub (p q : Poly) (x y : ℝ) :
    eval (sub p q) x y = eval p x y - eval q x y := by
  simp only [sub,eval,List.map_append,List.map_map,Function.comp_def,Int.cast_neg,neg_mul,
    List.sum_append,sub_eq_add_neg]
  congr 1
  induction q with
  | nil => simp
  | cons v q ih => simp [ih,add_comm]

theorem eval_bin (a b : ℤ) (i : ℕ) (x y : ℝ) :
    eval (bin a b i) x y = (a*x+b*y)^i := by
  rw [eval,bin,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  ring

theorem full_eval (w : Mono) (x y : ℝ) :
    eval (full w) x y = y * ((x+y)^w.i*(x-y)^(2*w.j) *
      ((x+y)^(w.k+2) - (x-y)^(w.k+2))) := by
  have e : eval Y x y = y := by simp [Y,eval]
  simp only [full,eval_mul,eval_sub,eval_bin,e,Int.cast_one,Int.cast_neg,one_mul,neg_mul,
    ← sub_eq_add_neg,add_assoc,pow_add]
  ring

theorem tail_eval (w : Mono) (x t : ℝ) :
    eval (tail w) x t = (x+t) * ((x+(x+t))^w.i*(x-(x+t))^(2*w.j) *
      ((x-(x+t))^(w.k+2) - ((x+t)-x)^(w.k+2))) := by
  rw [tail,eval_mul,eval_mul,eval_bin,eval_bin]
  simp only [eval,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Int.cast_one,Int.cast_ofNat,
    Int.cast_sub,Int.cast_pow,Int.cast_neg,one_mul,pow_one,pow_zero,mul_one,add_zero,
    show x+(x+t) = 2*x+t by ring,show x-(x+t) = -t by ring,add_sub_cancel_left]
  simp only [neg_eq_neg_one_mul t,mul_pow,pow_add]
  ring

theorem fm_value {a j L k : ℕ} (ha : 0 < a) (hd : a ∣ L) (hj : j < k) :
    (fm (L^k) a j:ℝ) = (L:ℝ)^k * ∫ t, t^j * ex a t ∂dr := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have h : a^(j+1) ∣ L^k := dvd_trans (pow_dvd_pow_of_dvd hd (j+1)) (pow_dvd_pow L hj)
  have hq : (↑(L^k/a^(j+1) : ℕ):ℝ) * (a:ℝ)^(j+1) = (L:ℝ)^k := by
    exact_mod_cast Nat.div_mul_cancel h
  unfold ex
  have he (t : ℝ) : -(a:ℝ)/2*t = -((a:ℝ)/2)*t := by ring
  simp_rw [he]
  rw [dr,radial_moment j (by positivity : 0 < (a:ℝ)/2),fm]
  push_cast
  rw [div_pow]
  field_simp
  exact hq

theorem ex_int (j : ℕ) {a : ℕ} (ha : 0 < a) :
    Integrable (fun x => x^j * ex a x) dr := by
  simp only [ex,neg_div]
  exact integrable_radial_moment j (by positivity : 0 < (a:ℝ)/2)

theorem sum_int {α : Type} (xs : List α) (f : α → ℝ → ℝ) (g : α → ℝ)
    (h : ∀ t ∈ xs, Integrable (f t) dr ∧ (∫ x, f t x ∂dr) = g t) :
    Integrable (fun x => (xs.map fun t => f t x).sum) dr ∧
      (∫ x, (xs.map fun t => f t x).sum ∂dr) = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨hi,he⟩ := h t (List.mem_cons_self ..)
    obtain ⟨hj,hh⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨hi.add hj,by rw [integral_add hi hj,he,hh]⟩

theorem gram_value (p q : Poly) (h : ok p q = true) :
    Integrable (fun x => radial p x * radial q x) dr ∧
    (∫ x, radial p x * radial q x ∂dr) = (gram p q:ℝ)/D := by
  simp only [ok,List.all_eq_true,decide_eq_true_eq] at h
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide +kernel)
  have hi (v : Mon) (hv : v ∈ p) (w : Mon) (hw : w ∈ q) :
      Integrable (fun x => (v.c*x^v.i*ex v.j x)*(w.c*x^w.i*ex w.j x)) dr ∧
      (∫ x, (v.c*x^v.i*ex v.j x)*(w.c*x^w.i*ex w.j x) ∂dr) =
      (↑(v.c*w.c*fm D (v.j+w.j) (v.i+w.i)):ℝ)/D := by
    obtain ⟨ha,hd,hj⟩ := h v hv w hw
    have he (x : ℝ) : (v.c*x^v.i*ex v.j x)*(w.c*x^w.i*ex w.j x) =
        (v.c*(w.c:ℝ))*(x^(v.i+w.i)*ex (v.j+w.j) x) := by
      simp only [ex,pow_add,Nat.cast_add,show ∀ a b : ℝ, -(a+b)/2*x = -a/2*x + -b/2*x by intros;ring,
        Real.exp_add]
      ring
    simp_rw [he]
    refine ⟨(ex_int _ ha).const_mul _,?_⟩
    rw [integral_const_mul,Int.cast_mul,Int.cast_mul,D,fm_value ha (Nat.dvd_of_mod_eq_zero hd) hj,
      ← Nat.cast_pow]
    exact (eq_div_iff hD).mpr (by unfold D; ring)
  have aux (v : Mon) (hv : v ∈ p) := sum_int q _ _ (hi v hv)
  have hv (v : Mon) (hv : v ∈ p) :
      Integrable (fun x => (v.c*x^v.i*ex v.j x)*radial q x) dr ∧
      (∫ x, (v.c*x^v.i*ex v.j x)*radial q x ∂dr) =
      (↑(q.map fun w => v.c*w.c*fm D (v.j+w.j) (v.i+w.i)).sum:ℝ) * (D:ℝ)⁻¹ := by
    simpa only [radial,List.sum_map_mul_left,div_eq_mul_inv,List.sum_map_mul_right,
      Int.cast_list_sum,List.map_map,Function.comp_def] using aux v hv
  simpa only [radial,gram,List.sum_map_mul_right,div_eq_mul_inv,Int.cast_list_sum,
    List.map_map,Function.comp_def] using sum_int p _ _ hv

theorem collect_value (a : ℕ) (xs : Uni) (h : ∀ m ∈ xs, m.1 < 10) (r : ℝ) :
    radial (collect a xs) r = uv xs r * ex a r := by
  rw [radial,collect,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  induction xs with
  | nil => simp [uv,coeff]
  | cons v xs ih =>
    have hv := h v (List.mem_cons_self ..)
    have he (i : ℕ) : coeff (v::xs) i = (if v.1 = i then v.2 else 0) + coeff xs i := rfl
    simp only [Function.comp_apply] at ih ⊢
    simp only [he,Int.cast_add,Int.cast_ite,Int.cast_zero,add_mul,Finset.sum_add_distrib,
      ih (fun m hm => h m (List.mem_cons_of_mem _ hm))]
    simp [uv,ite_mul,Finset.mem_range,hv,add_mul]

theorem reduce_int {a : ℕ} (ha : 0 < a) (hd : a ∣ small) (r : ℝ) (c : ℤ)
    (p : Poly) (hp : ∀ m ∈ p, m.j < 10) :
    Integrable (fun t => eval p r t * ex a t) dr ∧
    uv (reduce a c p) r = (c:ℝ)*small^10 * ∫ t, eval p r t * ex a t ∂dr := by
  induction p with
  | nil => simp [eval,reduce,uv]
  | cons m p ih =>
    obtain ⟨hi,he⟩ := ih (fun m' hm => hp m' (List.mem_cons_of_mem _ hm))
    have hj (t : ℝ) : eval (m::p) r t * ex a t =
        ((m.c:ℝ)*r^m.i)*(t^m.j * ex a t) + eval p r t * ex a t := by
      simp only [eval,List.map_cons,List.sum_cons,add_mul,mul_assoc]
    simp_rw [hj]
    have hi' := (ex_int m.j ha).const_mul ((m.c:ℝ)*r^m.i)
    refine ⟨hi'.add hi,?_⟩
    rw [integral_add hi' hi,integral_const_mul]
    simp only [uv,reduce,List.map_cons,List.sum_cons,Int.cast_mul] at he ⊢
    rw [he,fm_value ha hd (hp m (List.mem_cons_self ..))]
    ring

def validW (w : Mono) := decide (840 % (w.k+2) = 0) &&
  (full w ++ tail w).all fun m => decide (m.i < 10 ∧ m.j < 10)
def validB (b : Block) := b.2.all validW &&
  LiSTO.data.all fun z => decide (0 < b.1+z.1 ∧ small % (b.1+z.1) = 0)

theorem valid : ∀ b ∈ Li7.Trial.data, validB b = true := by decide +kernel

def rates := Li7.Trial.data.flatMap fun b =>
  b.1 :: LiSTO.data.map (fun z => 2*b.1+z.1)
theorem rates_ok :
    ∀ a ∈ rates, ∀ b ∈ rates ++ LiSTO.data.map Prod.fst,
      0 < a+b ∧ large % (a+b) = 0 := by decide +kernel

theorem mem_projected {m : Mon} (h : m ∈ projected) :
    m.i < 10 ∧ m.j ∈ rates := by
  simp only [projected,List.mem_filter,List.mem_flatMap,result,List.mem_append,collect,
    List.mem_map,List.mem_range] at h
  obtain ⟨⟨b,hb,h⟩,_⟩ := h
  rcases h with ⟨i,hi,rfl⟩ | ⟨z,hz,i,hi,rfl⟩
  · exact ⟨hi,List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_self⟩⟩
  exact ⟨hi,List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩⟩

theorem valid_gram : ok projected projected = true ∧ ok projected sto = true := by
  simp only [ok,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro x hx y hy
    obtain ⟨hi,hx'⟩ := mem_projected hx
    obtain ⟨hj,hy'⟩ := mem_projected hy
    obtain ⟨hp,hq⟩ := rates_ok _ hx' _ (List.mem_append_left _ hy')
    exact ⟨hp,hq,by omega⟩
  intro x hx y hy
  obtain ⟨hi,hx'⟩ := mem_projected hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hp,hq⟩ := rates_ok _ hx' _ (List.mem_append_right _
    (List.mem_map.mpr ⟨z,hz,rfl⟩))
  exact ⟨hp,hq,by dsimp; omega⟩

def Bval (a : ℕ) (w : Mono) (r t d : ℝ) :=
  (w.c:ℝ) * ((r+t)^w.i * (r-t)^(2*w.j) * d^w.k) * ex a (r+t)

def F (b : Block) (z : LiSTO.Term) (w : Mono) (r t : ℝ) :=
  t * LiSTO.term z t * (∫ d in |r-t|..(r+t), d * Bval b.1 w r t d)

theorem angle (b : Block) (z : LiSTO.Term) (w : Mono) (r t : ℝ) :
    F b z w r t =
    ((w.c:ℝ)*z.2/(w.k+2)) * ex b.1 r * ex (b.1+z.1) t *
      (t * ((r+t)^w.i * (r-t)^(2*w.j) * ((r+t)^(w.k+2) - |r-t|^(w.k+2)))) := by
  have he (d) : d * Bval b.1 w r t d =
      ((w.c:ℝ) * ((r+t)^w.i*(r-t)^(2*w.j)) * ex b.1 (r+t)) * d^(w.k+1) := by
    unfold Bval
    rw [pow_succ]
    ring
  have hd : ex b.1 (r+t) * Real.exp (-(z.1:ℝ)/2*t) = ex b.1 r * ex (b.1+z.1) t := by
    simp only [ex,← Real.exp_add,Nat.cast_add]
    congr 1;ring
  unfold F LiSTO.term
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  push_cast
  rw [show (w.k:ℝ)+1+1 = w.k+2 by ring]
  rw [mul_assoc ((w.c:ℝ)*z.2/_) (ex b.1 r),← hd]
  ring

def cost (_b : Block) (z : LiSTO.Term) (w : Mono) :=
  w.c*z.2*(↑(840/(w.k+2) : ℕ):ℤ)
def contribution (b : Block) (z : LiSTO.Term) (w : Mono) (r : ℝ) :=
  uv (reduce (b.1+z.1) (cost b z w) (full w)) r * ex b.1 r +
    uv (reduce (b.1+z.1) (cost b z w) (tail w)) r * ex (2*b.1+z.1) r

theorem atom (b : Block) (hb : validB b = true) (z : LiSTO.Term) (hz : z ∈ LiSTO.data)
    (w : Mono) (hw : w ∈ b.2) {r : ℝ} (hr : 0 < r) :
    Integrable (F b z w r) dr ∧ (∫ t, F b z w r t ∂dr) = contribution b z w r / S := by
  simp only [validB,validW,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
  obtain ⟨hd,hg⟩ := hb.1 w hw
  obtain ⟨ha,ha'⟩ := hb.2 z hz
  let a := b.1+z.1
  let C := (w.c:ℝ)*z.2/(w.k+2)
  let P (t : ℝ) := eval (full w) r t * ex a t
  let Q (t : ℝ) := eval (tail w) r t * ex a t
  obtain ⟨hi,h1⟩ := reduce_int ha (Nat.dvd_of_mod_eq_zero ha') r (cost b z w)
    (full w) (fun m h => (hg m (List.mem_append_left _ h)).2)
  obtain ⟨hj,h2⟩ := reduce_int ha (Nat.dvd_of_mod_eq_zero ha') r (cost b z w)
    (tail w) (fun m h => (hg m (List.mem_append_right _ h)).2)
  let R := (Ioi r).indicator fun t => Q (t-r)
  have hR : Integrable R dr ∧ (∫ t, R t ∂dr) = ∫ t, Q t ∂dr := by
    have ha₀ : Integrable R := by
      have he : R = (fun t => (Ioi (0:ℝ)).indicator Q (t-r)) := by
        funext t
        simp [R,indicator,sub_pos]
      rw [he]
      have hq : Integrable ((Ioi (0:ℝ)).indicator Q) := integrable_indicator_iff measurableSet_Ioi |>.mpr hj
      exact hq.comp_sub_right r
    refine ⟨ha₀.integrableOn,?_⟩
    unfold R dr
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hr.le),← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ r,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    simp [indicator,add_sub_cancel_right]
  have he (t : ℝ) : F b z w r t = C * ex b.1 r * P t + C * ex (2*b.1+z.1) r * R t := by
    rw [angle]
    by_cases h : t ≤ r
    · rw [abs_of_nonneg (sub_nonneg.mpr h),show R t = 0 from indicator_of_notMem (not_lt.mpr h) _]
      unfold C P a
      rw [full_eval]
      ring
    have ht : r < t := lt_of_not_ge h
    have hx : ex (2*b.1+z.1) r * ex a (t-r) = ex b.1 r * ex (b.1+z.1) t := by
      simp only [ex,a,← Real.exp_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      congr 1;ring
    rw [abs_of_nonpos (sub_nonpos.mpr ht.le),show R t = Q (t-r) from indicator_of_mem ht _]
    unfold Q P C
    rw [tail_eval,full_eval,add_sub_cancel,neg_sub]
    unfold a at *
    rw [← mul_assoc _ _ (ex _ (t-r)),mul_right_comm _ _ (ex _ (t-r))]
    rw [mul_assoc _ (ex _ r) (ex _ (t-r)),hx]
    ring
  have hf : Integrable P dr := hi
  have hc : (cost b z w:ℝ) = C * 840 := by
    have hx : ((↑(840/(w.k+2):ℕ)):ℝ) * (w.k+2) = 840 := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
    unfold cost C
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
    linear_combination (w.c:ℝ)*z.2 * hx
  rw [show F b z w r = (fun t => C * ex b.1 r * P t + C * ex (2*b.1+z.1) r * R t) from funext he]
  refine ⟨(hf.const_mul (C * ex b.1 r)).add (hR.1.const_mul (C * ex (2*b.1+z.1) r)),?_⟩
  rw [integral_add (hf.const_mul _) (hR.1.const_mul _),integral_const_mul,integral_const_mul,hR.2,
    contribution,h1,h2,hc,S,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold P Q a
  have hs : 0 < (small:ℝ) := by norm_num [small]
  field_simp

abbrev Slot := Block × LiSTO.Term × Mono
def slots : List Slot := Li7.Trial.data.flatMap fun b =>
  LiSTO.data.flatMap fun z => b.2.map fun w => (b,z,w)
def column (r t : ℝ) :=
  (slots.map fun k => F k.1 k.2.1 k.2.2 r t).sum

theorem radial_filter (p : Poly) (r : ℝ) :
    radial (p.filter fun m => m.c != 0) r = radial p r := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    by_cases h : v.c = 0 <;> simp [radial,h] at ih ⊢ <;> exact ih

theorem to_radial (b : Block) (hb : validB b = true) (r : ℝ) :
    radial (result b) r = (LiSTO.data.map fun z =>
      (b.2.map fun w => contribution b z w r).sum).sum := by
  simp only [validB,validW,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
  have hfull : ∀ v ∈ LiSTO.data.flatMap (raw full b), v.1 < 10 := by
    intro v hv
    simp only [raw,reduce,List.mem_flatMap,List.mem_map] at hv
    obtain ⟨_,_,w,hw,m,hm,rfl⟩ := hv
    exact ((hb.1 w hw).2 m (List.mem_append_left _ hm)).1
  have htail (z : LiSTO.Term) : ∀ v ∈ raw tail b z, v.1 < 10 := by
    intro v hv
    simp only [raw,reduce,List.mem_flatMap,List.mem_map] at hv
    obtain ⟨w,hw,m,hm,rfl⟩ := hv
    exact ((hb.1 w hw).2 m (List.mem_append_right _ hm)).1
  have hr (xs : List LiSTO.Term) (g : LiSTO.Term → Poly) :
      radial (xs.flatMap g) r = (xs.map fun z => radial (g z) r).sum := sum_flat _ _ _ 
  have ha (xs : List LiSTO.Term) :
      uv (xs.flatMap (raw full b)) r = (xs.map fun z => uv (raw full b z) r).sum :=
    sum_flat _ _ _
  have hc (f : Mono → Poly) (z : LiSTO.Term) :
      uv (raw f b z) r =
        (b.2.map fun w => uv (reduce (b.1+z.1) (cost b z w) (f w)) r).sum := sum_flat _ _ _
  rw [result,show ∀ a b, radial (a++b) r = radial a r + radial b r by
    intros;simp [radial],hr,collect_value _ _ hfull,ha]
  simp only [fun z => collect_value (2*b.1+z.1) (raw tail b z) (htail z) r,hc,contribution,List.sum_map_add,
    List.sum_map_mul_right]

theorem column_value {r : ℝ} (hr : 0 < r) :
    (∫ t, column r t ∂dr) = radial projected r / S := by
  have h (k : Slot) (hk : k ∈ slots) :
      Integrable (F k.1 k.2.1 k.2.2 r) dr ∧
      (∫ t, F k.1 k.2.1 k.2.2 r t ∂dr) = contribution k.1 k.2.1 k.2.2 r / S := by
    simp only [slots,List.mem_flatMap,List.mem_map] at hk
    obtain ⟨b,hb,z,hz,w,hw,rfl⟩ := hk
    exact atom b (valid b hb) z hz w hw hr
  have hs := (sum_int slots _ _ h).2
  have ht : radial (Li7.Trial.data.flatMap result) r =
      (Li7.Trial.data.map fun b => radial (result b) r).sum := sum_flat _ _ _
  unfold column
  rw [hs,projected,radial_filter,ht]
  simp only [slots,div_eq_mul_inv,List.sum_map_mul_right,sum_flat,List.map_map,Function.comp_def]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun b hb => (to_radial b (valid b hb) r).symm)
open Universal
theorem sphere_shell (G : ℝ → ℝ) (hG : Continuous G) {r : ℝ} (hr : 0 < r) {y : Space} (hy : y ≠ 0) :
    (∫ x, G ‖r • x-y‖ ∂sphereLaw) = (∫ d in |r-‖y‖|..(r+‖y‖), d * G d) / (2*r*‖y‖) := by
  let s := ‖y‖
  have hs : 0 < s := norm_pos_iff.mpr hy
  let e : Space := PiLp.single 2 2 1
  let v := hpsUnit y
  let U := (ℝ ∙ (e-v))ᗮ.reflection
  have he : ‖e‖ = ‖v‖ := by simp [e,v,hpsUnit_norm hy]
  have hu : U e = v := Submodule.reflection_sub he
  let f (t : ℝ) := G (Real.sqrt t)
  have cf : Continuous f := hG.comp Real.continuous_sqrt
  have hc : Continuous (fun x : Space => G ‖r • x-y‖) := hG.comp (show Continuous (fun x : Space => ‖r • x-y‖) by fun_prop)
  rw [← sphereLaw_isometry U,integral_map U.continuous.measurable.aemeasurable
    hc.aestronglyMeasurable]
  have heq : ∀ᵐ x ∂sphereLaw, G ‖r • U x-y‖ = f (r^2+s^2-2*r*s*x 2) := by
    filter_upwards [sphereLaw_unit] with x hx
    have h1 : ⟪U x,y⟫_ℝ = s * x 2 := by
      have h0 : s • v = y := smul_inv_smul₀ hs.ne' _
      conv_lhs => rw [← h0,← hu,real_inner_smul_right,U.inner_map_map]
      simp [e,EuclideanSpace.inner_single_right]
    have h2 : ‖r • U x-y‖^2 = r^2+s^2-2*r*s*x 2 := by
      rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hr.le,U.norm_map,hx,real_inner_smul_left,h1]
      unfold s
      ring
    rw [← h2]
    exact congrArg G (Real.sqrt_sq (norm_nonneg _)).symm
  rw [integral_congr_ae heq,sphereLaw_continuous (fun t => f (r^2+s^2-2*r*s*t))
    (cf.comp (by fun_prop : Continuous (fun t : ℝ => r^2+s^2-2*r*s*t))),
    intervalIntegral.integral_comp_sub_mul f (by positivity : 2*r*s ≠ 0) (r^2+s^2),
    smul_eq_mul,show r^2+s^2-2*r*s*1 = |r-s|^2 by rw [sq_abs];ring,
    show r^2+s^2-2*r*s*(-1) = (r+s)^2 by ring]
  have he' := intervalIntegral.integral_comp_mul_deriv (a := |r-s|) (b := r+s)
    (f := fun x : ℝ => x^2) (f' := fun x : ℝ => 2*x)
    (fun x _ => by simpa using! (hasDerivAt_id' x).pow 2) (by fun_prop) cf
  have hh : |r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have h : (∫ x in |r-s|..(r+s), (f ∘ fun y => y^2) x * (2*x)) =
      2 * ∫ x in |r-s|..(r+s), x * G x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    intro x hx
    simp only [Function.comp_apply,f,Real.sqrt_sq ((abs_nonneg _).trans hx.1)]
    ring
  rw [← he',h]
  unfold s
  ring


def source (k : Slot) (r t d : ℝ) :=
  LiSTO.term k.2.1 t * Bval k.1.1 k.2.2 r t d
def integrand (r t d : ℝ) :=
  (slots.map fun k => source k r t d).sum

theorem source_eq (x y : Space) :
    integrand ‖x‖ ‖y‖ ‖x-y‖ = LiSTO.raw LiSTO.data ‖y‖ * amplitude (x,y) := by
  have h (a : ℕ) (w : Mono) : Bval a w ‖x‖ ‖y‖ ‖x-y‖ =
      (w.term a).value (Hylleraas.stu (x,y)) := by
    simp only [Bval,ex,Mono.term,Hylleraas.Term.value,Hylleraas.stu]
    push_cast
    rw [show -((50:ℝ)*a)/100 = -(a:ℝ)/2 by ring]
  simp only [integrand,slots,sum_flat,List.map_map,Function.comp_def,source,h,
    List.sum_map_mul_left,List.sum_map_mul_right,amplitude,terms,LiSTO.raw]

theorem int_cont (r : ℝ) :
    Continuous (fun q : ℝ × ℝ => integrand r q.1 q.2) := by
  unfold integrand
  generalize slots = xs
  induction xs with
  | nil => simp; exact continuous_const
  | cons k xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have hk : Continuous (fun q : ℝ × ℝ => source k r q.1 q.2) := by
      unfold source Bval LiSTO.term ex
      fun_prop
    exact hk.add ih

theorem sphere_value {r : ℝ} (hr : 0 < r) {y : Space} (hy : y ≠ 0) :
    (∫ x, integrand r ‖y‖ ‖r • x-y‖ ∂sphereLaw) = column r ‖y‖ / (2*r*‖y‖^2) := by
  have hs := norm_pos_iff.mpr hy
  unfold integrand column
  generalize slots = xs
  induction xs with
  | nil => simp
  | cons k xs ih =>
    have hc (k : Slot) : Continuous (fun x : Space => source k r ‖y‖ ‖r • x-y‖) := by
      unfold source LiSTO.term Bval ex; fun_prop
    have hf : ∀ l : List Slot,
        Integrable (fun x => (l.map fun i => source i r ‖y‖ ‖r • x-y‖).sum) sphereLaw := by
      intro l
      induction l with
      | nil => simp
      | cons i l hl =>
        obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn
          (hc i).continuousOn
        have ht := (integrable_const (μ := sphereLaw) M).mono' (hc i).aestronglyMeasurable
          (sphereLaw_unit.mono fun x hx => hM x (by simpa [Metric.mem_sphere] using hx))
        exact ht.add hl
    have hk : Integrable (fun x => source k r ‖y‖ ‖r • x-y‖) sphereLaw := by
      simpa using hf [k]
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add hk (hf xs),ih,add_div]
    congr 1
    simp only [source,integral_const_mul,F]
    rw [sphere_shell (Bval k.1.1 k.2.2 r ‖y‖) (by unfold Bval ex;fun_prop) hr hy]
    field_simp

theorem shell_int {x : Space} (hx : x ≠ 0)
    (hi : Integrable (fun y => integrand ‖x‖ ‖y‖ ‖x-y‖)) :
    ‖x‖ * (∫ y, integrand ‖x‖ ‖y‖ ‖x-y‖) = 2*Real.pi * (radial projected ‖x‖ / S) := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let f (y : Space) := integrand r ‖y‖ ‖x-y‖
  let g (q : HeSpatial.P) := integrand r ‖q.2‖ ‖r • q.1-q.2‖
  have hc : Continuous g := (int_cont r).comp
    (f := fun q : HeSpatial.P => (‖q.2‖,‖r • q.1-q.2‖)) (by fun_prop)
  have hv (z : Space) (hz : ‖z‖ = 1) :
      Integrable (fun y => g (z,y)) ∧ (∫ y, g (z,y)) = ∫ y, f y ∧
        (∫ y, ‖g (z,y)‖) = ∫ y, ‖f y‖ := by
    let U := (ℝ ∙ (r • z - x))ᗮ.reflection
    have hu : U (r • z) = x := Submodule.reflection_sub
      (by rw [norm_smul,Real.norm_of_nonneg hr.le,hz,mul_one])
    have he (y : Space) : g (z,y) = f (U y) := by
      unfold g f
      rw [U.norm_map,← hu,← map_sub,U.norm_map]
    simp_rw [he]
    have hcomp := U.measurePreserving.integrable_comp_of_integrable (show Integrable f from hi)
    exact ⟨hcomp,
      U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding f,
      U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (fun y => ‖f y‖)⟩
  have hg : Integrable g (sphereLaw.prod volume) :=
    (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨sphereLaw_unit.mono fun z hz => (hv z hz).1,(integrable_const (∫ y, ‖f y‖)).congr
        (sphereLaw_unit.mono fun z hz => (hv z hz).2.2.symm)⟩
  have he : (∫ y, f y) = ∫ q, g q ∂sphereLaw.prod volume := by
    rw [integral_prod _ hg,integral_congr_ae
      (show (fun z => ∫ y, g (z,y)) =ᵐ[sphereLaw] fun _ => ∫ y, f y from
        sphereLaw_unit.mono fun z hz => (hv z hz).2.1)]
    simp
  change r * (∫ y, f y) = 2*Real.pi * (radial projected r / S)
  have ht : (fun y => ∫ z, g (z,y) ∂sphereLaw) =ᵐ[volume]
      fun y => column r ‖y‖ / (2*r*‖y‖^2) :=
    (Measure.ae_ne (volume : Measure Space) 0).mono fun _ hy => sphere_value hr hy
  rw [he,integral_prod_symm _ hg,integral_congr_ae ht,
    integral_radial (fun t => column r t / (2*r*t^2)),← column_value hr,dr]
  rw [show r*(4*Real.pi*∫ t in Ioi (0:ℝ), column r t / (2*r*t^2)*t^2) =
      2*Real.pi*((2*r)*∫ t in Ioi (0:ℝ), column r t / (2*r*t^2)*t^2) by ring]
  apply congrArg (fun x : ℝ => 2 * Real.pi * x)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht' : 0 < t) => ?_
  field_simp

def projectedScale := scale * LiSTO.scale * (2*Real.pi) / S

theorem projected_ae : ∀ᵐ x : Space, Rφ Li7.trialPhi LiSTO.p x =
    ↑(projectedScale * radial projected ‖x‖ / ‖x‖) := by
  filter_upwards [Rφ_ae Li7.trial_mem LiSTO.p,Measure.ae_ne (volume : Measure Space) 0,
    OAI.Coulomb.memLp_fiber_ae Li7.trial_mem] with x hx hn hi
  have hp := scale_sq.trans_ne (inv_ne_zero den_pos.ne')
  have hs : scale * LiSTO.scale ≠ 0 := mul_ne_zero (fun h => hp (by rw [h];norm_num))
    (by have := LiSTO.positive;unfold LiSTO.scale; positivity)
  have hf : Integrable (fun y => integrand ‖x‖ ‖y‖ ‖x-y‖) := by
    have hh : Integrable (fun y => Li7.trialPhi x y * LiSTO.orbital y) :=
      hi.integrable_mul LiSTO.mem
    apply (hh.re.div_const (scale*LiSTO.scale)).congr
    filter_upwards with y
    simp only [source_eq,Li7.trialPhi,LiSTO.orbital,← Complex.ofReal_mul,
      show ∀ s : ℝ, RCLike.re (s:ℂ) = s from fun _ => rfl]
    exact (div_eq_iff hs).mpr (by ring)
  rw [hx,kernelFn]
  have he : (fun y => star (Li7.trialPhi y x) * LiSTO.p y) =ᵐ[volume]
      fun y => ↑(scale*LiSTO.scale * integrand ‖x‖ ‖y‖ ‖x-y‖) := by
    filter_upwards [LiSTO.p_ae] with y hy
    rw [hy,Li7.trial_symm y x,source_eq,Li7.trialPhi,LiSTO.orbital,Complex.star_def,
      Complex.conj_ofReal,← Complex.ofReal_mul]
    congr 1;ring
  rw [integral_congr_ae he,integral_complex_ofReal,integral_const_mul]
  apply congrArg Complex.ofReal
  rw [eq_div_iff (norm_ne_zero_iff.mpr hn),mul_assoc,mul_comm _ ‖x‖,shell_int hn hf]
  unfold projectedScale
  ring

theorem sto_eval (r : ℝ) : radial sto r = r * LiSTO.raw LiSTO.data r := by
  rw [radial,sto,List.map_map,LiSTO.raw,← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply,LiSTO.term,pow_one,ex]
  ring

theorem norm_eq : ‖Rφ Li7.trialPhi LiSTO.p‖^2 =
    4*Real.pi * projectedScale^2 * ((norm:ℝ)/D) := by
  rw [lp_norm_sq,integral_congr_ae (projected_ae.mono fun _ e => congrArg (fun z : ℂ => ‖z‖^2) e)]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [integral_radial (fun r => (projectedScale * radial projected r / r)^2),
    norm,← (gram_value _ _ valid_gram.1).2,dr,mul_assoc (4*Real.pi),← integral_const_mul (projectedScale^2)]
  apply congrArg (fun x : ℝ => 4 * Real.pi * x)
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  field_simp

theorem overlap_eq : ⟪Rφ Li7.trialPhi LiSTO.p,LiSTO.p⟫_ℂ =
    ↑(4*Real.pi * (projectedScale*LiSTO.scale) * ((mix:ℝ)/D)) := by
  let f (r : ℝ) := projectedScale * radial projected r / r * (LiSTO.scale * LiSTO.raw LiSTO.data r)
  have he : ⟪Rφ Li7.trialPhi LiSTO.p,LiSTO.p⟫_ℂ = ↑(∫ x : Space, f ‖x‖) := by
    rw [orb_inner,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [projected_ae,LiSTO.p_ae] with x hx hy
    rw [hx,hy,Complex.star_def,Complex.conj_ofReal,LiSTO.orbital,← Complex.ofReal_mul]
  rw [he,integral_radial f,mix,← (gram_value _ _ valid_gram.2).2,dr,
    mul_assoc (4*Real.pi),← integral_const_mul (projectedScale*LiSTO.scale)]
  apply congrArg Complex.ofReal
  apply congrArg (fun x : ℝ => 4 * Real.pi * x)
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  unfold f
  rw [sto_eval]
  field_simp

def scaleN : ℤ := 10000^2 * ↑angularScale * ↑common
def mass0 : ℤ := 156813024571946453899433265086751353
def den0 : ℤ := 1351355649106740076800
def cpNum : ℤ := 4 * scaleN * mix^2 * den0^2
def cpDen : ℤ := massSum.c * (S:ℤ)^2 * (D:ℤ)^2 * mass0^2
def sqNum : ℤ := 4 * scaleN * norm * den0 * D * mass0
def check : Bool := decide (0 < cpDen ∧
    10^7 * cpNum ≤ 9967247*cpDen ∧ 9967227*cpDen ≤ 10^7 * cpNum ∧
    10^12*(sqNum-cpNum) ≤ 48^2*cpDen)

attribute [local irreducible] mix norm D S projected LiSTO.moment
theorem calibration :
    LiSTO.alpha^2 = (cpNum:ℝ)/cpDen ∧
    ‖Rφ Li7.trialPhi LiSTO.p‖^2 = (sqNum:ℝ)/cpDen := by
  have hS : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by decide +kernel)
  have hD : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by decide +kernel)
  have ht : 0 < (scaleN:ℝ) := by exact_mod_cast (show 0 < scaleN by decide +kernel)
  have hm : 0 < (mass0:ℝ) := by norm_num [mass0]
  have hd : 0 < (den0:ℝ) := by norm_num [den0]
  have hM := mass_pos
  have h : (LiSTO.moment 0:ℝ) = (mass0:ℝ)/den0 := by
    exact_mod_cast (show LiSTO.moment 0 = (mass0:ℚ)/den0 by decide +kernel)
  have hp : LiSTO.scale^2 = (4*Real.pi*LiSTO.moment 0)⁻¹ := by
    have hh := LiSTO.positive
    rw [LiSTO.scale,inv_pow,Real.sq_sqrt (by positivity)]
  have he : den = Real.pi^2 / (scaleN:ℝ) * massSum.c := by
    unfold den normal scaleN
    norm_num
  rw [LiSTO.alpha,overlap_eq,Complex.ofReal_re,norm_eq]
  simp only [projectedScale,mul_pow,div_pow,hp,scale_sq,he,h,cpNum,cpDen,sqNum,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  constructor <;> field_simp <;> ring

theorem projection_of_check (hc : check = true) :
    |LiSTO.alpha^2 - 9967237/10000000| ≤ 1/1000000 ∧
    ‖Rφ Li7.trialPhi LiSTO.p - (LiSTO.alpha:ℂ) • LiSTO.p‖ ≤ 48/1000000 := by
  simp only [check,decide_eq_true_eq] at hc
  have hd : 0 < (cpDen:ℝ) := by exact_mod_cast hc.1
  have hu : (10:ℝ)^7 * cpNum ≤ 9967247*(cpDen:ℝ) := by exact_mod_cast hc.2.1
  have hl : 9967227*(cpDen:ℝ) ≤ (10:ℝ)^7 * cpNum := by exact_mod_cast hc.2.2.1
  have he : (10:ℝ)^12 * ((sqNum:ℝ)-cpNum) ≤ 48^2*(cpDen:ℝ) := by exact_mod_cast hc.2.2.2
  constructor
  · rw [calibration.1,abs_le]
    constructor <;> field_simp <;> linarith only [hl,hu]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,mul_pow,LiSTO.p_norm,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hi : RCLike.re ((LiSTO.alpha:ℂ)*⟪Rφ Li7.trialPhi LiSTO.p,LiSTO.p⟫_ℂ) =
      LiSTO.alpha^2 := by
    change ((LiSTO.alpha:ℂ)*_).re = _
    rw [Complex.re_ofReal_mul,sq]
    rfl
  rw [hi,calibration.1,calibration.2]
  field_simp
  linarith only [he]

set_option maxHeartbeats 25000000 in
theorem projection_arithmetic : check = true := by decide +kernel

end LiProjection

theorem li_project_trial :
    ‖LiSTO.p‖^2 = 1 ∧ |LiSTO.alpha^2 - 9967237/10000000| ≤ 1/1000000 ∧
    ‖Rφ Li7.trialPhi LiSTO.p - (LiSTO.alpha:ℂ) • LiSTO.p‖ ≤ 48/1000000 :=
  ⟨LiSTO.p_norm,LiProjection.projection_of_check LiProjection.projection_arithmetic⟩

end
end W4Ionization.Unconditional
