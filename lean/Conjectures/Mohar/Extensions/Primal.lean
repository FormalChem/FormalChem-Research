import Batteries.Tactic.OpenPrivate
import Conjectures.Mohar.General.ReflectiveArithmetic

namespace MoharGeneral.Primal
open Reflective
set_option maxHeartbeats 1200000

/-- A finite positive measure written as (location, mass) pairs. -/
abbrev Measure := List (ℝ × ℝ)

noncomputable def mean (μ : Measure) (f : ℝ → ℝ) :=
  (μ.map fun a => a.2 * f a.1).sum

noncomputable def tail (d : ℕ) (x : ℝ) : ℝ := if x ≤ -Real.sqrt (d-1:ℝ) then 1 else 0

structure Row where
  coefficients : List ℚ
  bound : ℚ

noncomputable def value (p : List ℚ) (x : ℝ) := Reflective.eval x (p.map (Rat.castHom ℝ))

/-- The moment LP uses the closed negative tail and the convention log 0 = 0
on complete algebraic packets. The polynomials have ascending coefficients. -/
def Feasible (d : ℕ) (rows : List Row) (pool : List (List ℚ)) (t : ℝ) (μ : Measure) : Prop :=
  (∀ a ∈ μ, 0 ≤ a.2 ∧ -(d:ℝ) ≤ a.1 ∧ a.1 ≤ d) ∧
  mean μ (fun _ => 1) = 1 ∧ mean μ id = 0 ∧ mean μ (fun x => x^3) = t ∧
  mean μ (tail d) = 1/2 ∧
  (∀ r ∈ rows, mean μ (value r.coefficients) ≤ r.bound) ∧
  (∀ p ∈ pool, 0 ≤ mean μ (fun x => Real.log (value p x)))

/-- Equal masses at x ± √y. Setting y=0 gives a rational point. -/
structure Atom where
  x : ℚ
  y : ℚ
  mass : ℚ

noncomputable def expand : List Atom → Measure
  | [] => []
  | a :: as => ((a.x:ℝ) + Real.sqrt a.y, (a.mass:ℝ)/2) ::
    ((a.x:ℝ) - Real.sqrt a.y, (a.mass:ℝ)/2) :: expand as

private def pair (a : Atom) : List ℚ → ℚ × ℚ
  | [] => (0,0)
  | c :: cs =>
    let r := pair a cs
    (c+a.x*r.1+a.y*r.2, r.1+a.x*r.2)

private theorem pair_eval (a : Atom) (p : List ℚ) (s : ℝ) (h : s^2 = a.y) :
    value p (a.x+s) = (pair a p).1 + s*(pair a p).2 := by
  induction p with
  | nil => simp [pair,value,Reflective.eval]
  | cons c cs ih =>
    change (c:ℝ) + (a.x+s)*value cs (a.x+s) = _
    rw [ih,pair]
    simp only [Rat.cast_add,Rat.cast_mul]
    linear_combination ((pair a cs).2:ℝ) * h

private def valid (d : ℕ) (a : Atom) : Prop :=
  0 ≤ a.mass ∧ ((a.y = 0 ∧ -(d:ℚ) ≤ a.x ∧ a.x ≤ d) ∨
    (a.x = 0 ∧ a.y = (d:ℚ)-1 ∧ 4 ≤ d) ∨ (a.x = -1/2 ∧ a.y = 29/4 ∧ d = 11))

private instance (d : ℕ) (a : Atom) : Decidable (valid d a) := by unfold valid; infer_instance

private def part (d : ℕ) (a : Atom) : ℚ :=
  if a.y = 0 then (if a.x < 0 ∧ (d:ℚ)-1 ≤ a.x^2 then 1 else 0) else 1/2

private theorem support (d : ℕ) (hd : 4 ≤ d) (a : Atom) (h : valid d a) :
    let s := Real.sqrt a.y
    0 ≤ (a.mass:ℝ) ∧ 0 ≤ a.y ∧ -(d:ℝ) ≤ a.x-s ∧ a.x+s ≤ d ∧
      tail d (a.x+s) + tail d (a.x-s) = 2*(part d a:ℝ) := by
  intro s
  refine ⟨by exact_mod_cast h.1, ?_⟩
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr := Real.sq_sqrt (show 0 ≤ (d:ℝ)-1 by linarith)
  have hr' := Real.sqrt_nonneg ((d:ℝ)-1)
  rcases h.2 with ⟨hy,hl,hu⟩ | ⟨hx,hy,_⟩ | ⟨hx,hy,he⟩
  · have hp : (a.x:ℝ) ≤ -Real.sqrt (d-1:ℝ) ↔ a.x < 0 ∧ (d:ℚ)-1 ≤ a.x^2 := by
      rw [← Rat.cast_lt (K := ℝ), ← Rat.cast_le (K := ℝ)]
      push_cast
      constructor
      · intro h; constructor <;> nlinarith
      rintro ⟨h1,h2⟩; nlinarith
    simp only [s, hy, Rat.cast_zero, Real.sqrt_zero, sub_zero, add_zero, part,
      tail, hp, ite_true, le_refl, true_and]
    refine ⟨by exact_mod_cast hl, by exact_mod_cast hu, ?_⟩
    split <;> norm_num
  · have hy' : 0 < a.y := by
      rw [hy]
      have : (4:ℚ) ≤ d := by exact_mod_cast hd
      linarith
    have hpos : 0 < Real.sqrt (d-1:ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hse : s = Real.sqrt (d-1:ℝ) := by simp [s,hy]
    rw [hx, Rat.cast_zero, zero_add, zero_sub, hse, part, ite_eq_right hy'.ne']
    refine ⟨hy'.le, by nlinarith, by nlinarith, ?_⟩
    simp [tail, show ¬Real.sqrt (d-1:ℝ) ≤ -Real.sqrt (d-1:ℝ) by linarith]
  · subst d
    have hs2 : s^2 = 29/4 := by
      rw [show s^2 = (a.y:ℝ) from Real.sq_sqrt (by rw [hy]; norm_num), hy]
      norm_num
    have ht : 267/100 < s := by nlinarith
    have hr2 : Real.sqrt ((↑(11:ℕ):ℝ)-1) < 317/100 := by
      have h11 : ((↑(11:ℕ):ℝ)-1) = 10 := by norm_num
      rw [h11]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
    have hx' : (a.x:ℝ) = -1/2 := by rw [hx]; norm_num
    rw [part, ite_eq_right (by rw [hy]; norm_num : a.y ≠ 0), hx']
    refine ⟨by rw [hy]; norm_num, by nlinarith, by nlinarith, ?_⟩
    unfold tail
    have hpos : 0 < -1/2+s := by linarith only [ht]
    have hneg : -1/2-s ≤ -Real.sqrt ((↑(11:ℕ):ℝ)-1) := by
      linarith only [ht,hr2]
    rw [ite_eq_right (not_le.mpr (lt_of_le_of_lt (neg_nonpos.mpr (Real.sqrt_nonneg _)) hpos)),
      ite_eq_left hneg]
    norm_num

private def moment (as : List Atom) (p : List ℚ) :=
  (as.map fun a => a.mass * (pair a p).1).sum

private theorem mean_cons (a : Atom) (as : List Atom) (f : ℝ → ℝ) :
    mean (expand (a::as)) f = (a.mass:ℝ)/2 *
      (f (a.x + Real.sqrt a.y) + f (a.x - Real.sqrt a.y)) + mean (expand as) f := by
  simp only [mean,expand,List.map_cons,List.sum_cons]
  ring

private theorem eval_mean (as : List Atom) (hy : ∀ a ∈ as, 0 ≤ a.y) (p : List ℚ) :
    mean (expand as) (value p) = (moment as p:ℝ) := by
  induction as with
  | nil => simp [mean,expand,moment]
  | cons a as ih =>
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ a.y by exact_mod_cast hy a (by simp))
    rw [mean_cons, sub_eq_add_neg, pair_eval a p _ hs, pair_eval a p _ ((neg_sq _).trans hs),
      ih (fun b hb => hy b (by simp [hb]))]
    simp only [moment,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul]; ring

open private expNumerator expDenominator baseScale from Conjectures.Mohar.General.ReflectiveArithmetic

private def witness (u : ℤ) : LogWitness :=
  ⟨u, (expNumerator u * baseScale / expDenominator).toNat⟩

private def good (a : Atom) (p : List ℚ) (u : ℤ) : Bool :=
  let z := pair a p
  let r := z.1^2 - a.y*z.2^2
  if r = 0 then decide (z.1 = 0 ∧ z.2 = 0 ∧ u = 0)
  else checkLog |r⁻¹| (witness u)

private theorem good_log (a : Atom) (p : List ℚ) (u : ℤ) (hy : 0 ≤ a.y)
    (hg : good a p u = true) :
    -((witness u).upper : ℝ) ≤ Real.log (value p (a.x + Real.sqrt a.y)) +
      Real.log (value p (a.x - Real.sqrt a.y)) := by
  let r := (pair a p).1^2 - a.y*(pair a p).2^2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ a.y by exact_mod_cast hy)
  have he : value p (a.x + Real.sqrt a.y) * value p (a.x - Real.sqrt a.y) = (r:ℝ) := by
    rw [sub_eq_add_neg, pair_eval a p _ hs, pair_eval a p _ ((neg_sq _).trans hs)]
    unfold r; push_cast
    linear_combination -((pair a p).2:ℝ)^2 * hs
  by_cases hr : r = 0
  · simp only [good, show (pair a p).1^2 - a.y*(pair a p).2^2 = 0 from hr, ite_true,
      decide_eq_true_eq] at hg
    obtain ⟨hx,hy',rfl⟩ := hg
    rw [sub_eq_add_neg, pair_eval a p _ hs, pair_eval a p _ ((neg_sq _).trans hs)]
    simp [hx,hy',LogWitness.upper,witness]
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  have hm := mul_ne_zero_iff.mp (he ▸ hn : value p (a.x + Real.sqrt a.y) *
    value p (a.x - Real.sqrt a.y) ≠ 0)
  rw [← Real.log_mul hm.1 hm.2, he]
  have hw : checkLog |r⁻¹| (witness u) = true := by
    unfold r at hr ⊢
    simpa only [good, ite_eq_right hr] using hg
  have hl := checkLog_sound (show (0:ℝ) < ((|r⁻¹|:ℚ):ℝ) by
    rw [Rat.cast_abs,Rat.cast_inv]; exact abs_pos.mpr (inv_ne_zero hn)) hw
  rw [Rat.cast_abs,Rat.cast_inv,Real.log_abs,Real.log_inv] at hl
  linarith

private def checkSum (p : List ℚ) : List Atom → List ℤ → ℚ → Bool
  | [], [], z => decide (z ≤ 0)
  | a::as, u::us, z => good a p u && checkSum p as us (z + a.mass * (witness u).upper)
  | _, _, _ => false

private theorem log_sum (p : List ℚ) (as : List Atom) (us : List ℤ) (z : ℚ)
    (hv : ∀ a ∈ as, 0 ≤ a.mass ∧ 0 ≤ a.y) (h : checkSum p as us z = true) :
    (z:ℝ) ≤ 2 * mean (expand as) (fun x => Real.log (value p x)) := by
  induction as generalizing us z with
  | nil =>
    cases us <;> simp [checkSum] at h
    simpa [mean,expand] using h
  | cons a as ih =>
    cases us with
    | nil => simp [checkSum] at h
    | cons u us =>
      simp only [checkSum,Bool.and_eq_true] at h
      have hrec := ih us _ (fun b hb => hv b (by simp [hb])) h.2
      obtain ⟨hw,hy⟩ := hv a (by simp)
      have hh := mul_le_mul_of_nonneg_left (good_log a p u hy h.1)
        (show (0:ℝ) ≤ a.mass by exact_mod_cast hw)
      rw [mean_cons]
      push_cast at hrec
      linarith only [hrec,hh]

private def checkPool (as : List Atom) : List (List ℚ) → List (List ℤ) → Bool
  | [], [] => true
  | p::ps, w::ws => checkSum p as w 0 && checkPool as ps ws
  | _, _ => false

private theorem pool_sound (as : List Atom) (ps : List (List ℚ)) (ws : List (List ℤ))
    (hv : ∀ a ∈ as, 0 ≤ a.mass ∧ 0 ≤ a.y) (h : checkPool as ps ws = true) :
    ∀ p ∈ ps, 0 ≤ mean (expand as) (fun x => Real.log (value p x)) := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => simp [checkPool] at h
    | cons w ws =>
      simp only [checkPool, Bool.and_eq_true] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · have hh := log_sum _ _ _ _ hv h.1
        rw [Rat.cast_zero] at hh
        linarith
      exact ih _ h.2 q hm

def check (d : ℕ) (rows : List Row) (pool : List (List ℚ)) (t : ℚ)
    (as : List Atom) (ws : List (List ℤ)) : Bool :=
  decide (4 ≤ d ∧ (∀ a ∈ as, valid d a) ∧ moment as [1] = 1 ∧
    moment as [0,1] = 0 ∧ moment as [0,0,0,1] = t ∧
    (as.map fun a => a.mass * part d a).sum = 1/2 ∧
    (∀ r ∈ rows, moment as r.coefficients ≤ r.bound)) && checkPool as pool ws

theorem check_sound (d : ℕ) (rows : List Row) (pool : List (List ℚ)) (t : ℚ)
    (as : List Atom) (ws : List (List ℤ)) (h : check d rows pool t as ws = true) :
    Feasible d rows pool t (expand as) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd,hv,hm,hz,ht,htail,hr⟩,hp⟩ := h
  have hs (a : Atom) (ha : a ∈ as) := support d hd a (hv a ha)
  have hy (a : Atom) (ha : a ∈ as) := (hs a ha).2.1
  have aux (bs : List Atom) (hb : ∀ a ∈ bs, valid d a) :
      (∀ a ∈ expand bs, 0 ≤ a.2 ∧ -(d:ℝ) ≤ a.1 ∧ a.1 ≤ d) ∧
      mean (expand bs) (tail d) = (((bs.map fun a => a.mass * part d a).sum : ℚ):ℝ) := by
    induction bs with
    | nil => simp [expand,mean]
    | cons a bs ih =>
      obtain ⟨hw,_,hl,hu,he⟩ := support d hd a (hb a (by simp))
      obtain ⟨h1,h2⟩ := ih (fun b h => hb b (by simp [h]))
      constructor
      · simp only [expand, List.forall_mem_cons]
        exact ⟨⟨by positivity,by linarith [Real.sqrt_nonneg (a.y:ℝ)],hu⟩,
          ⟨by positivity,hl,by linarith [Real.sqrt_nonneg (a.y:ℝ)]⟩,h1⟩
      rw [mean_cons, he, h2]
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul]
      ring
  obtain ⟨hsup,he⟩ := aux as hv
  refine ⟨hsup, ?_, ?_, ?_, ?_, ?_, pool_sound _ _ _ (fun a ha =>
    ⟨(hv a ha).1, hy a ha⟩) hp⟩
  · rw [show (fun _ : ℝ => (1:ℝ)) = value [1] by funext x; simp [value,Reflective.eval],
      eval_mean as hy, hm, Rat.cast_one]
  · rw [show (id : ℝ → ℝ) = value [0,1] by funext x; simp [value,Reflective.eval],
      eval_mean as hy, hz, Rat.cast_zero]
  · rw [show (fun x : ℝ => x^3) = value [0,0,0,1] by
      funext x; simp [value,Reflective.eval]; ring, eval_mean as hy, ht]
  · rw [he,htail]; norm_num
  intro r hmem
  rw [eval_mean as hy]; exact_mod_cast hr r hmem

private noncomputable def scale (c : ℝ) (μ : Measure) : Measure :=
  μ.map fun a => (a.1,c*a.2)

private theorem mix_mean (c : ℝ) (μ ν : Measure) (f : ℝ → ℝ) :
    mean (scale (1-c) μ ++ scale c ν) f = (1-c)*mean μ f + c*mean ν f := by
  have he (t : ℝ) (l : Measure) : mean (scale t l) f = t*mean l f := by
    induction l with
    | nil => simp [mean,scale]
    | cons a l ih =>
      simp only [mean, scale, List.map_cons, List.sum_cons] at *
      rw [ih]; ring
  rw [← he, ← he]
  simp [mean]

/-- Convex interpolation preserves the entire finite family of log constraints. -/
theorem feasible_interval {d : ℕ} {rows : List Row} {pool : List (List ℚ)}
    {l h : ℝ} {μ ν : Measure} (hl : Feasible d rows pool l μ)
    (hh : Feasible d rows pool h ν) (hlt : l < h) (t : ℝ) (ht : t ∈ Set.Icc l h) :
    ∃ ρ, Feasible d rows pool t ρ := by
  let c := (t-l)/(h-l)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le)
  have hd : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr
    (sub_le_sub_right ht.2 _))
  obtain ⟨hs,ha,hb,he,hf,hr,hp⟩ := hl
  obtain ⟨hs',ha',hb',he',hf',hr',hp'⟩ := hh
  refine ⟨scale (1-c) μ ++ scale c ν, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hmem
    rcases List.mem_append.mp hmem with hmem|hmem
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
      exact ⟨mul_nonneg hd (hs _ hx).1,(hs _ hx).2⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
    exact ⟨mul_nonneg hc (hs' _ hx).1,(hs' _ hx).2⟩
  · rw [mix_mean,ha,ha']; ring
  · rw [mix_mean,hb,hb']; ring
  · rw [mix_mean,he,he']
    have : c*(h-l) = t-l := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    linarith
  · rw [mix_mean,hf,hf']; ring
  · intro r hmem
    rw [mix_mean]
    linarith [mul_le_mul_of_nonneg_left (hr _ hmem) hd, mul_le_mul_of_nonneg_left (hr' _ hmem) hc]
  intro p hmem
  rw [mix_mean]
  exact add_nonneg (mul_nonneg hd (hp _ hmem)) (mul_nonneg hc (hp' _ hmem))

end MoharGeneral.Primal
