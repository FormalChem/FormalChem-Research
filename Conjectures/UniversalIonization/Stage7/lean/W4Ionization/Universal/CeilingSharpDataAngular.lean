import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalBridge

namespace W4Ionization.Universal
open MeasureTheory Polynomial

set_option maxHeartbeats 2000000
set_option maxRecDepth 50000

def sharpRealizes (N : ℕ) (row : List ℤ) (p : ℝ[X]) : Prop :=
  (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval t) ∧ p.natDegree ≤ N ∧
  ∀ l ≤ N, (row[l]! : ℝ) = ∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw

private noncomputable def ev (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: as => a + x * ev x as

private def plus : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::plus as bs

private theorem ev_plus (x : ℝ) (a b : List ℤ) :
    ev x (plus a b) = ev x a + ev x b := by
  induction a generalizing b with
  | nil => simp [plus, ev]
  | cons a as ih =>
    cases b <;> simp [plus, ev, ih]
    ring

private theorem ev_scale (x : ℝ) (a : ℤ) (b : List ℤ) :
    ev x (b.map (a * ·)) = a * ev x b := by
  induction b with
  | nil => simp [ev]
  | cons b bs ih => simp [ev, ih]; ring

-- Clear (1+y)^n after substituting x = y/(1+y).
private def transform : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a::as =>
    let (p,d) := transform as
    (plus (d.map (a * ·)) (0::p), plus d (0::d))

private theorem ev_transform (x y : ℝ) (h : (1+y)*x = y) (a : List ℤ) :
    (1+y)^a.length * ev x a = (1+y) * ev y (transform a).1 ∧
    (1+y)^a.length = ev y (transform a).2 := by
  induction a with
  | nil => simp [ev,transform]
  | cons a as ih =>
    simp only [transform, ev_plus, ev_scale, ev, List.length_cons, pow_succ, Int.cast_zero]
    constructor
    · rw [← ih.2]
      linear_combination y * ih.1 + ((1+y)^as.length * ev x as) * h
    · rw [← ih.2]; ring

def sharpPositive (a : List ℤ) : Bool :=
  decide (0 ≤ a.sum) && (transform a).1.all (fun v => decide (0 ≤ v))

private theorem ev_pos {a : List ℤ} (ha : sharpPositive a = true)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ ev x a := by
  simp only [sharpPositive, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  rcases hx'.eq_or_lt with h | h
  · subst x
    have H (b : List ℤ) : ev 1 b = b.sum := by
      induction b with
      | nil => simp [ev]
      | cons b bs ih => simp [ev, ih]
    rw [H]; exact_mod_cast ha.1
  let y := x / (1-x)
  have hy : 0 ≤ y := div_nonneg hx (by linarith)
  have H (b : List ℤ) (hb : ∀ v ∈ b, 0 ≤ v) : 0 ≤ ev y b := by
    induction b with
    | nil => rfl
    | cons b bs ih =>
      exact add_nonneg (by exact_mod_cast hb b (by simp) : (0:ℝ) ≤ b)
        (mul_nonneg hy (ih (fun v hv => hb v (List.mem_cons_of_mem _ hv))))
  have he : (1+y)*x = y := by unfold y; field_simp; ring
  apply nonneg_of_mul_nonneg_right _ (show 0 < (1+y)^a.length by positivity)
  rw [(ev_transform x y he a).1]
  exact mul_nonneg (by positivity) (H _ ha.2)

-- lcm(1,...,129) clears the integrals of all monomials up to degree 128.
-- The kernel independently checks the denominator of every scaled moment.
private def scale : ℕ := 13353756090997411579403749204440236542538872688049072000

private def coeff (k l : ℕ) : ℚ :=
  if l ≤ k then (-1:ℚ)^l * scale * k.factorial * k.factorial /
    ((k-l).factorial * (k+l+1).factorial : ℚ) else 0

private def dot (l : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, a::as => a * (coeff k l).num + dot l (k+1) as

private def contract : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + contract as bs
  | _, _ => 0

private def dual (k n l : ℕ) : List ℤ :=
  (List.range' k n).map fun j => (coeff j l).num

private theorem contract_eq (a : List ℤ) (k n l : ℕ) (h : a.length ≤ n) :
    contract a (dual k n l) = dot l k a := by
  induction a generalizing k n with
  | nil => simp [contract, dot]
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [dual, List.range'_succ, List.map_cons, contract, dot]
      exact congrArg (fun v => a * (coeff k l).num + v) (ih (k+1) n (by simpa using h))

def sharpMoments (a : List ℤ) : List ℤ :=
  (List.range 65).map fun l => contract a (dual 0 65 l)

private noncomputable def poly : List ℤ → ℝ[X]
  | [] => 0
  | a::as => C (a : ℝ) + C (1/2 : ℝ) * (1-X) * poly as

private theorem poly_eval (t : ℝ) (a : List ℤ) :
    (poly a).eval t = ev ((1-t)/2) a := by
  induction a with
  | nil => simp [ev, poly]
  | cons a as ih => simp only [ev, poly, eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X, ih]; ring

private theorem poly_deg (a : List ℤ) : (poly a).natDegree ≤ a.length - 1 := by
  induction a with
  | nil => simp [poly]
  | cons a as ih =>
    cases as with
    | nil => simp [poly]
    | cons b bs =>
      rw [poly]
      refine natDegree_add_le_of_degree_le (by simp) ?_
      have hd : (C (1/2 : ℝ) * (1-X)).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact (natDegree_sub_le _ _).trans (by simp))
      exact natDegree_mul_le.trans (by simp only [List.length_cons] at *; omega)

set_option maxHeartbeats 0 in
private theorem table :
    (List.range 65).all (fun k => (List.range 65).all
      (fun l => decide ((coeff k l).den = 1))) = true := by decide +kernel

private theorem moment (l : ℕ) (hl : l ≤ 64) (k : ℕ) (a : List ℤ) (hk : k+a.length ≤ 65) :
    (∫ x in (0:ℝ)..1, (scale:ℝ) * x^k * ev x a * polarLegendre l x) = (dot l k a : ℝ) := by
  induction a generalizing k with
  | nil => simp [ev, dot]
  | cons a as ih =>
    have hd := table
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd
    have hden := hd k (by simp at hk; omega) l (by omega)
    have hc : ((coeff k l).num : ℝ) = ((coeff k l : ℚ) : ℝ) := by
      have hh := Rat.num_div_den (coeff k l)
      rw [hden, Nat.cast_one, div_one] at hh
      simpa only [Rat.cast_intCast] using congrArg (fun q : ℚ => (q : ℝ)) hh
    have hbase : (∫ x in (0:ℝ)..1, (scale:ℝ) * x^k * polarLegendre l x) =
        ((coeff k l : ℚ) : ℝ) := by
      have H := polar_legendre_moment k l
      simp only [mul_assoc, intervalIntegral.integral_const_mul] at H ⊢
      apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
      rw [mul_left_comm, H]
      unfold coeff
      split <;> simp [Nat.factorial_succ k]; field_simp
    have hp : Continuous (polarLegendre l) := by
      simp_rw [show polarLegendre l = fun x => legendre l (1-2*x) by funext x; rw [legendre_polar]]
      exact (legendrePoly l).continuous.comp (by fun_prop : Continuous (fun x : ℝ => 1-2*x))
    have he (b : List ℤ) : Continuous (fun x => ev x b) := by
      induction b with
      | nil => simp only [ev]; fun_prop
      | cons b bs ihb => simp only [ev]; fun_prop
    have heq (x : ℝ) : (scale:ℝ) * x^k * ev x (a::as) * polarLegendre l x =
        a * ((scale:ℝ) * x^k * polarLegendre l x) +
          (scale:ℝ) * x^(k+1) * ev x as * polarLegendre l x := by rw [ev]; ring
    simp_rw [heq]
    have he' := he as
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hbase, ih (k+1) (by simp at hk; omega), dot, Int.cast_add, Int.cast_mul, hc]

theorem sharpRealizes_moments (a : List ℤ) (hlen : a.length ≤ 65)
    (hpos : sharpPositive a = true) : ∃ p, sharpRealizes 64 (sharpMoments a) p := by
  refine ⟨C (scale:ℝ) * poly a, ?_, ?_, ?_⟩
  · intro t ht
    rw [eval_mul, eval_C, poly_eval]
    exact mul_nonneg (by positivity) (ev_pos hpos (by linarith [ht.2]) (by linarith [ht.1]))
  · exact natDegree_mul_le.trans (by rw [natDegree_C]; have := poly_deg a; omega)
  · intro l hl
    let p := C (scale:ℝ) * poly a
    have hpoly : (fun x : Position => p.eval (x 2) * legendre l (x 2)) =
        fun x => (p * legendrePoly l).eval (x 2) := by funext x; simp [legendre]
    change _ = ∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw
    rw [hpoly, sphereLaw_eval_poly]
    have hsub := intervalIntegral.integral_comp_sub_mul (a := (0:ℝ)) (b := 1)
      (fun t => (p * legendrePoly l).eval t) (by norm_num : (2:ℝ) ≠ 0) 1
    simp only [mul_zero, sub_zero, mul_one, show (1:ℝ) - 2 = -1 by norm_num, smul_eq_mul] at hsub
    rw [show (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, (p * legendrePoly l).eval t =
        ∫ u in (0:ℝ)..1, (p * legendrePoly l).eval (1 - 2 * u) by rw [hsub]; ring]
    rw [getElem!_pos _ l (by simp [sharpMoments]; omega)]
    simp only [sharpMoments, List.getElem_map, List.getElem_range]
    rw [contract_eq a 0 65 l hlen, ← moment l hl 0 a (by omega)]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [p, eval_mul, eval_C, poly_eval, show (1-(1-2*u))/2 = u by ring,
      show (legendrePoly l).eval (1-2*u) = polarLegendre l u from legendre_polar l u, pow_zero, mul_one]

end W4Ionization.Universal
