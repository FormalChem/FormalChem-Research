import Mathlib

open MeasureTheory
namespace Stage8N2Sharp.Poly

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x::xs, y::ys => (x+y) :: add xs ys

def scale (c : ℤ) (p : List ℤ) := p.map (c * ·)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => add (scale a q) (0 :: mul p q)

def weights : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a::p, n => (n*a) :: weights p (n+1)

noncomputable section
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x*ev p x

theorem ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => simp only [add,ev,Int.cast_add,ih]; ring

theorem ev_scale (a : ℤ) (p : List ℤ) (x : ℝ) : ev (scale a p) x = a*ev p x := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih =>
    change ev (a*b :: scale a p) x = _
    rw [ev,ih,ev,Int.cast_mul]
    ring

theorem ev_mul (p q : List ℤ) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih =>
    rw [mul,ev_add,ev_scale,ev,ih,ev,Int.cast_zero]
    ring

theorem cont (p : List ℤ) : Continuous (ev p) := by
  induction p with
  | nil => simp [show ev [] = fun _ => 0 by ext; rw [ev]]; exact continuous_const
  | cons a p ih =>
    change Continuous (fun x => ev (a::p) x)
    simp_rw [ev]
    fun_prop

theorem deriv (p : List ℤ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => t^(n+1)*ev p t) (x^n*ev (weights p (n+1)) x) x := by
  induction p generalizing n with
  | nil =>
    simp only [weights,ev,mul_zero]
    exact hasDerivAt_const _ _
  | cons a p ih =>
    have e : (fun t => t^(n+1)*ev (a::p) t) =
        fun t => t^(n+1)*(a:ℝ) + t^(n+1+1)*ev p t := by
      funext t; rw [ev,pow_succ _ (n+1)]; ring
    rw [e]
    convert! ((((hasDerivAt_id' x).pow (n+1)).mul_const (a:ℝ)).add (ih (n+1))) using 1
    simp only [weights,ev,Int.cast_mul,Int.cast_natCast,Nat.add_sub_cancel,pow_succ]
    ring

theorem primitive {p q : List ℤ} {c : ℤ} (hc : (c:ℝ) ≠ 0)
    (h : weights q 1 = scale c p) (a b : ℝ) :
    (∫ t in a..b, ev p t) = (b*ev q b - a*ev q a)/c := by
  have hd (x : ℝ) : HasDerivAt (fun t => t*ev q t / c) (ev p x) x := by
    have he := (deriv q 0 x).div_const (c:ℝ)
    simpa only [zero_add,pow_one,pow_zero,one_mul,h,ev_scale,mul_div_cancel_left₀ _ hc] using he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((cont p).intervalIntegrable ..),sub_div]
end
end Stage8N2Sharp.Poly
