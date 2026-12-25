module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumSharp
set_option autoImplicit true

/-- Homogeneous evaluation, in ascending degree of the first variable. -/
def homogeneous (f : α → ℝ) (x y : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => f a * y ^ p.length + x * homogeneous f x y p

private theorem homogeneous_nonneg (f : α → ℝ) (p : List α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : ∀ a ∈ p, 0 ≤ f a) : 0 ≤ homogeneous f x y p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    exact add_nonneg (mul_nonneg (hp a (by simp)) (pow_nonneg hy _))
      (mul_nonneg hx (ih fun b hb => hp b (by simp [hb])))

/-- Entries are the integer coefficients of the homogeneous numerator after clearing denominators. -/
def weightCheck (rows : List (List ℤ)) : Bool :=
  rows.all fun row => row.all fun c => decide (0 ≤ c)

theorem weightCheck_sound {rows : List (List ℤ)} (h : weightCheck rows = true)
    {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ homogeneous (homogeneous (fun c : ℤ => (c : ℝ)) s t) x y rows := by
  simp only [weightCheck, List.all_eq_true, decide_eq_true_eq] at h
  exact homogeneous_nonneg _ _ hx hy fun row hr =>
    homogeneous_nonneg _ _ hs ht fun c hc => by exact_mod_cast h row hr c hc

def weightMargin (r b m n k : ℝ) :=
  72*b*(3*r^2+7*b*r+3*b^2)*((k+m)*r^2+n*r+2*k) -
    25*k*(4*r^2+5*b*r+4*b^2)^2

/-- Clearing the angular denominator preserves a strict positive margin of one integer unit. -/
def chartMargin (u v s t m n k : ℝ) :=
  let e := 14*(s+t)
  let j := 15*s+14*t
  let h := e*u
  let g := j*v
  72*j*e*(3*h^2+7*h*g+3*g^2)*((k+m)*u^2+n*u*v+2*k*v^2) -
    25*k*(4*h^2+5*h*g+4*g^2)^2 - v^4*(s+t)^4

private theorem chart_at (r b m n k : ℝ) :
    chartMargin r 1 (14*b-14) (15-14*b) m n k = 14^4 * weightMargin r b m n k - 1 := by
  unfold chartMargin weightMargin
  ring


/-- Radial projective coordinates cover [0,1], [1,2], and [2,∞). The second
    pair of homogeneous coordinates spans the whole interval 1 ≤ b ≤ 15/14. -/
def weightCoeffs0 : List (List ℤ) :=
  [[19668991, 65329148, 74511354, 31449596, 2591999],
   [266146044, 1007113840, 1407163944, 856366544, 190144796],
   [653686650, 2510891688, 3579541692, 2239170168, 516795114],
   [523379580, 2026520816, 2917190280, 1846932400, 432857756],
   [27966847, 115862652, 174866490, 113650764, 26673679]]

private theorem chart0 {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ chartMargin x (x+y) s t 3 22 16 := by
  have h := weightCheck_sound (rows := weightCoeffs0) (by decide +kernel) hx hy hs ht
  convert h using 1
  norm_num [weightCoeffs0, homogeneous, chartMargin]
  ring

def weightCoeffs1 : List (List ℤ) :=
  [[63924223, 264828924, 406246842, 273345180, 67996639],
   [275673212, 1282655344, 2180144040, 1613571104, 440383596],
   [458226042, 2534533992, 4850157948, 3927526152, 1153637754],
   [378935420, 2528409392, 5328874632, 4586975776, 1407549516],
   [127233791, 1007991932, 2272831674, 2030342492, 638262559]]

private theorem chart1 {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ chartMargin (2*x+y) (x+y) s t 13 13 16 := by
  have h := weightCheck_sound (rows := weightCoeffs1) (by decide +kernel) hx hy hs ht
  convert h using 1
  norm_num [weightCoeffs1, homogeneous, chartMargin]
  ring

def weightCoeffs2 : List (List ℤ) :=
  [[508935167, 4031967740, 9091326714, 8121369980, 2553050239],
   [1001274624, 7997420928, 18113664576, 16240847392, 5123329120],
   [895246464, 6272718144, 13518990240, 11801171760, 3659653200],
   [259077504, 1781360896, 3801372960, 3294973248, 1015883680],
   [3995264, 86512832, 235566912, 227576384, 74527040]]

private theorem chart2 {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ chartMargin (x+2*y) y s t 55 46 64 := by
  have h := weightCheck_sound (rows := weightCoeffs2) (by decide +kernel) hx hy hs ht
  convert h using 1
  norm_num [weightCoeffs2, homogeneous, chartMargin]
  ring

private theorem tangent_bound {r m n k : ℝ}
    (hk : 0 < k) (hc : 2*m^2+n^2 ≤ 2*k^2) : m*r+n ≤ k*Real.sqrt (r^2+2) := by
  have hs := Real.sq_sqrt (show 0 ≤ r^2+2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (m*r+n)^2 ≤ k^2*(r^2+2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ r^2+2 by positivity),
        sq_nonneg (n*r-2*m)]
    _ = (k*Real.sqrt (r^2+2))^2 := by rw [mul_pow, hs]

theorem full_radius_weight_numerator (r b : ℝ) (hr : 0 ≤ r) (hb : 1 ≤ b) (hb' : b ≤ 15/14) :
    25*(4*r^2+5*b*r+4*b^2)^2 <
      72*b*(3*r^2+7*b*r+3*b^2)*(r^2+2+r*Real.sqrt (r^2+2)) := by
  have hs : 0 ≤ 14*b-14 := by linarith
  have ht : 0 ≤ 15-14*b := by linarith
  have bb : 0 ≤ b := by linarith
  have finish (m n k : ℝ) (hk : 0 < k)
      (hc : 2*m^2+n^2 ≤ 2*k^2) (H : 0 ≤ chartMargin r 1 (14*b-14) (15-14*b) m n k) :
      25*(4*r^2+5*b*r+4*b^2)^2 <
        72*b*(3*r^2+7*b*r+3*b^2)*(r^2+2+r*Real.sqrt (r^2+2)) := by
    rw [chart_at] at H
    have hpos : 0 < weightMargin r b m n k := by linarith
    unfold weightMargin at hpos
    apply lt_of_mul_lt_mul_left (a := k) _ hk.le
    have h := mul_le_mul_of_nonneg_left (tangent_bound (r := r) hk hc)
      (show 0 ≤ 72*b*(3*r^2+7*b*r+3*b^2)*r by positivity)
    linarith only [hpos, h]
  by_cases h : r ≤ 1
  · have H := chart0 hr (sub_nonneg.mpr h) hs ht
    rw [show r+(1-r)=1 by ring] at H
    exact finish 3 22 16 (by norm_num) (by norm_num) H
  by_cases hh : r ≤ 2
  · have H := chart1 (show 0 ≤ r-1 by linarith) (sub_nonneg.mpr hh) hs ht
    rw [show 2*(r-1)+(2-r)=r by ring, show r-1+(2-r)=1 by ring] at H
    exact finish 13 13 16 (by norm_num) (by norm_num) H
  · have H := chart2 (show 0 ≤ r-2 by linarith) (show (0:ℝ) ≤ 1 by norm_num) hs ht
    rw [show r-2+2*1=r by ring] at H
    exact finish 55 46 64 (by norm_num) (by norm_num) H

end AtomicIonization.HeliumSharp
