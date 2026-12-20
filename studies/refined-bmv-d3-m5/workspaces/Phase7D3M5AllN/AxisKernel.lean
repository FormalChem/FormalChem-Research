import AllSupport

namespace RefinedBMV.Phase7H.Newton.Code
open AddMonoidAlgebra
noncomputable section
set_option maxHeartbeats 2500000

inductive Axis
  | horiz
  | vert

def Axis.coord (d : Axis) (a : ℝ × ℝ) :=
  match d with
  | .horiz => a.1
  | .vert => a.2

def Axis.other (d : Axis) (a : ℝ × ℝ) :=
  match d with
  | .horiz => a.2
  | .vert => a.1

def Axis.atRate (d : Axis) (r : ℝ) :=
  match d with
  | .horiz => expo r 0
  | .vert => expo 0 r

def Axis.moment (d : Axis) (g : ℝ → ℝ) (k : ℕ) (p : Plane) :=
  observe (fun a => (d.coord a)^k*g (d.other a)) p

def Axis.kills (d : Axis) (p : Plane) :=
  ∀ (g : ℝ → ℝ) (k : ℕ), k < 4 → ∀ r : Plane, d.moment g k (p*r) = 0

theorem Axis.moment_add (d : Axis) (g : ℝ → ℝ) (k : ℕ) (p q : Plane) :
    d.moment g k (p+q) = d.moment g k p + d.moment g k q := observe_add _ _ _

theorem Axis.moment_sub (d : Axis) (g : ℝ → ℝ) (k : ℕ) (p q : Plane) :
    d.moment g k (p-q) = d.moment g k p - d.moment g k q := by
  rw [eq_sub_iff_add_eq, ← moment_add, sub_add_cancel]

theorem Axis.moment_scale (d : Axis) (g : ℝ → ℝ) (k : ℕ) (t : ℝ) (r : Plane) :
    d.moment g k (scalar t*r) = t*d.moment g k r := by
  rw [scalar, ← Algebra.smul_def]
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp [moment, observe]
  | add x y ih jh => rw [smul_add, moment_add, ih, jh, moment_add, mul_add]
  | single m a => simp [moment, observe, mul_assoc]

theorem Axis.single_moment (d : Axis) (g : ℝ → ℝ) (k : ℕ) (t : ℝ)
    (m : ℝ × ℝ) (a : ℝ) :
    d.moment g k (d.atRate t * single m a) =
      a * ((t + d.coord m)^k * g (d.other m)) := by
  cases d <;> simp [atRate, expo, single_mul_single, moment, observe_single, coord, other]

theorem Axis.atRate_mul (d : Axis) (a b : ℝ) :
    d.atRate a * d.atRate b = d.atRate (a+b) := by
  cases d <;> simp [atRate, expo, single_mul_single, Prod.mk_add_mk]

theorem Axis.atRate_pow (d : Axis) (t : ℝ) (k : ℕ) :
    d.atRate t ^ k = d.atRate (k*t) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    cases d <;> rfl
  | succ k ih => rw [pow_succ,ih,atRate_mul,Nat.cast_succ,add_mul,one_mul]

def truncation {R : Type} [CommRing R] (n t X : R) :=
  6*(X^5-1) - 6*n*t - 3*n*(n-1)*t^2 - n*(n-1)*(n-2)*t^3

private theorem by_singles (d : Axis) (p : Plane)
    (h : ∀ g k, k < 4 → ∀ m a, d.moment g k (p*single m a) = 0) : d.kills p := by
  intro g k hk r
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp [Axis.moment, observe]
  | add x y ih jh => rw [mul_add, Axis.moment_add, ih, jh, zero_add]
  | single m a => exact h g k hk m a

private theorem moment_plain (d : Axis) (g : ℝ → ℝ) (k : ℕ)
    (m : ℝ × ℝ) (a : ℝ) :
    d.moment g k (single m a) = a*((d.coord m)^k * g (d.other m)) :=
  observe_single _ _ _

private theorem moment2 (d : Axis) (g : ℝ → ℝ) (k : ℕ) (r : Plane) :
    d.moment g k (2*r) = 2*d.moment g k r := by
  have he : scalar 2 = 2 := by rw [scalar, map_ofNat]
  simpa only [he] using d.moment_scale g k 2 r

private theorem moment3 (d : Axis) (g : ℝ → ℝ) (k : ℕ) (r : Plane) :
    d.moment g k (3*r) = 3*d.moment g k r := by
  have he : scalar 3 = 3 := by rw [scalar, map_ofNat]
  simpa only [he] using d.moment_scale g k 3 r

private theorem moment4 (d : Axis) (g : ℝ → ℝ) (k : ℕ) (r : Plane) :
    d.moment g k (4*r) = 4*d.moment g k r := by
  have he : scalar 4 = 4 := by rw [scalar, map_ofNat]
  simpa only [he] using d.moment_scale g k 4 r

private theorem moment6 (d : Axis) (g : ℝ → ℝ) (k : ℕ) (r : Plane) :
    d.moment g k (6*r) = 6*d.moment g k r := by
  have he : scalar 6 = 6 := by rw [scalar, map_ofNat]
  simpa only [he] using d.moment_scale g k 6 r

theorem Axis.gap_kills (d : Axis) : d.kills ((d.atRate 5 - 1)^4) := by
  apply by_singles
  intro g k hk m a
  rw [show (d.atRate 5 - 1)^4 = d.atRate 5 ^ 4 - 4*d.atRate 5 ^ 3 +
    6*d.atRate 5 ^ 2 - 4*d.atRate 5 + 1 by ring]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  simp only [sub_mul, add_mul, mul_assoc, one_mul, atRate_pow, moment_add, moment_sub,
    moment4, moment6, single_moment, moment_plain]
  rcases this with rfl|rfl|rfl|rfl <;> push_cast <;> ring

theorem Axis.truncation_kills (d : Axis) (n : ℝ) :
    d.kills (truncation (scalar n) (d.atRate 5 - 1) (d.atRate n)) := by
  apply by_singles
  intro g k hk m a
  have hh (t : Plane) : truncation (scalar n) (t-1) (d.atRate n) =
      6*(d.atRate n ^ 5 - 1) - 6*scalar n*(t-1)
        - 3*scalar n*(scalar n-1)*(t^2-2*t+1)
        - scalar n*(scalar n-1)*(scalar n-2)*(t^3-3*t^2+3*t-1) := by
    unfold truncation
    ring
  rw [hh]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  simp only [sub_mul, add_mul, mul_assoc, one_mul, atRate_pow, moment_add, moment_sub,
    moment2, moment3, moment6, moment_scale, single_moment, moment_plain]
  rcases this with rfl|rfl|rfl|rfl <;> push_cast <;> ring

def Divisible {R : Type} [CommRing R] (t h : R) (k : ℕ) (p : R) :=
  ∃ a b : R, 6*p = t^k*a + h*b

theorem Axis.moment_zero {d : Axis} {n : ℝ} {p : Plane}
    (hp : Divisible (d.atRate 5 - 1) (truncation (scalar n) (d.atRate 5 - 1) (d.atRate n)) 4 p)
    (g : ℝ → ℝ) {k : ℕ} (hk : k < 4) : d.moment g k p = 0 := by
  obtain ⟨a,b,he⟩ := hp
  have he' := congrArg (d.moment g k) he
  rw [moment_add, d.gap_kills g k hk a, d.truncation_kills n g k hk b, moment6] at he'
  linarith

end
end RefinedBMV.Phase7H.Newton.Code
