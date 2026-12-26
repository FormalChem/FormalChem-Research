module

public import FormalChemResearch.RefinedBMV.Certificates.Enclosure
public import FormalChemResearch.RefinedBMV.Certificates.Orders

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open PowerSeries Clearing
noncomputable section

def height (m : ℕ) := m/5-(if m%5=0 then 0 else 5)

def enclosure (a : ℝ) (m : ℕ) (u : Bool) :=
  (a^5)^height m * horner (a^5-1) (bracket (m%5) u)

theorem enclosure_bound {a : ℝ} (ha : 1 ≤ a) {n : ℕ} (hn : 25 ≤ n) (k : ℕ) :
    enclosure a (n*k) false ≤ denominator*(a^n)^k ∧
    denominator*(a^n)^k ≤ enclosure a (n*k) true := by
  cases k with
  | zero => simp [enclosure,height,bracket,coefficients,horner]
  | succ k =>
    rw [← pow_mul]
    exact enclose ha _ (by rw [Nat.mul_succ]; omega)

theorem enclosure_nonneg {a : ℝ} (ha : 1 ≤ a) (m : ℕ) (u : Bool) : 0 ≤ enclosure a m u :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_pow₀ ha)) _)
    (horner_nonneg (sub_nonneg.mpr (one_le_pow₀ ha)) _)

def envelope {R : Type} [CommRing R] (a b c d : R) (upper : Bool) :=
  if upper then b*d else a*c

theorem mixed {a b c d u v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hu : a ≤ u ∧ u ≤ b)
    (hv : c ≤ v ∧ v ≤ d) :
    envelope a b c d false ≤ u*v ∧ u*v ≤ envelope a b c d true := by
  simp only [envelope,Bool.false_eq_true,↓reduceIte]
  constructor
  · exact mul_le_mul hu.1 hv.1 hc (ha.trans hu.1)
  · exact mul_le_mul hu.2 hv.2 (hc.trans hv.1) (ha.trans (hu.1.trans hu.2))

def compareWeight (n : ℕ) (r z : ℝ) (u : ℕ) (upper : Bool) :=
  let i := u/100
  let j := u/10%10
  let k := u%10
  let a := enclosure r (n*(j+k))
  let b := enclosure z (n*k)
  (denominator:ℝ)^2 * coeff n (poles (r^5) (z^5) i j k) -
    ((n+4).choose 4:ℝ) * envelope (a false) (a true) (b false) (b true) upper

theorem compare_bound {n : ℕ} (hn : 25 ≤ n) {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z)
    (u : ℕ) (c : ℤ) :
    c * compareWeight n r z u (decide (0 ≤ c)) ≤
      (denominator:ℝ)^2 * (c * unscaled n r z u) := by
  have he := mixed (enclosure_nonneg hr _ false) (enclosure_nonneg hz _ false)
    (enclosure_bound hr hn (u/10%10+u%10)) (enclosure_bound hz hn (u%10))
  have hp : 0 ≤ ((n+4).choose 4 : ℝ) := by positivity
  unfold compareWeight unscaled
  by_cases h : 0 ≤ c
  · rw [decide_eq_true h]
    have h' : (0:ℝ) ≤ c := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left he.2 (mul_nonneg h' hp)]
  · rw [decide_eq_false h]
    have h' : (0:ℝ) ≤ -c := by exact_mod_cast neg_nonneg.mpr (le_of_not_ge h)
    linarith only [mul_le_mul_of_nonneg_left he.1 (mul_nonneg h' hp)]

end
end FormalChemResearch.RefinedBMV.Radix
