module

public import FormalChemResearch.RefinedBMV.Charts.Divided
public import FormalChemResearch.RefinedBMV.SpectralReduction

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Clearing
open PowerSeries
noncomputable section

def cleared {R : Type} [CommRing R] (N b c x y : R) (u : ℕ) : R :=
  let i := u/100
  let j := u/10%10
  let k := u%10
  divided N b c (x^5) (y^5) 4 0 i j k -
    endpoint N b c 0 4 * (x^(j+k)*y^k)

def factor (n : ℕ) (a b c : ℝ) := a^n / (24*discr b c^4*((n+4).choose 4:ℝ))

theorem factor_pos {a b c : ℝ} (ha : 0 < a) (hb : 1 < b) (hc : 1 < c) (n : ℕ) :
    0 < factor n a b c := by
  have h₁ : 0 < b*c-1 := by nlinarith
  have h₂ : 0 < b*c-b := by nlinarith
  have h₃ : 0 < b-1 := by linarith
  have h₄ : 0 < (n+4).choose 4 := Nat.choose_pos (by omega)
  unfold factor discr
  positivity

theorem scale_geom (a x : ℝ) : rescale a (geom x) = geom (a*x) := by
  ext n
  simp [coeff_rescale,geom,mul_pow]

theorem scale_poles (a : Fin 3 → ℝ) (b c : ℝ) (h₁ : a 1 = a 0*b) (h₂ : a 2 = a 0*(b*c))
    (n u : ℕ) :
    coeff n (mon (geom ∘ a) u) =
      a 0 ^ n * coeff n (poles b c (u/100) (u/10%10) (u%10)) := by
  rw [← coeff_rescale]
  simp only [poles,map_mul,map_pow,scale_geom,mul_one,mon,Function.comp_apply,h₁,h₂]

theorem scale_root {a : Fin 3 → ℝ} {r s : ℝ} (ha : 0 ≤ a 0) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : a 1 = a 0*r^5) (h₂ : a 2 = a 0*(r^5*s^5))
    (n u : ℕ) (hd : u/100+u/10%10+u%10=5) :
    (mon a u)^((n:ℝ)/5) = a 0^n * ((r^n)^(u/10%10+u%10)*(s^n)^(u%10)) := by
  have e : mon a u = (a 0 * (r^(u/10%10+u%10)*s^(u%10)))^5 := by
    unfold mon
    rw [h₁,h₂,mul_pow,mul_pow,pow_add r,mul_pow (a 0) _ 5,
      show (a 0)^5 = a 0^(u/100)*a 0^(u/10%10)*a 0^(u%10) by rw [← pow_add,← pow_add,hd]]
    simp only [mul_pow,← pow_mul]
    ring
  rw [e,← Real.rpow_natCast_mul (by positivity) (5:ℕ),
    show (↑(5:ℕ):ℝ)*(n/5:ℝ) = n by norm_num; ring,Real.rpow_natCast,mul_pow,mul_pow]
  simp only [← pow_mul,mul_comm n]

theorem scaled_weight {a : Fin 3 → ℝ} {r s : ℝ} (ha : 0 < a 0) (hr : 1 < r) (hs : 1 < s)
    (h₁ : a 1 = a 0*r^5) (h₂ : a 2 = a 0*(r^5*s^5))
    (n u : ℕ) (hu : realised u) (hd : u/100+u/10%10+u%10=5) :
    quinticWeight a n u = factor n (a 0) (r^5) (s^5) *
      cleared (n:ℝ) (r^5) (s^5) (r^n) (s^n) u := by
  have hb := one_lt_pow₀ hr (by decide : (5:ℕ) ≠ 0)
  have hc := one_lt_pow₀ hs (by decide : (5:ℕ) ≠ 0)
  have hp : 0 < discr (r^5) (s^5) := by
    unfold discr
    exact mul_pos (mul_pos (by linarith) (by nlinarith)) (by nlinarith)
  have hn : (0:ℝ) < (n+4).choose 4 := by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n+4)
  rw [quinticWeight,ite_eq_left hu,scale_root ha.le (by linarith) (by linarith) h₁ h₂ n u hd,
    scale_poles a _ _ h₁ h₂,cleared]
  rw [pow_right_comm r n 5,pow_right_comm s n 5,divided_value _ _ _ _ _ _ _ _ (by decide) hd,
    endpoint_value _ _ _ _ _ (by decide),Nat.add_zero,factor]
  field_simp [hp.ne',hn.ne']
  ring_nf

end
end FormalChemResearch.RefinedBMV.Clearing
