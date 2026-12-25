module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7MomentLimit

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open RealHamiltonian HPS7Calibration
noncomputable section

namespace HPS7Virial

set_option maxHeartbeats 1800000

abbrev remainder : ℝ := 1084899/200000
abbrev multiplier : ℝ := 1 - ballC/k

private theorem root_bound {Z N : ℕ} (hZ : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
    root N ≤ 13/10 * root Z := by
  have hL : N ≤ 2*Z := by
    by_contra! hn
    exact (real_lieb_bound Z N hZ (by exact_mod_cast (show 2*Z+1 ≤ N by omega))).2 he
  have hn : 0 ≤ root N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz := root_pos hZ
  apply (pow_le_pow_iff_left₀ hn (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow, root_cube, root_cube]
  linarith only [show (N : ℝ) ≤ 2*Z by exact_mod_cast hL, Nat.cast_nonneg (α := ℝ) Z]

/-- The excess over the leading term pays for both smearing losses. -/
theorem uniform_q {Z N : ℕ} (hZ : 1 ≤ Z) (he : HasEigenLeThreshold Z N)
    (hn : 200000/189667*(Z : ℝ) + remainder*root Z ≤ N) :
    ballC/k*Z ≤ q true N (root N) := by
  have h := root_bound hZ he
  have hp := root_pos hZ
  simp only [q,ite_true,ballC,ballE,k]
  unfold remainder at hn
  linarith only [h,hn,hp]

theorem improved_input {Z N : ℕ} (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (he : HasEigenLeThreshold Z N)
    (hn : 200000/189667*(Z : ℝ) + remainder*root Z ≤ N) :
    Input Z N (5959187130097454009/2171499000336000000) := by
  have hz : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hl : 1 ≤ 2*multiplier := by norm_num [multiplier,ballC,k]
  have hmul : 0 < multiplier := by linarith
  have hd : 2*(multiplier*Z)-Z+ballC/k*Z = multiplier*Z := by unfold multiplier; ring
  have hb := physical_input true hZ hN he (l := multiplier*Z) (by
    rw [← mul_assoc]; exact le_mul_of_one_le_left hz.le hl) (uniform_q hZ he hn)
    (by rw [hd]; positivity)
  have hi : (N : ℝ)^(-(2 : ℝ)/3) = 1 / root N^2 := by
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg N),one_div]
    congr 1
    rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  have hc : cost*multiplier = 5959187130097454009/2171499000336000000 := by
    norm_num [cost,fill,multiplier,ballC,k]
  intro r hr hr'
  have ht := hb r hr hr'
  rw [rhs,hd, sq (multiplier*Z), ← mul_assoc cost, mul_div_cancel_right₀ _ (by positivity),
    ← mul_assoc cost, hc] at ht
  rw [hi, ← mul_div_assoc, mul_one]
  exact ht

end HPS7Virial

end

open HPS7Virial in
/-- The uniform-ball virial bound for all positive integer nuclear charges. -/
theorem real_fermion_ionization_s445_virial (Z N : ℕ) (hZ : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
    (N : ℝ) < (200000 : ℝ) / 189667 * Z + (1084899 : ℝ) / 200000 * (Z : ℝ) ^ ((1 : ℝ) / 3) := by
  apply physical (K := 5959187130097454009/2171499000336000000)
    (d := 264891838/100000000) hZ he (by norm_num [Valid,k,a,b,c,g])
  intro hn _ hlarge
  exact improved_input hZ (by omega) he hlarge

end AtomicIonization.Unconditional
