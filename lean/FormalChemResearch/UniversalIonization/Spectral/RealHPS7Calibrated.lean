module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7WaveSound
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSMain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open AtomicIonization.RealHamiltonian

noncomputable section

namespace HPS7Calibration

set_option maxHeartbeats 4000000

abbrev k : ℝ := 189667/200000
abbrev a : ℝ := 184147/80000
abbrev b : ℝ := 89/60
abbrev c : ℝ := 4809/8000
abbrev g : ℝ := 5/2

/-- The scalar conditions on the final coefficient, kinetic bound and auxiliary constant. -/
def Valid (B K d : ℝ) : Prop :=
  4 ≤ B ∧ 0 < K ∧ 0 < d ∧ K^3*k^2 ≤ d^3 ∧
  3*g ≤ 2*k*B ∧ 3*g^2+g^3/4 ≤ (k*B)^2 ∧
  b*c*(1+g/4) ≤ d*(g-a*c^2) ∧ d+a*c^2+1/c < k*B

theorem square {y n B K d : ℝ} (hy : 2 ≤ y) (hn : 0 < n)
    (h : Valid B K d) (hm : y^3+k*B*y ≤ k*n^3) :
    K*(y^2+g) ≤ d*n^2 := by
  obtain ⟨hB,hK,hd,hdk,hg,hb,_,_⟩ := h
  have hy2 : 4 ≤ y^2 := by nlinarith
  have hk : 0 < k := by norm_num [k]
  have h₁ := mul_le_mul_of_nonneg_right hg (sq_nonneg (y^2))
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg y)
  have h₃ := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ g^3/4 by norm_num [g])
  have h₄ := pow_le_pow_left₀ (by positivity) hm 2
  have hh : (y^2+g)^3 ≤ k^2*(n^2)^3 := by linear_combination h₁ + h₂ + h₃ + h₄
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K^3)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdk (by positivity))

theorem absorb {y B K d : ℝ} (hy : 2 ≤ y) (h : Valid B K d) :
    (1+a*(c/y)^2)*(y^3+d*y^3/(y^2+g))+(1+b*(c/y)^2)/(c/y) <
    y^3+k*B*y := by
  have hp : 0 < y := by linarith
  have hc : 0 < c := by norm_num [c]
  have hg : 0 < g := by norm_num [g]
  have ha : 0 < b*c*g/4 := by norm_num [b,c,g]
  obtain ⟨_,_,_,_,_,_,hd,hB⟩ := h
  have hs := mul_le_mul_of_nonneg_right hd (sq_nonneg y)
  have ht := mul_le_mul_of_nonneg_left (show 4 ≤ y^2 by nlinarith) ha.le
  apply lt_of_le_of_lt _ (add_lt_add_right (mul_lt_mul_of_pos_right hB hp) (y^3))
  apply le_of_mul_le_mul_right _ (show 0 < (y^2+g)*y by positivity)
  have equality : ((1+a*(c/y)^2)*(y^3+d*y^3/(y^2+g))+(1+b*(c/y)^2)/(c/y))*((y^2+g)*y) =
      (y^3+(d+a*c^2+1/c)*y)*((y^2+g)*y) + b*c*(y^2+g)-d*(g-a*c^2)*y^2 := by
    field_simp
    ring
  rw [equality]
  linarith only [hs,ht]

def Input (Z : ℝ) (N : ℕ) (K : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1/3 → k*N ≤
    (1+a*r^2)*(Z + K*Z*(N:ℝ)^(-(2:ℝ)/3))+(1+b*r^2)/r

/-- For a proposed violation, Lieb forces the cube root of Z to be at least two.
The sole remaining input is the large-particle mean-field inequality. -/
theorem physical {Z N : ℕ} {B K d : ℝ} (hz : 1 ≤ Z) (he : HasEigenLeThreshold Z N)
    (h : Valid B K d) (large : 9 ≤ N → Z < N → 200000/189667*(Z:ℝ)+B*(Z:ℝ)^((1:ℝ)/3) ≤ N → Input Z N K) :
    (N:ℝ) < 200000/189667*Z+B*(Z:ℝ)^((1:ℝ)/3) := by
  have hk : 0 < k := by norm_num [k]
  have hp : (1:ℝ) ≤ Z := by exact_mod_cast hz
  have hL : (N:ℝ) ≤ 2*Z := by
    have h1 : N ≤ 2*Z := by
      by_contra! hn
      exact (real_lieb_bound Z N hz (by exact_mod_cast (show 2*Z+1 ≤ N by omega))).2 he
    exact_mod_cast h1
  let y := (Z:ℝ)^((1:ℝ)/3)
  have hy : 1 ≤ y := Real.one_le_rpow hp (by norm_num)
  have hy0 : 0 < y := by linarith
  have hy3 : y^3 = Z := by
    unfold y
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)]
    norm_num
  change (N:ℝ) < 200000/189667*Z+B*y
  by_contra! hN
  have hB := mul_le_mul_of_nonneg_right h.1 hy0.le
  have hzn : Z < N := by exact_mod_cast (show (Z:ℝ) < N by linarith only [hp,hy,hN,hB])
  have hy2 : 2 ≤ y := by
    by_contra! hm
    have hh := mul_le_mul_of_nonneg_right (show y^2 ≤ 4 by nlinarith) hy0.le
    linarith only [hp,hL,hN,hB,hh,hy3]
  have hn9 : 9 ≤ N := by
    exact_mod_cast (show (9:ℝ) ≤ N by linarith only [hp,hy2,hB,hN])
  have hnp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  let n := (N:ℝ)^((1:ℝ)/3)
  have hn : 0 < n := Real.rpow_pos_of_pos hnp _
  have hn3 : n^3 = (N:ℝ) := by
    unfold n
    rw [← Real.rpow_mul_natCast hnp.le]
    norm_num
  have hne : (N:ℝ)^(-(2:ℝ)/3) = 1/n^2 := by
    rw [neg_div, Real.rpow_neg hnp.le, one_div]
    congr 1
    unfold n
    rw [← Real.rpow_mul_natCast hnp.le]
    norm_num
  have hm : y^3+k*B*y ≤ k*n^3 := by
    rw [hy3, hn3]
    unfold k
    linarith only [hN]
  have hs := square hy2 hn h hm
  have hc : 0 < c := by norm_num [c]
  have hg : 0 < g := by norm_num [g]
  have hu := large hn9 hzn hN (c/y) (by positivity) ((div_le_iff₀ hy0).mpr
    (by unfold c; linarith only [hy2]))
  rw [hne, ← hy3, ← hn3] at hu
  have hv : K*y^3*(1/n^2) ≤ d*y^3/(y^2+g) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hy0.le 3)]
  have ha : 0 < a := by norm_num [a]
  exact hm.not_gt (lt_of_le_of_lt (hu.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hv _) (by positivity)) _)) (absorb hy2 h))

end HPS7Calibration

end

open HPS7Calibration in
/-- The calibrated mean-field bound for every positive nuclear charge. -/
theorem real_fermion_ionization_s445_v2 (Z N : ℕ) (hZ : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
    (N : ℝ) < (200000 : ℝ) / 189667 * Z + (6285333 : ℝ) / 1000000 * (Z : ℝ) ^ ((1 : ℝ) / 3) := by
  apply physical (K := 448753/125000) (d := 346528165/100000000) hZ he
    (by norm_num [Valid,k,a,b,c,g])
  intro hn hZn _ r hr hr'
  obtain ⟨F,m,hd,hkin⟩ := real_hps_kinetic_witness Z N hZ hn hZn he
  have hm := real_hps_meanfield (by omega) F m hd r hr hr'
  exact ((mul_le_mul_of_nonneg_right beta3D_s445_v2_ge_toReal (Nat.cast_nonneg N)).trans hm).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hkin.le (by positivity)) _)

/-- At and above the bound the removal threshold equals the ground energy. -/
theorem real_ionization_s445_nonbinding_v2 (Z N : ℕ) (hZ : 1 ≤ Z)
    (hN : (200000 : ℝ) / 189667 * Z + (6285333 : ℝ) / 1000000 * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N) :
    E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N := by
  have hno : ¬ HasEigenLeThreshold Z N :=
    fun he => hN.not_gt (real_fermion_ionization_s445_v2 Z N hZ he)
  have hz : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hroot := Real.one_le_rpow hz (by norm_num : (0 : ℝ) ≤ 1/3)
  have hn : 2 ≤ N := by
    exact_mod_cast (show (2 : ℝ) ≤ N by linarith only [hz, hroot, hN])
  exact ⟨energy_eq_threshold_of_not_hasEigen hZ hn hno, hno⟩

end AtomicIonization.Unconditional
