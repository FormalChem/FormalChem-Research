import Conjectures.RefinedBMV.Phase6QmALT.Spectral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT
open scoped Matrix ComplexOrder MatrixOrder
open Matrix
noncomputable section
variable {d m : ℕ}

def comm (D B : Mat d) := D * B - B * D

def Q_m (m : ℕ) (D B : Mat d) : ℝ :=
  (m : ℝ) / 2 * ∑ k ∈ Finset.Ico 1 m,
    (-(comm D (B ^ k) * comm D (B ^ (m - k)))).trace.re

lemma Qm_inBasis (m : ℕ) (U : Uni d) (D B : Mat d) :
    Q_m m D B = Q_m m (inBasis U D) (inBasis U B) := by
  unfold Q_m comm
  refine congrArg (fun t : ℝ => (m : ℝ) / 2 * t) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← trace_inBasis U]
  simp only [map_neg, map_mul, map_sub, map_pow]

lemma comm_diagonal_pow (X : Mat d) (b : Fin d → ℝ) (k : ℕ) (i j : Fin d) :
    comm X (diagonal (fun a => (b a : ℂ)) ^ k) i j =
      X i j * (((b j ^ k - b i ^ k : ℝ)) : ℂ) := by
  rw [comm, diagonal_pow, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.pow_apply, Pi.pow_apply]
  push_cast
  ring

lemma comm_trace_diagonal {X : Mat d} (hX : X.IsHermitian) (b : Fin d → ℝ) (k l : ℕ) :
    (-(comm X (diagonal (fun i => (b i : ℂ)) ^ k) *
      comm X (diagonal (fun i => (b i : ℂ)) ^ l))).trace.re =
    ∑ i, ∑ j, ‖X i j‖ ^ 2 * (b i ^ k - b j ^ k) * (b i ^ l - b j ^ l) := by
  rw [trace_neg, trace, ← Finset.sum_neg_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comm_diagonal_pow, comm_diagonal_pow, ← hX.apply j i, RCLike.star_def]
  have aux (z : ℂ) (a c e : ℝ) :
      (-(z * ((c - a : ℝ) : ℂ) * (starRingEnd ℂ z * (e : ℂ)))).re =
        ‖z‖ ^ 2 * (a - c) * e := by
    rw [show -(z * ((c - a : ℝ) : ℂ) * (starRingEnd ℂ z * (e : ℂ))) =
      z * starRingEnd ℂ z * ((a - c : ℝ) : ℂ) * (e : ℂ) by push_cast; ring,
      Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  exact aux _ _ _ _

theorem Qm_eigenbasis (m : ℕ) {D B : Mat d} (hD : D.IsHermitian)
    (U : Uni d) (b : Fin d → ℝ) (h : B = spectralSum U (fun i => (b i : ℂ))) :
    Q_m m D B = (m : ℝ) / 2 * ∑ k ∈ Finset.Ico 1 m,
      ∑ i, ∑ j, ‖inBasis U D i j‖ ^ 2 * (b i ^ k - b j ^ k) *
        (b i ^ (m - k) - b j ^ (m - k)) := by
  rw [Qm_inBasis m U, h, inBasis_spectralSum, Q_m]
  refine congrArg (fun t : ℝ => (m : ℝ) / 2 * t) ?_
  exact Finset.sum_congr rfl fun _ _ => comm_trace_diagonal (inBasis_hermitian U hD) b _ _

private lemma diff_mul_nonneg {x y : ℝ} {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    0 ≤ (f x - f y) * (g x - g y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))

private lemma powers_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k l : ℕ) :
    0 ≤ (x ^ k - y ^ k) * (x ^ l - y ^ l) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h k))
      (sub_nonpos.mpr (pow_le_pow_left₀ hx h l))
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h k))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy h l))

lemma powers_parity {x y : ℝ} {k : ℕ} (hk : k ≤ m)
    (h : Even m ∨ (0 ≤ x ∧ 0 ≤ y)) :
    0 ≤ (x ^ k - y ^ k) * (x ^ (m - k) - y ^ (m - k)) := by
  rcases h with he | ⟨hx, hy⟩
  · have ht : Even (m - k) ↔ Even k := by simp only [Nat.even_sub hk, he, true_iff]
    by_cases h' : Even k
    · simpa only [h'.pow_abs, (ht.mpr h').pow_abs] using
        powers_nonneg (abs_nonneg x) (abs_nonneg y) k (m - k)
    · exact diff_mul_nonneg (Nat.not_even_iff_odd.mp h').strictMono_pow.monotone
        (Nat.not_even_iff_odd.mp (mt ht.mp h')).strictMono_pow.monotone
  · exact powers_nonneg hx hy _ _

private lemma term_nonneg {B : Mat d} (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef)
    (X : Mat d) (k : ℕ) (hk : k ∈ Finset.Ico 1 m) (i j : Fin d) :
    0 ≤ ‖X i j‖ ^ 2 * (hB.eigenvalues i ^ k - hB.eigenvalues j ^ k) *
      (hB.eigenvalues i ^ (m - k) - hB.eigenvalues j ^ (m - k)) := by
  rw [mul_assoc]
  exact mul_nonneg (sq_nonneg _) (powers_parity (Finset.mem_Ico.mp hk).2.le
    (h.imp_right fun hb => ⟨hb.eigenvalues_nonneg _, hb.eigenvalues_nonneg _⟩))

theorem Qm_nonneg (m : ℕ) {D B : Mat d} (hD : D.IsHermitian) (hB : B.IsHermitian)
    (h : Even m ∨ B.PosSemidef) : 0 ≤ Q_m m D B := by
  rw [Qm_eigenbasis m hD _ _ (decompose hB).symm]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => term_nonneg hB h _ k hk i j)

theorem Qm_eq_zero_iff (hm : 2 ≤ m) {D B : Mat d} (hD : D.IsHermitian)
    (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef) :
    Q_m m D B = 0 ↔ ∀ i j, inBasis hB.eigenvectorUnitary D i j ≠ 0 →
      hB.eigenvalues i = hB.eigenvalues j := by
  let X := inBasis hB.eigenvectorUnitary D
  have ht := term_nonneg hB h X
  have hp : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  rw [Qm_eigenbasis m hD _ _ (decompose hB).symm, mul_eq_zero, or_iff_right hp.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun k hk => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ht k hk i j)]
  constructor
  · intro hz i j hij
    have hk : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, hm⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => ht 1 hk a b)).mp (hz 1 hk) i (Finset.mem_univ i)
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      ht 1 hk i b)).mp hi j (Finset.mem_univ j)
    rw [pow_one, pow_one, mul_assoc, mul_eq_zero,
      or_iff_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hij)), mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at he
    rcases he with he | he
    · exact he
    rcases h with heven | hb
    · have ho : Odd (m - 1) := Nat.not_even_iff_odd.mp (by
        simp [Nat.even_sub (show 1 ≤ m by omega), heven])
      exact ho.pow_injective he
    · exact (pow_left_inj₀ (hb.eigenvalues_nonneg i) (hb.eigenvalues_nonneg j)
        (by omega : m - 1 ≠ 0)).mp he
  · intro hz k _
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hx : inBasis hB.eigenvectorUnitary D i j = 0
    · simp [X, hx]
    · simp [hz i j hx]

lemma commute_iff_eigenbasis {D B : Mat d} (U : Uni d) (b : Fin d → ℝ)
    (h : B = spectralSum U (fun i => (b i : ℂ))) :
    Commute D B ↔ ∀ i j, inBasis U D i j ≠ 0 → b i = b j := by
  have he : Commute D B ↔ inBasis U (D * B - B * D) = 0 := by
    rw [← map_zero (inBasis U), (inBasis_inj U).eq_iff, sub_eq_zero]
    rfl
  rw [he, map_sub, map_mul, map_mul, h, inBasis_spectralSum]
  have entry (i j : Fin d) :
      (inBasis U D * diagonal (fun i => (b i : ℂ)) -
        diagonal (fun i => (b i : ℂ)) * inBasis U D) i j =
        inBasis U D i j * ((b j - b i : ℝ) : ℂ) := by
    simpa only [pow_one, comm] using comm_diagonal_pow (inBasis U D) b 1 i j
  constructor
  · intro hz i j hij
    have hij' := entry i j
    rw [hz, Matrix.zero_apply, eq_comm, mul_eq_zero, or_iff_right hij,
      Complex.ofReal_eq_zero, sub_eq_zero] at hij'
    exact hij'.symm
  · intro hz
    ext i j
    rw [entry]
    by_cases hij : inBasis U D i j = 0
    · simp [hij]
    · simp [hz i j hij]

theorem Qm_eq_zero_iff_commute (hm : 2 ≤ m) {D B : Mat d} (hD : D.IsHermitian)
    (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef) :
    Q_m m D B = 0 ↔ Commute D B :=
  (Qm_eq_zero_iff hm hD hB h).trans (commute_iff_eigenbasis _ _ (decompose hB).symm).symm

theorem Qm_pos_iff (hm : 2 ≤ m) {D B : Mat d} (hD : D.IsHermitian)
    (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef) :
    0 < Q_m m D B ↔ ¬ Commute D B := by
  rw [← Qm_eq_zero_iff_commute hm hD hB h]
  exact (Qm_nonneg m hD hB h).lt_iff_ne.trans ne_comm

end
end RefinedBMV.Phase6QmALT
