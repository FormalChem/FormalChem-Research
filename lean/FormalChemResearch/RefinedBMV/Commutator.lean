module

public import FormalChemResearch.RefinedBMV.Words

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped ComplexOrder ComplexConjugate
noncomputable section
variable {d m : ℕ} {B D : Mat d}

def bracket (D B : Mat d) := D*B-B*D

def Q_m (m : ℕ) (D B : Mat d) : ℝ :=
  (m:ℝ)/2 * ∑ k ∈ Finset.Ico 1 m,
    ((bracket D (B^k))ᴴ * bracket D (B^(m-k))).trace.re

def basisChange (U : unitary (Mat d)) := Unitary.conjStarAlgAut ℂ (Mat d) (star U)

theorem trace_change (U : unitary (Mat d)) (M : Mat d) :
    (basisChange U M).trace = M.trace := by
  rw [basisChange,Unitary.conjStarAlgAut_star_apply,trace_mul_cycle,
    show (U : Mat d) * star (U : Mat d) = 1 from Unitary.coe_mul_star_self U,one_mul]

theorem Qm_change (U : unitary (Mat d)) (m : ℕ) (D B : Mat d) :
    Q_m m (basisChange U D) (basisChange U B) = Q_m m D B := by
  unfold Q_m bracket
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← trace_change U]
  simp only [← star_eq_conjTranspose,map_mul,map_sub,map_pow,map_star]

def qTerm (X : Mat d) (b : Fin d → ℝ) (m k : ℕ) (i j : Fin d) : ℝ :=
  ‖X i j‖^2 * ((b j^k-b i^k)*(b j^(m-k)-b i^(m-k)))

private theorem diagonal_entry (X : Mat d) (b : Fin d → ℝ) (k : ℕ) (i j : Fin d) :
    bracket X (diagonal (fun i => (b i:ℂ)) ^ k) i j =
      X i j * ((b j^k - b i^k:ℝ):ℂ) := by
  rw [bracket,diagonal_pow,Matrix.sub_apply,mul_diagonal,diagonal_mul]
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem Qm_eigenbasis (D : Mat d) (h : B.IsHermitian) (m : ℕ) :
    Q_m m D B = (m:ℝ)/2 * ∑ k ∈ Finset.Ico 1 m, ∑ i, ∑ j,
      qTerm (basisChange h.eigenvectorUnitary D) h.eigenvalues m k i j := by
  rw [← Qm_change h.eigenvectorUnitary,show basisChange h.eigenvectorUnitary B =
      diagonal (fun i => (h.eigenvalues i:ℂ)) from h.conjStarAlgAut_star_eigenvectorUnitary]
  unfold Q_m
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace,Complex.re_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,diagonal_entry,diagonal_entry,map_mul,
    Complex.conj_ofReal,mul_mul_mul_comm, mul_comm (conj _),Complex.mul_conj,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

private theorem powers_ordered {a b : ℝ} {k : ℕ}
    (h : Even m ∨ (0 ≤ a ∧ 0 ≤ b)) (hk : k ≤ m) :
    0 ≤ (a^k-b^k)*(a^(m-k)-b^(m-k)) := by
  have pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 ≤ (a^k-b^k)*(a^(m-k)-b^(m-k)) := by
    rcases le_total a b with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha e _))
        (sub_nonpos.mpr (pow_le_pow_left₀ ha e _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb e _))
        (sub_nonneg.mpr (pow_le_pow_left₀ hb e _))
  rcases h with h|h
  · rcases Nat.even_or_odd k with e|e
    · have f : Even (m-k) := by rw [Nat.even_sub hk]; simp [h,e]
      simpa only [e.pow_abs,f.pow_abs] using pos (abs_nonneg a) (abs_nonneg b)
    · have f : Odd (m-k) := by rw [← Nat.not_even_iff_odd,Nat.even_sub hk]; simp [h,e]
      rcases le_total a b with l|l
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (e.strictMono_pow.monotone l))
          (sub_nonpos.mpr (f.strictMono_pow.monotone l))
      · exact mul_nonneg (sub_nonneg.mpr (e.strictMono_pow.monotone l))
          (sub_nonneg.mpr (f.strictMono_pow.monotone l))
  · exact pos h.1 h.2

theorem qTerm_nonneg (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef) (X : Mat d)
    (k : ℕ) (hk : k ∈ Finset.Ico 1 m) (i j : Fin d) :
    0 ≤ qTerm X hB.eigenvalues m k i j :=
  mul_nonneg (sq_nonneg _) (powers_ordered
    (h.imp_right fun e => ⟨e.eigenvalues_nonneg j,e.eigenvalues_nonneg i⟩)
    (Finset.mem_Ico.mp hk).2.le)

theorem Qm_nonneg (D : Mat d) (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef) :
    0 ≤ Q_m m D B := by
  rw [Qm_eigenbasis D hB]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => qTerm_nonneg hB h _ k hk i j)

theorem Qm_eq_zero_iff_commute (D : Mat d) (hm : 2 ≤ m) (hB : B.IsHermitian)
    (h : Even m ∨ B.PosSemidef) : Q_m m D B = 0 ↔ Commute D B := by
  constructor
  · intro hz
    let U := hB.eigenvectorUnitary
    let X := basisChange U D
    let b := hB.eigenvalues
    have hn := qTerm_nonneg hB h X
    rw [Qm_eigenbasis D hB] at hz
    have hp : 0 < (m:ℝ)/2 := by positivity
    have hs := (mul_eq_zero.mp hz).resolve_left hp.ne'
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn k hk i j)).mp hs
      1 (Finset.mem_Ico.mpr ⟨le_rfl,hm⟩)
    have hk : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl,hm⟩
    apply (basisChange U).injective
    rw [map_mul,map_mul,show (basisChange U).toRingEquiv B = diagonal (fun i => (b i:ℂ)) from
      hB.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      hn 1 hk i j)).mp e i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn 1 hk i j).mp hi j (Finset.mem_univ _)
    rw [mul_diagonal,diagonal_mul]
    change X i j * (b j:ℂ) = (b i:ℂ) * X i j
    by_cases he : X i j = 0
    · simp [he]
    have hnz : ‖X i j‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr he)
    have hpw : b j = b i := by
      unfold qTerm at hij
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left hnz) with heq|heq
      · simpa using sub_eq_zero.mp heq
      have hpow := sub_eq_zero.mp heq
      rcases h with hm'|hb
      · have odd : Odd (m-1) := by rw [← Nat.not_even_iff_odd,Nat.even_sub (by omega)]; simp [hm']
        exact odd.strictMono_pow.injective hpow
      · exact (pow_left_inj₀ (hb.eigenvalues_nonneg j) (hb.eigenvalues_nonneg i)
          (by omega : m-1 ≠ 0)).mp hpow
    rw [hpw,mul_comm]
  · intro hc
    simp [Q_m,bracket,fun k => (hc.pow_right k).eq]

theorem Qm_pos_iff (D : Mat d) (hm : 2 ≤ m) (hB : B.IsHermitian)
    (h : Even m ∨ B.PosSemidef) : 0 < Q_m m D B ↔ ¬ Commute D B := by
  rw [← Qm_eq_zero_iff_commute D hm hB h]
  exact (Qm_nonneg D hB h).lt_iff_ne.trans ne_comm

end
end FormalChemResearch.RefinedBMV
