module

public import FormalChemResearch.MullerQ2Atomic.Orbitals

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

/-- Squared defects are multiplied by Z², norms by Z. -/
structure Defect (Z r : ℝ) where
  e : ℝ
  q : ℝ
  p : ℝ
  traceNorm : ℝ
  hs : ℝ
  gradQ : ℝ
  gradP : ℝ
  grad : ℝ
  e_nonneg : 0 ≤ e
  spectral : 5/72*e ≤ q
  occupied : 0 ≤ p
  split : q+p = r^2
  trace : traceNorm^2 ≤ 80*e
  sqrtHS : hs^2 ≤ 2*e
  kinetic : gradQ^2 ≤ 4*q + 7/2*e
  core : gradP^2 ≤ 2*hs^2
  triangle : grad ≤ gradQ + gradP
  hs_nonneg : 0 ≤ hs
  direct : ℝ
  mixed : ℝ
  pureLoss : ℝ
  coulomb : -7*traceNorm ≤ direct
  cross : mixed ≤ 3*hs
  hardy : pureLoss ≤ 2*hs*grad
  expansion : 2*r^2 ≤ -4*direct + 2*mixed + pureLoss/Z

variable {Z r : ℝ}

theorem Defect.spectral_gap (d : Defect Z r) : d.e ≤ 15*r^2 := by
  linarith [d.spectral,d.split,d.occupied,d.e_nonneg]

theorem Defect.norms (d : Defect Z r) (hr : 0 ≤ r) :
    d.traceNorm ≤ 36*r ∧ d.hs ≤ 6*r ∧ d.grad ≤ 16*r := by
  have a := d.spectral_gap
  have b : d.gradQ ≤ 8*r := by nlinarith [d.kinetic,d.split,d.occupied]
  have c : d.gradP ≤ 8*r := by nlinarith [d.core,d.sqrtHS]
  exact ⟨by nlinarith [d.trace],by nlinarith [d.sqrtHS],by linarith [d.triangle]⟩

theorem Defect.pre (d : Defect Z r) (hr : 0 ≤ r) (hz : 0 < Z) :
    2*r^2 ≤ 1044*r + 192/Z*r^2 := by
  obtain ⟨a,b,c⟩ := d.norms hr
  have h : d.pureLoss ≤ 192*r^2 := by
    linarith [d.hardy,mul_le_mul_of_nonneg_left c d.hs_nonneg,
      mul_le_mul_of_nonneg_right b hr]
  have t := div_le_div_of_nonneg_right h hz.le
  rw [mul_div_right_comm] at t
  linarith [d.expansion,d.coulomb,d.cross]

/-- Ordered pairs divided by two, with the diagonal subtracted. -/
theorem ten_electron_pair_bound (T : Fin 10 → ℝ) (w : Fin 10 → Fin 10 → ℝ)
    {n D : ℝ} (shift : (∑ i, T i)/4 - 8*n ≤ D)
    (diag : ∀ i, w i i = 0)
    (h : ∀ i j, i ≠ j → w i j ≤ n+(T i + T j)/2) :
    (∑ i, ∑ j, w i j)/2 ≤ 189*n + 18*D := by
  have row (i : Fin 10) :
      ∑ j, w i j ≤ 9*n + 4*T i + (∑ j, T j)/2 := by
    calc
      _ ≤ ∑ j, (n + T i/2 + T j/2 - if i = j then n + T i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        split
        · subst j
          rw [diag]
          linarith
        · rename_i ne
          linarith [h i j ne]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
        simp
        ring
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at b
  rw [← Finset.mul_sum] at b
  linarith

end FormalChemResearch.MullerQ2Atomic
