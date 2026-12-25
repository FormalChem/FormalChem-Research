module
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

public import FormalChemResearch.MullerQ2Atomic.Orbitals

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

open Chemlib.QuantumChemistry.VariationalPrinciple

theorem shell_minimum (K : ℕ) (F Δ : ℝ) (hd : 0 < Δ) :
    IsLeast (Set.range fun t : Fin K → ℝ => ∑ i, (2*Δ*t i^2 - 2*F*t i))
      (-(K:ℝ)*F^2/(2*Δ)) := by
  have h : -(K:ℝ)*F^2/(2*Δ) = ∑ _ : Fin K, -F^2/(2*Δ) := by simp; ring
  rw [h]
  constructor
  · refine ⟨fun _ => F/(2*Δ), Finset.sum_congr rfl fun i _ => ?_⟩
    field_simp
    ring
  · rintro _ ⟨t,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    rw [div_le_iff₀ (by positivity : 0 < 2*Δ)]
    nlinarith [sq_nonneg (2*Δ*t i-F)]

theorem shell_deficit {K F Δ : ℝ} (hk : 1 ≤ K) (hf : 0 < F) (hd : 0 < Δ) :
    let a := -K*F^2/(2*Δ)
    let b := -K*(2*K-1)*F^2/(2*Δ)
    a-b = K*(K-1)*F^2/Δ ∧ b/a = 2*K-1 ∧ 0 ≤ a-b ∧ (a = b ↔ K = 1) := by
  have k : 0 < K := by linarith
  have eq : -K*F^2/(2*Δ) - -K*(2*K-1)*F^2/(2*Δ) = K*(K-1)*F^2/Δ := by ring
  refine ⟨eq, by field_simp, ?_, ?_⟩
  · rw [eq]
    have := sub_nonneg.mpr hk
    positivity
  · rw [← sub_eq_zero, eq]
    simp [k.ne', hf.ne', hd.ne', sub_eq_zero]

/-- Two 2s slots followed by the six magnetic/spin 2p slots. -/
def level (i : Fin 8) : ℝ :=
  5/8 + if i.val < 2 then 2*(17/81) - 16/729 else 2*(59/243) - (112/2187)/3

def liMatrix := Matrix.diagonal (fun i => (level i : ℂ))

theorem liHermitian : liMatrix.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  simp

theorem li_fci_ground_energy : groundEnergy liMatrix liHermitian = 5965/5832 := by
  have eq : Set.range level = Set.range liHermitian.eigenvalues := by
    have e := liHermitian.spectrum_eq_image_range
    unfold liMatrix at e
    rw [spectrum_diagonal] at e
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨y,hy,he⟩ := e.le (Set.mem_range_self i)
      have : y = level i := Complex.ofReal_injective he
      exact this ▸ hy
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := e.ge ⟨_,Set.mem_range_self i,rfl⟩
      exact ⟨j, Complex.ofReal_injective hj⟩
  unfold groundEnergy
  apply le_antisymm
  · obtain ⟨i,hi⟩ := eq.le (Set.mem_range_self 0)
    refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
    rw [hi]
    norm_num [level]
  · apply Finset.le_inf'
    intro i _
    obtain ⟨j,hj⟩ := eq.ge (Set.mem_range_self i)
    rw [← hj,level]
    split <;> norm_num

def shellEnergy (s p : ℝ) :=
  5/8 + (77*s^2 + 498*s*p + 837*p^2)/256 + (28579*s + 93859*p)/41472 -
    (45*Real.sqrt (s*p)/256 + 32*Real.sqrt s/729 + 224*Real.sqrt p/2187)

theorem neon_first_order : shellEnergy 1 1 = 2455271/279936 := by norm_num [shellEnergy]

theorem li_muller_strictly_below_fci :
    (1/3 : ℝ) ∈ Set.Icc 0 1 ∧ (1/18 : ℝ) ∈ Set.Icc 0 1 ∧
    (2*(1/3) + 6*(1/18) : ℝ) = 1 ∧
    shellEnergy (1/3) (1/18) ≤ 69746161/70543872 ∧
    shellEnergy (1/3) (1/18) < groundEnergy liMatrix liHermitian := by
  have a : shellEnergy (1/3) (1/18) ≤ 69746161/70543872 := by
    unfold shellEnergy
    linarith [show (4/7 : ℝ) ≤ Real.sqrt (1/3) from Real.le_sqrt_of_sq_le (by norm_num),
      show (2/9 : ℝ) ≤ Real.sqrt (1/18) from Real.le_sqrt_of_sq_le (by norm_num),
      show (2/15 : ℝ) ≤ Real.sqrt (1/3*(1/18)) from Real.le_sqrt_of_sq_le (by norm_num)]
  rw [li_fci_ground_energy]
  exact ⟨by norm_num, by norm_num, by norm_num, a, by linarith⟩

end FormalChemResearch.MullerQ2Atomic
