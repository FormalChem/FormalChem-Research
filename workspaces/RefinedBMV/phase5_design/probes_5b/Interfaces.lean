import ArakiLiebThirring

set_option autoImplicit false
namespace RefinedBMV.Probe5B
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d n m : ℕ}

def radius (m : ℕ) : ℝ :=
  1 / (559872 * 4^(m-2) * (m : ℝ)^2 * ((m : ℝ)^2 - 1))

def shape (m : ℕ) (B : Mat d) : Prop :=
  B.IsHermitian ∧ (Even m ∨ B.PosSemidef)

def energy (m : ℕ) (K B : Mat d) (h : B.IsHermitian) : ℝ :=
  let b := h.eigenvalues
  let X := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary) K
  ∑ i, ∑ j, ‖X i j‖^2 * (b j - b i)^2 * max |b i| |b j| ^ (m-2)

def centered (m : ℕ) (H K : Mat d) (c r : ℝ) : Prop :=
  K.IsHermitian ∧ ‖K‖ ≤ 1 ∧ 0 ≤ r ∧ r ≤ radius m ∧ H = c • (1 : Mat d) + r • K

def window (m : ℕ) (H : Mat d) : Prop :=
  ∃ K c r, centered m H K c r

def defect (n m : ℕ) (A B : Mat d) : ℝ :=
  (wordAvg n m A B).re - (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re

def coeff (m : ℕ) (H B : Mat d) : ℝ :=
  iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0

def continuousDefect (m : ℕ) (H B : Mat d) : ℝ :=
  coeff m H B - (((exp ((m : ℝ)⁻¹ • H) * B) ^ m).trace).re

def LocalBound (d n m : ℕ) : Prop :=
  ∀ (A B K : Mat d) (c r : ℝ), A.PosDef → ∀ h : shape m B,
    centered m ((n : ℝ) • CFC.log A) K c r →
    Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤ defect n m A B

def LocalC (d m : ℕ) : Prop :=
  ∀ (H B K : Mat d) (c r : ℝ), H.IsHermitian → ∀ h : shape m B,
    centered m H K c r →
    Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤ continuousDefect m H B

def LocalE (d n m : ℕ) : Prop :=
  ∀ A B : Mat d, A.PosDef → B.PosSemidef → window m ((n : ℝ) • CFC.log A) →
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (wordAvg n m A B).re

def LocalL (d n m : ℕ) : Prop :=
  ∀ α β : Mat d, α.IsHermitian → β.IsHermitian → window m ((n : ℝ) • α) →
    ((exp ((n : ℂ) • α + (m : ℂ) • β)).trace).re ≤
      (wordAvg n m (exp α) (exp β)).re

theorem localE_of_bound (h : LocalBound d n m) : LocalE d n m := by
  rintro A B hA hB ⟨K,c,r,hc⟩
  have hb := h A B K c r hA ⟨hB.1, Or.inr hB⟩ hc
  apply sub_nonneg.mp
  refine le_trans ?_ hb
  have he : 0 ≤ energy m K B hB.1 := by
    unfold energy
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  positivity

theorem localL_of_localE (hm : 1 ≤ m) (h : LocalE d n m) : LocalL d n m := by
  intro α β hα hβ hw
  have ha : IsSelfAdjoint α := hα
  have hb : IsSelfAdjoint β := hβ
  have hpow (s : ℝ) : exp (s • α) = (exp α) ^ s := by
    have hs : IsSelfAdjoint (s • α) := hα.smul (IsSelfAdjoint.all _)
    rw [← CFC.real_exp_eq_normedSpace_exp hs, ← cfc_comp_const_mul s Real.exp α,
        ← CFC.real_exp_eq_normedSpace_exp ha, CFC.cfc_rpow (fun x _ => Real.exp_pos x)]
    congr 1
    funext x
    rw [mul_comm, Real.exp_mul]
  have hstep := trace_exp_add_le_trace_pow ((n : ℂ) • α) ((m : ℂ) • β)
    (hα.smul (by simp [IsSelfAdjoint])) (hβ.smul (by simp [IsSelfAdjoint])) m hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : ((m : ℂ)⁻¹ * n) • α = ((n : ℝ) / m) • α := by
    rw [← algebraMap_smul ℂ ((n : ℝ) / m) α]
    congr 1
    simp [div_eq_inv_mul]
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hm', one_smul, hn, hpow] at hstep
  refine hstep.trans (h _ _ ?_ (Matrix.nonneg_iff_posSemidef.mp hb.exp_nonneg) ?_)
  · exact Matrix.isStrictlyPositive_iff_posDef.mp ⟨ha.exp_nonneg, Matrix.isUnit_exp α⟩
  · rwa [CFC.log_exp α ha]

def E4 (n : ℕ) : Prop :=
  ∀ A B : Mat 3, A.PosSemidef → B.IsHermitian →
    (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (wordAvg n 4 A B).re
def C4 : Prop :=
  ∀ H B : Mat 3, H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B

def Paths4 (n : ℕ) : Prop :=
  ∀ (a : Fin 3 → ℝ) (B : Mat 3), (∀ i, 0 ≤ a i) → B.IsHermitian →
    0 ≤ ∑ p : Fin 4 → Fin 3, (pathWeight B p).re * deltaKernel n 4 (a ∘ p)

theorem hermitian_of_paths (h : Paths4 n) : E4 n := by
  intro A B hA hB
  let U := star hA.1.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hD : e A = diagonal (Complex.ofReal ∘ hA.1.eigenvalues) :=
    hA.1.conjStarAlgAut_star_eigenvectorUnitary
  have hB' : (e B).IsHermitian := by
    change star (e B) = e B
    rw [← map_star, show star B = B from hB.eq]
  have hp := h hA.1.eigenvalues (e B) hA.eigenvalues_nonneg hB'
  rw [← path_expansion_re n 4 (by decide) _ hA.eigenvalues_nonneg, ← hD] at hp
  change 0 ≤ (wordAvg n 4 (e A) (e B)).re -
    (((e A ^ ((n : ℝ) / (4 : ℕ)) * e B) ^ 4).trace).re at hp
  rw [show wordAvg n 4 (e A) (e B) = wordAvg n 4 A B from wordAvg_unitary n 4 A B U,
      evenTrace_unitary n 4 A B hA U] at hp
  simpa using sub_nonneg.mp hp

theorem freezeE (h : E4 n) : ConjectureE 3 n 4 := by
  intro A B hA hB
  simpa using h A B hA hB.1
theorem freezeL (h : E4 n) : ConjectureL 3 n 4 :=
  conjectureE_implies_conjectureL (by decide) (freezeE h)

def TargetR3 : Prop :=
  ∀ d m : ℕ, 3 ≤ m → LocalC d m ∧
    ∀ n : ℕ, 1 ≤ n → LocalBound d n m ∧ LocalE d n m ∧ LocalL d n m
def TargetR5 : Prop :=
  C4 ∧ ∀ n : ℕ, 1 ≤ n → E4 n ∧ ConjectureE 3 n 4 ∧ ConjectureL 3 n 4

#print axioms localE_of_bound
#print axioms localL_of_localE
#print axioms hermitian_of_paths
#print axioms freezeE
#print axioms freezeL
end
end RefinedBMV.Probe5B
