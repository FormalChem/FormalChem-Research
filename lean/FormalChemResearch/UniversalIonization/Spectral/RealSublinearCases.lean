module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearExtBound
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearFar

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening

open OAI.CoulombAtom RealHamiltonian

variable {Z N : ℕ} {t : ℝ} {F : fermionGraph N}

theorem State.estimates (h : State Z N t F) : Estimates t (N : ℝ) (massAt F) where
  cont := massAt_continuous F
  empty := massAt_zero F
  pos u _ := massAt_nonneg F u
  mass _ hu := (massAt_le F hu).trans (mul_le_mul_of_nonneg_right h.nuclear hu.le)
  exterior := h.exterior
  near := h.near
  far := h.far

theorem state_of_ground (hZ : 1 ≤ Z) (hZN : Z < N) (hN : N ≤ 2 * Z)
    (hy : 180 < (Z : ℝ) ^ ((1 : ℝ) / 9)) (hw : WeakEigen Z (E Z N) F)
    (ht : E Z N ≤ E Z (N - 1)) (he : formEnergy Z (graphFormVector F) = E Z N)
    (hm : formMass (graphFormVector F) = 1)
    (ha : formNuclear (graphFormVector F) ≤ 4 * (Z : ℝ) ^ ((4 : ℝ) / 3)) :
    State Z N ((Z : ℝ) ^ ((1 : ℝ) / 18)) F := by
  have hp : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  refine ⟨by positivity, ?_, ?_, hZ, hZN, hN, hw, ht, he, hm, ?_⟩
  · rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    exact hy.le
  · rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  · rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    exact ha

theorem analytic : Analytic := by
  intro Z N hZ hZN hN hy F _ hw ht he hm _ ha
  exact (state_of_ground hZ hZN hN hy hw ht he hm ha).estimates

theorem largeCase : LargeCase := by
  intro Z N hZ hZN hN hy F _ hw ht he hm _ ha
  have h := state_of_ground hZ hZN hN hy hw ht he hm ha
  have bound := scalar h.positive h.large (Nat.cast_nonneg N)
    (by rw [h.charge]; exact_mod_cast hN) h.estimates
  rw [h.charge, ← Real.rpow_mul_natCast (Nat.cast_nonneg Z)] at bound
  norm_num at bound
  exact bound

end AtomicIonization.Unconditional.Screening
