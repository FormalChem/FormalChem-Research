module

public import FormalChemResearch.CoupledCluster.SD.Equations

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable {K : Type*} [Field K] {d v k : ℕ}

theorem inside_self_iff (a z : Exc d v k) : inside a z ↔ a = z := by
  constructor
  · intro h
    apply Prod.ext <;> apply Subtype.ext
    · exact Finset.eq_of_subset_of_card_le h.1 (by rw [a.1.property, z.1.property])
    · exact Finset.eq_of_subset_of_card_le h.2 (by rw [a.2.property, z.2.property])
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

theorem wedge_one (A : Exc d v k → K) (z : Exc d v k) :
    wedge (show k = k + 0 from rfl) A (fun _ => 1) z = A z := by
  unfold wedge
  rw [Finset.sum_eq_single z]
  · rw [dite_eq_left ((inside_self_iff _ _).mpr rfl)]
    simp [crossings, invCount, rest, complement, CoupledCluster.inversions]
  · intro a _ h
    rw [dite_eq_right (mt (inside_self_iff a z).mp h)]
  · simp

def singlesOff (K : Type*) [Field K] (d v : ℕ) : Set (Var d v → K) :=
  {x : Var d v → K | ∀ a, x (Sum.inl a) = 0}

/-- Doubles-only divided-square equations, in their coordinate subspace. -/
def ccdZeroLocus (K : Type*) [Field K] (d v : ℕ) : Set (Var d v → K) :=
  {x : Var d v → K | x ∈ singlesOff K d v ∧
    ∀ z : Exc d v 4, wedge rfl (x ∘ Sum.inr) (x ∘ Sum.inr) z = 0}

theorem singles_off_step (x : Var d v → K) (hx : x ∈ singlesOff K d v)
    (k : ℕ) (z : Exc d v (k+2)) :
    eval x (exterior K d v (k+2) z) =
      (k+2 : K)⁻¹ * (0 - 2 * wedge (show k+2 = 2+k by omega) (x ∘ Sum.inr)
        (eval x ∘ exterior K d v k) z) := by
  rw [eval_exterior_step, wedge_zero_left _ (x ∘ Sum.inl) _ _ hx]

theorem singles_off_triple (x : Var d v → K) (hx : x ∈ singlesOff K d v)
    (z : Exc d v 3) : eval x (exterior K d v 3 z) = 0 := by
  rw [singles_off_step x hx 1, wedge_zero_right _ _ _ _ (by
    intro b
    simp [exterior, S, show x (.inl b) = 0 from hx b])]
  simp

theorem singles_off_double [CharZero K] (x : Var d v → K) (hx : x ∈ singlesOff K d v)
    (z : Exc d v 2) : eval x (exterior K d v 2 z) = -x (.inr z) := by
  have he : eval x ∘ exterior K d v 0 = fun _ => 1 := by ext; simp [exterior]
  rw [singles_off_step x hx 0, he, wedge_one]
  simp only [Function.comp_apply, Nat.cast_zero, zero_add]
  field_simp
  ring

theorem singles_off_quad [CharZero K] (x : Var d v → K) (hx : x ∈ singlesOff K d v)
    (z : Exc d v 4) : eval x (exterior K d v 4 z) =
      2⁻¹ * wedge rfl (x ∘ Sum.inr) (x ∘ Sum.inr) z := by
  have hneg : wedge (show 4 = 2 + 2 from rfl) (x ∘ Sum.inr) (eval x ∘ exterior K d v 2) z =
      -wedge rfl (x ∘ Sum.inr) (x ∘ Sum.inr) z := by
    unfold wedge
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [singles_off_double x hx]
  rw [singles_off_step x hx 2, hneg]
  norm_num
  ring

theorem ccsd_singles_off_eq_ccd (K : Type*) [Field K] [CharZero K] (d v : ℕ) :
    singlesOff K d v ∩ ccsdZeroLocus K d v = ccdZeroLocus K d v := by
  ext x
  rw [Set.mem_inter_iff, mem_iff_exterior]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun z => ?_⟩
    have he := h 4 (by decide) z
    rwa [singles_off_quad x hx, mul_eq_zero, inv_eq_zero, or_iff_right (by norm_num : (2:K) ≠ 0)] at he
  · rintro ⟨hx,h⟩
    refine ⟨hx, ?_⟩
    intro k hk z
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 | 1 | 2 => omega
      | 3 => exact singles_off_triple x hx z
      | 4 => rw [singles_off_quad x hx, h, mul_zero]
      | n+5 =>
        rw [singles_off_step x hx (n+3),
          wedge_zero_right _ _ (eval x ∘ exterior K d v (n+3)) _ (ih (n+3) (by omega) (by omega))]
        simp

theorem singles_off_three (K : Type*) [Field K] [CharZero K] (v : ℕ) :
    singlesOff K 3 v ⊆ ccsdZeroLocus K 3 v := by
  intro x hx
  apply (show x ∈ singlesOff K 3 v ∩ ccsdZeroLocus K 3 v from ?_).2
  rw [ccsd_singles_off_eq_ccd]
  refine ⟨hx, fun z => ?_⟩
  have h := Finset.card_le_univ z.1.val
  rw [z.1.property, Fintype.card_fin] at h
  omega

end FormalChemResearch.CCSD
