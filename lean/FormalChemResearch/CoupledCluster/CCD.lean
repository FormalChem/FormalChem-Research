module

public import FormalChemResearch.CoupledCluster.Chart
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.CCD
open MvPolynomial

variable {d v : ℕ} {K : Type*} [Field K]

def quadric (z : Exc d v 4) : MvPolynomial (Exc d v 2) K :=
  C (2 : K)⁻¹ * wedge (p := 2) (q := 2) X X z

def locus (d v : ℕ) (K : Type*) [Field K] :=
  Ideal.span (Set.range (quadric (d := d) (v := v) (K := K)))

theorem expected_lower (d v : ℕ) (K : Type*) [Field K] :
    (↑(d.choose 2 * v.choose 2 : ℕ) : WithBot ℕ∞) ≤
      reducedDim (locus d v K) + ↑(d.choose 4 * v.choose 4 : ℕ) := by
  rw [← card_exc, ← card_exc]
  refine dim_lower quadric ?_ _ le_rfl
  intro i
  unfold quadric
  refine Ideal.mul_mem_left _ _ (wedge_mem _ _ _ (.inl ?_) i)
  exact fun a => Ideal.subset_span ⟨a, rfl⟩

abbrev omitted (h : Fin d) := ↥((Finset.univ.erase h).powersetCard 2)

def outside (h : Fin d) (v : ℕ) (K : Type*) [Field K]
    (i : omitted h × Set.powersetCard (Fin v) 2) : MvPolynomial (Exc d v 2) K :=
  X (⟨i.1.val, (Finset.mem_powersetCard.mp i.1.prop).2⟩, i.2)

theorem hole_star (h : Fin d) :
    locus d v K ≤ Ideal.span (Set.range (outside h v K)) := by
  classical
  let I := Ideal.span (Set.range (outside h v K))
  have vanish (a : Exc d v 2) (ha : h ∉ a.1.val) : X a ∈ I := by
    have hs : a.1.val ⊆ Finset.univ.erase h := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun he => ha (he ▸ hi), Finset.mem_univ _⟩
    exact Ideal.subset_span ⟨(⟨a.1.val, Finset.mem_powersetCard.mpr ⟨hs, a.1.prop⟩⟩, a.2), rfl⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨z, rfl⟩
  unfold quadric wedge
  refine I.mul_mem_left _ (Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_)
  split
  next e =>
    by_cases ha : h ∈ a.1.val
    · exact I.mul_mem_left _ (vanish b (Finset.disjoint_left.mp e.2.2.1 ha))
    · exact I.mul_mem_right _ (I.mul_mem_left _ (vanish a ha))
  next => exact I.zero_mem

theorem star_bound (h : Fin d) (v : ℕ) (K : Type*) [Field K] :
    (↑(d.choose 2 * v.choose 2 : ℕ) : WithBot ℕ∞) ≤
      reducedDim (locus d v K) + ↑((d-1).choose 2 * v.choose 2 : ℕ) := by
  have hb := dim_lower (outside h v K)
    (fun i => Ideal.subset_span ⟨_, rfl⟩) _ (hole_star h)
  rw [card_exc, Fintype.card_prod, ← Nat.card_eq_fintype_card (α := Set.powersetCard _ _),
    Set.powersetCard.card] at hb
  unfold omitted at hb
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _)] at hb
  simpa using hb

def six (d n : ℕ) := (d = 4 ∧ 8 ≤ n ∧ n ≤ 12) ∨ (d = 5 ∧ n = 10)

theorem star_count (hd : 4 ≤ d) (hv : d ≤ v)
    (hn : ¬six d (d+v)) (he : ¬(d = 5 ∧ v = 6)) :
    (d-1).choose 2 * v.choose 2 < d.choose 4 * v.choose 4 := by
  unfold six at hn
  have ratio : 144 < d * (d-3) * ((v-2)*(v-3)) := by
    rcases (show (4 ≤ d ∧ 9 ≤ v) ∨ (5 ≤ d ∧ 7 ≤ v) ∨ (6 ≤ d ∧ 6 ≤ v) by omega)
      with h | h | h
    · exact lt_of_lt_of_le (by decide : 144 < 4*1*(7*6))
        (Nat.mul_le_mul (Nat.mul_le_mul h.1 (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
    · exact lt_of_lt_of_le (by decide : 144 < 5*2*(5*4))
        (Nat.mul_le_mul (Nat.mul_le_mul h.1 (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
    · exact lt_of_lt_of_le (by decide : 144 < 6*3*(4*3))
        (Nat.mul_le_mul (Nat.mul_le_mul h.1 (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
  have e : (d-1).choose 2 * (d*(d-3)) = d.choose 4 * 12 := by
    have t := Nat.add_one_mul_choose_eq (d-1) 2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at t
    linear_combination (d-3 : ℕ) * t - 3 * Nat.choose_succ_right_eq d 3
  have f : v.choose 2 * ((v-2)*(v-3)) = v.choose 4 * 12 := by
    symm
    linear_combination (v-3 : ℕ) * Nat.choose_succ_right_eq v 2 + 3 * Nat.choose_succ_right_eq v 3
  have ht := Nat.mul_lt_mul_of_pos_left ratio (Nat.mul_pos
    (Nat.choose_pos (by omega : 2 ≤ d-1)) (Nat.choose_pos (by omega : 2 ≤ v)))
  rw [mul_mul_mul_comm ((d-1).choose 2) (v.choose 2) (d*(d-3)) _, e, f] at ht
  linarith

theorem ccd_necessary (K : Type*) [Field K] {n : ℕ} (hd : 4 ≤ d) (hn : 2*d ≤ n)
    (h : reducedDim (locus d (n-d) K) + ↑(d.choose 4 * (n-d).choose 4 : ℕ) =
      ↑(d.choose 2 * (n-d).choose 2 : ℕ)) : six d n ∨ (d = 5 ∧ n = 11) := by
  by_contra! he
  have hc := star_count (v := n-d) hd (by omega)
    (by rw [Nat.add_sub_of_le (by omega : d ≤ n)]; exact he.1) (by omega)
  have hl := star_bound (d := d) ⟨0, by omega⟩ (n-d) K
  have ht := (add_le_add_left hl 1).trans
    (show _ ≤ reducedDim (locus d (n-d) K) + ↑(d.choose 4 * (n-d).choose 4 : ℕ) by
      rw [add_assoc]
      exact add_le_add_right (by exact_mod_cast hc) _)
  rw [h] at ht
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self (d.choose 2 * (n-d).choose 2))) ht

end FormalChemResearch.CoupledCluster.CCD
