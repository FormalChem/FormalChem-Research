import Conjectures.RefinedBMV.Phase6QmALT.ArakiLiebThirring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
noncomputable section

variable {d m : ℕ}

def wordProd (A B : Mat d) {p : ℕ} (S : Finset (Fin p)) : Mat d :=
  ((List.finRange p).map (fun i => if i ∈ S then B else A)).prod

def wordSum (n m : ℕ) (A B : Mat d) : Mat d :=
  ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd A B S

def wordAvg (n m : ℕ) (A B : Mat d) : ℂ :=
  (Nat.choose (n + m) m : ℂ)⁻¹ * (wordSum n m A B).trace

def ConjectureE (d n m : ℕ) : Prop :=
  ∀ A B : Matrix (Fin d) (Fin d) ℂ, A.PosSemidef → B.PosSemidef →
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (wordAvg n m A B).re

lemma trace_wordProd_one (A B : Mat d) (S : Finset (Fin (1 + m))) (hs : S.card = m) :
    (wordProd A B S).trace = (A * B ^ m).trace := by
  have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hs]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  obtain ⟨l, r, hl⟩ := List.append_of_mem (List.mem_finRange i)
  have hlen := congrArg List.length hl
  simp only [List.length_finRange, List.length_append, List.length_cons] at hlen
  have hd := List.nodup_finRange (1 + m)
  rw [hl, List.nodup_append', List.nodup_cons] at hd
  have hil : i ∉ l := fun h => List.disjoint_left.mp hd.2.2 h (by simp)
  have hiS : i ∉ S := Finset.mem_compl.mp (by rw [hi]; simp)
  have hmap (t : List (Fin (1 + m))) (ht : i ∉ t) :
      (t.map fun j => if j ∈ S then B else A).prod = B ^ t.length := by
    have he : (t.map fun j => if j ∈ S then B else A) = t.map (fun _ => B) := by
      refine List.map_congr_left fun j hj => ite_eq_left ?_
      by_contra hn
      have hji := Finset.mem_compl.mpr hn
      rw [hi, Finset.mem_singleton] at hji
      exact ht (hji ▸ hj)
    rw [he, List.map_const', List.prod_replicate]
  rw [wordProd, hl, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    ite_eq_right hiS, hmap l hil, hmap r hd.2.1.1, trace_mul_comm, Matrix.mul_assoc,
    ← pow_add, show r.length + l.length = m by omega]

theorem wordAvg_one (m : ℕ) (A B : Mat d) : wordAvg 1 m A B = (A * B ^ m).trace := by
  have hc : (Nat.choose (1 + m) m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show m ≤ 1 + m by omega)).ne'
  rw [wordAvg, wordSum, trace_sum]
  have hsum := Finset.sum_congr (rfl :
      (Finset.univ : Finset (Fin (1 + m))).powersetCard m = _)
    (fun S hs => trace_wordProd_one A B S (Finset.mem_powersetCard.mp hs).2)
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hc]

theorem refinedBMV_E1m_psd (d : ℕ) (hm : 1 ≤ m) : ConjectureE d 1 m := by
  intro A B ha hb
  rw [wordAvg_one, Nat.cast_one]
  exact trace_root_mul_pow_le hm ha hb.1 (.inr hb)

theorem refinedBMV_E1m_even_hermitian (hm : 2 ≤ m) (he : Even m)
    {A B : Mat d} (ha : A.PosSemidef) (hb : B.IsHermitian) :
    ((A ^ (1 / (m : ℝ)) * B) ^ m).trace.re ≤ (wordAvg 1 m A B).re := by
  rw [wordAvg_one]
  exact trace_root_mul_pow_le (by omega) ha hb (.inl he)

end
end RefinedBMV.Phase6QmALT
