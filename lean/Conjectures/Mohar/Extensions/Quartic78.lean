import Conjectures.Mohar.Extensions.Conjecture62Extensions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases

namespace MoharExtensions
open MoharGeneral Matrix

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Three cyclic order-three planes with four edge switches. -/
private def nbr : Fin 78 → List (Fin 78) :=
  ![[13, 14, 16, 22],
    [14, 15, 17, 23],
    [15, 16, 18, 24],
    [16, 17, 19, 25],
    [17, 28, 20, 13],
    [18, 19, 21, 14],
    [19, 20, 22, 15],
    [20, 21, 23, 16],
    [21, 22, 24, 17],
    [22, 23, 25, 18],
    [48, 24, 13, 19],
    [24, 25, 14, 20],
    [25, 13, 15, 21],
    [0, 4, 10, 12],
    [0, 1, 5, 11],
    [1, 2, 6, 12],
    [0, 2, 3, 7],
    [1, 3, 4, 8],
    [2, 62, 5, 9],
    [3, 5, 6, 10],
    [4, 6, 7, 11],
    [5, 7, 8, 12],
    [0, 6, 8, 9],
    [1, 7, 9, 64],
    [2, 8, 10, 11],
    [3, 9, 11, 12],
    [39, 40, 42, 48],
    [40, 41, 43, 49],
    [4, 42, 44, 50],
    [42, 43, 45, 51],
    [43, 44, 46, 39],
    [44, 45, 47, 40],
    [45, 46, 48, 41],
    [46, 47, 49, 42],
    [47, 77, 50, 43],
    [48, 49, 51, 44],
    [49, 50, 39, 45],
    [50, 51, 40, 46],
    [51, 39, 41, 47],
    [26, 30, 36, 38],
    [26, 27, 31, 37],
    [27, 71, 32, 38],
    [26, 28, 29, 33],
    [27, 29, 30, 34],
    [28, 30, 31, 35],
    [29, 31, 32, 36],
    [30, 32, 33, 37],
    [31, 33, 34, 38],
    [26, 32, 10, 35],
    [27, 33, 35, 36],
    [28, 34, 36, 37],
    [29, 35, 37, 38],
    [65, 66, 68, 74],
    [66, 67, 69, 75],
    [67, 68, 70, 76],
    [68, 69, 71, 77],
    [69, 70, 72, 65],
    [70, 71, 73, 66],
    [71, 72, 74, 67],
    [72, 73, 75, 68],
    [73, 74, 76, 69],
    [74, 75, 77, 70],
    [75, 76, 65, 18],
    [76, 77, 66, 72],
    [23, 65, 67, 73],
    [52, 56, 62, 64],
    [52, 53, 57, 63],
    [53, 54, 58, 64],
    [52, 54, 55, 59],
    [53, 55, 56, 60],
    [54, 56, 57, 61],
    [55, 57, 58, 41],
    [56, 58, 59, 63],
    [57, 59, 60, 64],
    [52, 58, 60, 61],
    [53, 59, 61, 62],
    [54, 60, 62, 63],
    [55, 61, 63, 34]]

private theorem reciprocal : ∀ i : Fin 78, ∀ j ∈ nbr i, i ∈ nbr j := by decide +kernel

def quartic78 : SimpleGraph (Fin 78) where
  Adj i j := j ∈ nbr i
  symm := ⟨fun i j h => reciprocal i j h⟩
  loopless := ⟨by exact (by decide +kernel : ∀ i : Fin 78, i ∉ nbr i)⟩

instance : DecidableRel quartic78.Adj := fun i j => inferInstanceAs (Decidable (j ∈ nbr i))

private theorem neighbors (i : Fin 78) : quartic78.neighborFinset i = (nbr i).toFinset := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
  rfl

private theorem rows : ∀ i : Fin 78, (nbr i).Nodup ∧ (nbr i).length = 4 := by decide +kernel

theorem quartic78_regular (i : Fin 78) : quartic78.degree i = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, List.toFinset_card_of_nodup (rows i).1]
  exact (rows i).2

private theorem square : ∀ i : Fin 78, ∀ j ∈ nbr i, ∀ k ∈ nbr j, ∀ l ∈ nbr k,
    i ∈ nbr l → i = k ∨ j = l := by decide +kernel

/- Encode an entire row in base 2^17. A length-eight walk count is at most 4^8. -/
private def packed : ℕ → Fin 78 → ℕ
  | 0, i => 131072 ^ i.val
  | k+1, i => ((nbr i).map (packed k)).sum

private def tr (k : ℕ) : ℕ :=
  (List.ofFn fun i : Fin 78 => packed k i / 131072 ^ i.val % 131072).sum

private def counts : Fin 9 → ℕ := ![78,0,312,0,2184,0,24624,56,343880]

private theorem checked : ∀ k : Fin 9, tr k.val = counts k := by decide +kernel

private theorem digit {n : ℕ} (f : Fin n → ℕ) (hf : ∀ j, f j < 131072) (i : Fin n) :
    (∑ j, f j * 131072 ^ j.val) / 131072 ^ i.val % 131072 = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have e : (∑ j : Fin n, f j.succ * 131072 ^ j.succ.val) =
        131072 * ∑ j : Fin n, f j.succ * 131072 ^ j.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [e, Fin.val_zero, pow_zero, mul_one]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun l => f l.succ) (fun l => hf l.succ) j

private theorem bound (k : ℕ) (i j : Fin 78) :
    (quartic78.adjMatrix ℕ ^ k) i j ≤ 4 ^ k := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [pow_succ', SimpleGraph.adjMatrix_mul_apply]
    refine (Finset.sum_le_sum (fun u _ => ih u)).trans ?_
    simp [quartic78_regular, pow_succ']

private theorem packed_eq (k : ℕ) (i : Fin 78) :
    packed k i = ∑ j, (quartic78.adjMatrix ℕ ^ k) i j * 131072 ^ j.val := by
  induction k generalizing i with
  | zero => simp [packed, Matrix.one_apply]
  | succ k ih =>
    rw [packed, ← List.sum_toFinset _ (rows i).1, ← neighbors]
    simp_rw [ih, pow_succ' (quartic78.adjMatrix ℕ), SimpleGraph.adjMatrix_mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]

private theorem trace_nat (k : Fin 9) : (quartic78.adjMatrix ℕ ^ k.val).trace = counts k := by
  rw [← checked, tr, List.sum_ofFn, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [packed_eq]
  exact (digit (fun j => (quartic78.adjMatrix ℕ ^ k.val) i j)
    (fun j => (bound k.val i j).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 4)
      (show k.val ≤ 8 by omega)).trans_lt (by decide))) i).symm

theorem quartic78_card : Fintype.card (Fin 78) = 78 := Fintype.card_fin _

theorem quartic78_girth {v : Fin 78} (p : quartic78.Walk v v) (hp : p.IsCycle) :
    6 ≤ p.length := by
  have hl := hp.three_le_length
  by_contra! h
  by_cases he : p.length = 4
  · have e := p.adj_getVert_succ (show 3 < p.length by omega)
    rw [show 3+1 = p.length by omega, p.getVert_length] at e
    have ee : quartic78.Adj (p.getVert 3) (p.getVert 0) := by simpa using e
    have hinj := hp.getVert_injOn'
    rcases square (p.getVert 0) (p.getVert 1) (p.adj_getVert_succ (by omega))
      (p.getVert 2) (p.adj_getVert_succ (by omega))
      (p.getVert 3) (p.adj_getVert_succ (by omega)) ee with h₁ | h₂
    · have := hinj (show 0 ≤ p.length - 1 by omega) (show 2 ≤ p.length - 1 by omega) h₁
      omega
    · have := hinj (show 1 ≤ p.length - 1 by omega) (show 3 ≤ p.length - 1 by omega) h₂
      omega
  have ht : (quartic78.adjMatrix ℕ ^ p.length).trace = 0 := by
    rcases (show p.length = 3 ∨ p.length = 5 by omega) with e | e
    · rw [e]; exact trace_nat 3
    · rw [e]; exact trace_nat 5
  have hc := Finset.single_le_sum (f := fun i => (quartic78.adjMatrix ℕ ^ p.length) i i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  change _ ≤ (quartic78.adjMatrix ℕ ^ p.length).trace at hc
  rw [ht, SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] at hc
  exact (not_lt_of_ge hc) (Fintype.card_pos_iff.mpr ⟨⟨p, rfl⟩⟩)

theorem quartic78_nonbipartite : ¬ quartic78.IsBipartite := by
  intro hb
  have hz : (quartic78.adjMatrix ℕ ^ 7).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨p, hp⟩ => ?_⟩
    have he := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hb i p
    change p.length = 7 at hp
    rw [hp, Nat.even_iff] at he
    contradiction
  have he : (quartic78.adjMatrix ℕ ^ 7).trace = 56 := trace_nat 7
  omega

theorem quartic78_moments (k : Fin 9) :
    (∑ i, eigenvalue quartic78 i ^ k.val) / 78 = (degreeEightMoment k : ℝ) := by
  have h : (quartic78.adjMatrix ℝ ^ k.val).trace = (counts k : ℝ) := by
    rw [← trace_nat, Matrix.trace, Matrix.trace, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  rw [← trace_adj_pow_eq, h]
  have he : degreeEightMoment k = (counts k : ℚ) / 78 := by
    exact (by decide +kernel : ∀ l : Fin 9, degreeEightMoment l = (counts l : ℚ) / 78) k
  rw [he]
  push_cast
  rfl

theorem quartic78_no_majorant (upper : Bool) (a : Fin 9 → ℝ)
    (hnonneg : ∀ y : ℚ, -4 < y → y ≤ 4 → 0 ≤ ∑ k, a k * (y : ℝ)^k.val)
    (hmajor : ∀ y : ℚ, -4 < y → y ≤ 4 → degreeEightTail upper y →
      1 ≤ ∑ k, a k * (y : ℝ)^k.val) :
    (1/2 : ℝ) < ∑ k, a k * ((∑ i, eigenvalue quartic78 i ^ k.val) / 78) := by
  simp_rw [quartic78_moments]
  exact no_degreeEight_tail_majorant upper a hnonneg hmajor


private def level : Fin 78 → ℕ :=
  ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 3, 1, 3, 3, 3, 3, 3, 1, 3, 3, 3, 4, 6, 3, 5, 5, 5, 4, 5, 5, 4, 5, 5, 6, 5, 5, 5, 4, 6, 4, 5, 5, 6, 3, 5, 4, 5, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 4, 6, 4, 5, 7, 5, 7, 7, 7, 6, 7, 5, 7, 5, 5, 6]

theorem quartic78_connected : quartic78.Connected := by
  have descent : ∀ i : Fin 78, i ≠ 0 → ∃ j ∈ nbr i, level j < level i := by decide +kernel
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  induction v using WellFounded.induction (measure level).wf with
  | h v ih =>
    by_cases hv : v = 0
    · subst v; exact SimpleGraph.Reachable.rfl
    obtain ⟨u, hu, lt⟩ := descent v hv
    exact (ih u lt).trans (show quartic78.Adj v u from hu).symm.reachable

theorem quartic78_six_cycle : ∃ p : quartic78.Walk 0 0, p.IsCycle ∧ p.length = 6 := by
  let p : quartic78.Walk 0 0 :=
    .cons (show quartic78.Adj 0 13 by decide +kernel)
    (.cons (show quartic78.Adj 13 4 by decide +kernel)
    (.cons (show quartic78.Adj 4 17 by decide +kernel)
    (.cons (show quartic78.Adj 17 1 by decide +kernel)
    (.cons (show quartic78.Adj 1 14 by decide +kernel)
    (.cons (show quartic78.Adj 14 0 by decide +kernel) .nil)))))
  refine ⟨p, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, SimpleGraph.Walk.isPath_def]
  decide +kernel

end MoharExtensions
