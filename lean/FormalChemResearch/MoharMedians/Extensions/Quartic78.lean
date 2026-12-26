module

public import FormalChemResearch.MoharMedians.Extensions.Conjecture62Extensions
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace FormalChemResearch.MoharMedians.Extensions
open FormalChemResearch.MoharMedians Matrix

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Adjacency rows of the archived square_free_quartic_low example. -/
def nbr : Fin 78 → List (Fin 78) :=
  ![[66, 69, 72, 75],
    [67, 70, 73, 76],
    [68, 71, 74, 77],
    [45, 54, 63, 75],
    [46, 55, 64, 76],
    [47, 56, 65, 77],
    [42, 51, 60, 75],
    [43, 52, 61, 76],
    [44, 53, 62, 77],
    [57, 60, 63, 66],
    [58, 61, 64, 67],
    [59, 62, 65, 68],
    [45, 51, 57, 72],
    [46, 52, 58, 73],
    [47, 53, 59, 74],
    [42, 54, 57, 69],
    [43, 55, 58, 70],
    [44, 56, 59, 71],
    [48, 51, 54, 66],
    [49, 52, 55, 67],
    [50, 53, 56, 68],
    [45, 48, 60, 69],
    [46, 49, 61, 70],
    [47, 50, 62, 71],
    [42, 50, 63, 72],
    [43, 48, 64, 73],
    [44, 49, 65, 74],
    [39, 48, 57, 75],
    [40, 49, 58, 76],
    [41, 50, 59, 77],
    [39, 54, 60, 72],
    [40, 55, 61, 73],
    [41, 56, 62, 74],
    [39, 53, 63, 69],
    [40, 52, 64, 70],
    [37, 41, 65, 71],
    [39, 42, 45, 66],
    [35, 43, 46, 67],
    [41, 44, 47, 68],
    [27, 30, 33, 36],
    [28, 31, 34, 51],
    [29, 32, 35, 38],
    [6, 15, 24, 36],
    [7, 16, 25, 37],
    [8, 17, 26, 38],
    [3, 12, 21, 36],
    [4, 13, 22, 37],
    [5, 14, 23, 38],
    [18, 21, 25, 27],
    [19, 22, 26, 28],
    [20, 23, 24, 29],
    [6, 12, 18, 40],
    [7, 13, 19, 34],
    [8, 14, 20, 33],
    [3, 15, 18, 30],
    [4, 16, 19, 31],
    [5, 17, 20, 32],
    [9, 12, 15, 27],
    [10, 13, 16, 28],
    [11, 14, 17, 29],
    [6, 9, 21, 30],
    [7, 10, 22, 31],
    [8, 11, 23, 32],
    [3, 9, 24, 33],
    [4, 10, 25, 34],
    [5, 11, 26, 35],
    [0, 9, 18, 36],
    [1, 10, 19, 37],
    [2, 11, 20, 38],
    [0, 15, 21, 33],
    [1, 16, 22, 34],
    [2, 17, 23, 35],
    [0, 12, 24, 30],
    [1, 13, 25, 31],
    [2, 14, 26, 32],
    [0, 3, 6, 27],
    [1, 4, 7, 28],
    [2, 5, 8, 29]]

theorem reciprocal : ∀ i : Fin 78, ∀ j ∈ nbr i, i ∈ nbr j := by decide +kernel

def quartic78 : SimpleGraph (Fin 78) where
  Adj i j := j ∈ nbr i
  symm := ⟨fun i j h => reciprocal i j h⟩
  loopless := ⟨by exact (by decide +kernel : ∀ i : Fin 78, i ∉ nbr i)⟩

instance : DecidableRel quartic78.Adj := fun i j => inferInstanceAs (Decidable (j ∈ nbr i))

theorem neighbors (i : Fin 78) : quartic78.neighborFinset i = (nbr i).toFinset := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
  rfl

theorem rows : ∀ i : Fin 78, (nbr i).Nodup ∧ (nbr i).length = 4 := by decide +kernel

theorem quartic78_regular (i : Fin 78) : quartic78.degree i = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, List.toFinset_card_of_nodup (rows i).1]
  exact (rows i).2

theorem square : ∀ i : Fin 78, ∀ j ∈ nbr i, ∀ k ∈ nbr j, ∀ l ∈ nbr k,
    i ∈ nbr l → i = k ∨ j = l := by decide +kernel

/- Encode an entire row in base 2^17. A length-eight walk count is at most 4^8. -/
def packed : ℕ → Fin 78 → ℕ
  | 0, i => 131072 ^ i.val
  | k+1, i => ((nbr i).map (packed k)).sum

def tr (k : ℕ) : ℕ :=
  (List.ofFn fun i : Fin 78 => packed k i / 131072 ^ i.val % 131072).sum

def counts : Fin 9 → ℕ := ![78,0,312,0,2184,0,24624,56,343880]

theorem checked : ∀ k : Fin 9, tr k.val = counts k := by decide +kernel

theorem digit {n : ℕ} (f : Fin n → ℕ) (hf : ∀ j, f j < 131072) (i : Fin n) :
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

theorem bound (k : ℕ) (i j : Fin 78) :
    (quartic78.adjMatrix ℕ ^ k) i j ≤ 4 ^ k := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [pow_succ', SimpleGraph.adjMatrix_mul_apply]
    refine (Finset.sum_le_sum (fun u _ => ih u)).trans ?_
    simp [quartic78_regular, pow_succ']

theorem packed_eq (k : ℕ) (i : Fin 78) :
    packed k i = ∑ j, (quartic78.adjMatrix ℕ ^ k) i j * 131072 ^ j.val := by
  induction k generalizing i with
  | zero => simp [packed, Matrix.one_apply]
  | succ k ih =>
    rw [packed, ← List.sum_toFinset _ (rows i).1, ← neighbors]
    simp_rw [ih, pow_succ' (quartic78.adjMatrix ℕ), SimpleGraph.adjMatrix_mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]

theorem trace_nat (k : Fin 9) : (quartic78.adjMatrix ℕ ^ k.val).trace = counts k := by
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
    (∑ i, adjacencyEigenvalue quartic78 i ^ k.val) / 78 = (degreeEightMoment k : ℝ) := by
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
    (1/2 : ℝ) < ∑ k, a k * ((∑ i, adjacencyEigenvalue quartic78 i ^ k.val) / 78) := by
  simp_rw [quartic78_moments]
  exact no_degreeEight_tail_majorant upper a hnonneg hmajor


def level : Fin 78 → ℕ :=
  ![0, 6, 6, 2, 6, 6, 2, 6, 4, 2, 6, 6, 2, 6, 4, 2, 6, 6, 2, 7, 4, 2, 7, 4, 2, 4, 6, 2, 5, 4, 2, 5, 6, 2, 5, 6, 2, 6, 6, 3, 4, 5, 3, 5, 5, 3, 7, 5, 3, 6, 3, 3, 6, 3, 3, 6, 5, 3, 6, 5, 3, 6, 5, 3, 5, 7, 1, 7, 5, 1, 6, 5, 1, 5, 5, 1, 6, 5]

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
    .cons (show quartic78.Adj 0 66 by decide +kernel)
    (.cons (show quartic78.Adj 66 9 by decide +kernel)
    (.cons (show quartic78.Adj 9 57 by decide +kernel)
    (.cons (show quartic78.Adj 57 12 by decide +kernel)
    (.cons (show quartic78.Adj 12 72 by decide +kernel)
    (.cons (show quartic78.Adj 72 0 by decide +kernel) .nil)))))
  refine ⟨p, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, SimpleGraph.Walk.isPath_def]
  decide +kernel

end FormalChemResearch.MoharMedians.Extensions
