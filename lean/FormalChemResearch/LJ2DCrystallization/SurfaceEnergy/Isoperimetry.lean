module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LJStage5

open Finset

abbrev Site := ℤ × ℤ

def diagonal (p : Site) : ℤ := p.1 + p.2

/- Removing the least column and greatest row removes a chain in product order.
   On that chain the sum of the coordinates is injective. Iteration keeps the
   estimate valid even when the three projections have gaps. -/
theorem chain_bound (k : ℕ) (T : Finset Site) (A B C : Finset ℤ)
    (h : ∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ B ∧ diagonal p ∈ C)
    (ha : k ≤ A.card) (hb : k ≤ B.card) :
    (T.card : ℤ) ≤ k * (C.card : ℤ) + ((A.card : ℤ) - k) * ((B.card : ℤ) - k) := by
  induction k generalizing T A B with
  | zero =>
    have hsub : T ⊆ A ×ˢ B :=
      fun p hp => mem_product.mpr ⟨(h p hp).1, (h p hp).2.1⟩
    simpa using Int.ofNat_le.mpr (card_le_card hsub)
  | succ k ih =>
    have hA := card_pos.mp (show 0 < A.card by omega)
    have hB := card_pos.mp (show 0 < B.card by omega)
    let x := A.min' hA
    let y := B.max' hB
    let edge (p : Site) := p.1 = x ∨ p.2 = y
    have hi : (T.filter edge).card ≤ C.card := by
      apply card_le_card_of_injOn diagonal
      · exact fun p hp => (h p (mem_filter.mp hp).1).2.2
      intro p hp q hq he
      obtain ⟨hp, hp'⟩ := mem_filter.mp hp
      obtain ⟨hq, hq'⟩ := mem_filter.mp hq
      have hp₁ : x ≤ p.1 := min'_le _ _ (h p hp).1
      have hp₂ : p.2 ≤ y := le_max' _ _ (h p hp).2.1
      have hq₁ : x ≤ q.1 := min'_le _ _ (h q hq).1
      have hq₂ : q.2 ≤ y := le_max' _ _ (h q hq).2.1
      unfold edge at hp' hq'
      unfold diagonal at he
      apply Prod.ext <;> omega
    have hx : (A.erase x).card = A.card - 1 := card_erase_of_mem (min'_mem _ _)
    have hy : (B.erase y).card = B.card - 1 := card_erase_of_mem (max'_mem _ _)
    have hr := ih (T.filter (fun p => ¬edge p)) (A.erase x) (B.erase y) (by
      intro p hp
      obtain ⟨hp, hn⟩ := mem_filter.mp hp
      obtain ⟨h₁, h₂, h₃⟩ := h p hp
      exact ⟨mem_erase.mpr ⟨fun e => hn (.inl e), h₁⟩,
        mem_erase.mpr ⟨fun e => hn (.inr e), h₂⟩, h₃⟩) (by omega) (by omega)
    rw [show ((A.erase x).card : ℤ) = A.card - 1 by omega,
        show ((B.erase y).card : ℤ) = B.card - 1 by omega] at hr
    push_cast
    have he : (T.card : ℤ) ≤ C.card + ((T.filter (fun p => ¬edge p)).card : ℤ) := by
      have := card_filter_add_card_filter_not (s := T) edge
      omega
    linarith only [hr, he]

theorem unbalanced {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) :
    12 * (a * b) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), mul_nonneg (show 0 ≤ c - (a+b) by omega)
    (show 0 ≤ c + 3*(a+b) by omega)]

theorem optimize (a b c n : ℕ)
    (h : ∀ k : ℕ, k ≤ a → k ≤ b →
      (n : ℤ) ≤ k * (c : ℤ) + ((a : ℤ) - k) * ((b : ℤ) - k)) :
    12 * (n : ℤ) ≤ ((a : ℤ) + b + c) ^ 2 + 3 := by
  by_cases h₁ : a + b ≤ c
  · have hz := h 0 (by omega) (by omega)
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero] at hz
    linarith only [hz,
      unbalanced (Int.natCast_nonneg a) (Int.natCast_nonneg b) (c := c) (by omega)]
  by_cases h₂ : a + c ≤ b
  · linarith only [h a le_rfl (by omega),
      unbalanced (Int.natCast_nonneg a) (Int.natCast_nonneg c) (c := b) (by omega)]
  by_cases h₃ : b + c ≤ a
  · linarith only [h b (by omega) le_rfl,
      unbalanced (Int.natCast_nonneg b) (Int.natCast_nonneg c) (c := a) (by omega)]
  let k := (a + b - c) / 2
  have hk := h k (by omega) (by omega)
  let d := (a : ℤ) + b - c - 2 * k
  have hd : d ^ 2 ≤ 1 := by
    have e : d = 0 ∨ d = 1 := by unfold d k; omega
    rcases e with e | e <;> simp [e]
  unfold d at hd
  linarith only [hk, hd, sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c),
    sq_nonneg ((c : ℤ) - a)]

theorem a2_projection_bound (T : Finset Site) :
    12 * (T.card : ℤ) ≤ ((T.image Prod.fst).card + (T.image Prod.snd).card +
      ((T.image diagonal).card : ℤ)) ^ 2 + 3 := by
  apply optimize
  intro k
  exact chain_bound k T _ _ _ (fun p hp =>
    ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩)

def directions : Finset Site :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

def exits (T : Finset Site) (d : Site) : Finset Site :=
  T.filter fun p => p + d ∉ T

/-- Each crossing is recorded once, at its endpoint inside the patch. -/
def boundary (T : Finset Site) : ℕ := ∑ d ∈ directions, (exits T d).card

theorem projection_le_exits (T : Finset Site) (d : Site) (π f : Site → ℤ)
    (hπ : ∀ p, π (p + d) = π p) (hf : ∀ p, f p < f (p + d)) :
    (T.image π).card ≤ (exits T d).card := by
  refine le_trans (card_le_card (t := (exits T d).image π) ?_) card_image_le
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  obtain ⟨q, hq, hmax⟩ := exists_max_image (T.filter fun q => π q = π p) f
    ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  obtain ⟨hq, he⟩ := mem_filter.mp hq
  refine mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, fun h => ?_⟩, he⟩
  exact (hf q).not_ge (hmax _ (mem_filter.mpr ⟨h, (hπ q).trans he⟩))

theorem twice_projections_le_boundary (T : Finset Site) :
    2 * ((T.image Prod.fst).card + (T.image Prod.snd).card + (T.image diagonal).card) ≤
      boundary T := by
  have h₁ := projection_le_exits T (1, 0) Prod.snd Prod.fst
    (by simp) (by simp)
  have h₂ := projection_le_exits T (-1, 0) Prod.snd (fun p => -p.1)
    (by simp) (by simp)
  have h₃ := projection_le_exits T (0, 1) Prod.fst Prod.snd
    (by simp) (by simp)
  have h₄ := projection_le_exits T (0, -1) Prod.fst (fun p => -p.2)
    (by simp) (by simp)
  have h₅ := projection_le_exits T (1, -1) diagonal Prod.fst
    (by intro p; simp [diagonal]; omega) (by simp)
  have h₆ := projection_le_exits T (-1, 1) diagonal (fun p => -p.1)
    (by intro p; simp [diagonal]; omega) (by simp)
  unfold boundary directions
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  omega

/-- Sharp on complete hexagons, including a single site. -/
theorem a2_boundary_sq (T : Finset Site) :
    48 * T.card ≤ boundary T ^ 2 + 12 := by
  have h : 12 * T.card ≤
      ((T.image Prod.fst).card + (T.image Prod.snd).card + (T.image diagonal).card) ^ 2 + 3 :=
    by exact_mod_cast a2_projection_bound T
  have hs := Nat.pow_le_pow_left (twice_projections_le_boundary T) 2
  rw [mul_pow] at hs
  omega

theorem a2_boundary_sq_real (T : Finset Site) :
    48 * (T.card : ℝ) ≤ (boundary T : ℝ) ^ 2 + 12 := by
  exact_mod_cast a2_boundary_sq T

theorem a2_isoperimetric (T : Finset Site) (hT : T.Nonempty) :
    4 * Real.sqrt 3 * Real.sqrt T.card - 1 ≤ boundary T := by
  have hn : (1 : ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr hT
  have hl : 13 / 8 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hu := mul_le_mul hl (Real.one_le_sqrt.mpr hn) (by norm_num) (Real.sqrt_nonneg 3)
  have he : (4 * Real.sqrt 3 * Real.sqrt T.card) ^ 2 = 48 * T.card := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  nlinarith [a2_boundary_sq_real T, Nat.cast_nonneg (α := ℝ) (boundary T)]

/-- Sharp edge counts for a site, a pair, a triangle and a centred hexagon. -/
theorem small_boundary_minima (n b : ℕ)
    (h : (n, b) ∈ ({(1, 6), (2, 10), (3, 12), (7, 18)} : Finset (ℕ × ℕ))) :
    IsLeast {m : ℕ | ∃ T : Finset Site, T.card = n ∧ boundary T = m} b := by
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
  constructor
  · rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨{(0, 0)}, by decide +kernel⟩
    · exact ⟨{(0, 0), (1, 0)}, by decide +kernel⟩
    · exact ⟨{(0, 0), (1, 0), (0, 1)}, by decide +kernel⟩
    · exact ⟨insert (0, 0) directions, by decide +kernel⟩
  · rintro m ⟨T, hT, rfl⟩
    have hb : (b - 1) ^ 2 + 12 < 48 * n := by
      rcases h with h | h | h | h <;> rw [h.1, h.2] <;> decide
    have he := a2_boundary_sq T
    by_contra! hi
    have := Nat.pow_le_pow_left (show boundary T ≤ b - 1 by omega) 2
    omega

end LJStage5
