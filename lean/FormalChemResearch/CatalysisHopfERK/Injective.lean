module

public import FormalChemResearch.CatalysisHopfERK.Reduction

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

variable {k : Rates (Fin 18)} {x y : State}

theorem proportional (hk : Active k) (hx : IsPos x) (hy : IsPos y)
    (a : Balance k x) (b : Balance k y) (hr : x 1 / x 2 = y 1 / y 2) :
    ∀ i, scaled x i * y 4 = scaled y i * x 4 := by
  have ax := scale_balance a (div_mul_cancel₀ (x 1) (hx 2).ne').symm
  have by' := scale_balance b ((eq_div_iff (hy 2).ne').mp hr).symm
  have h := (ax.difference by' (y 4) (x 4)).zero hk (div_pos (hx 1) (hx 2))
    (by norm_num [scaled]; ring)
  simp only [sub_eq_zero] at h
  obtain ⟨h0,h3,h5,h6,h7,h8,h9,h10,h11⟩ := h
  intro i
  fin_cases i <;> first | assumption | (norm_num [scaled]; done) | (norm_num [scaled]; ring)

private theorem order_bound (hx : IsPos x) (hy : IsPos y)
    (ht : totals x = totals y) (h : ∀ i, scaled x i * y 4 = scaled y i * x 4) :
    y 4 ≤ x 4 := by
  by_contra! lt
  have smaller (i : Fin 12) (p : 0 < scaled y i) : scaled x i < scaled y i := by
    apply lt_of_mul_lt_mul_right _ (hy 4).le
    rw [h]
    exact mul_lt_mul_of_pos_left lt p
  simp only [totals, Prod.mk.injEq] at ht
  have h3 : x 3 < y 3 := smaller 3 (hy 3)
  have h5 : x 5 < y 5 := smaller 5 (hy 5)
  have h6 : x 6 < y 6 := smaller 6 (hy 6)
  have h7 : x 7 < y 7 := smaller 7 (hy 7)
  have h10 : x 10 < y 10 := smaller 10 (hy 10)

  have hz : y 2 < x 2 := by linarith [ht.2.2]
  have free (i : Fin 12) (hi : x i * x 2 < y i * y 2) : x i < y i := by
    apply lt_of_mul_lt_mul_right _ (hx 2).le
    exact hi.trans (mul_lt_mul_of_pos_left hz (hy i))
  have h0 := free 0 (smaller 0 (mul_pos (hy 0) (hy 2)))
  have h8 := free 8 (smaller 8 (mul_pos (hy 8) (hy 2)))
  have h9 := free 9 (smaller 9 (mul_pos (hy 9) (hy 2)))
  have h11 := free 11 (smaller 11 (mul_pos (hy 11) (hy 2)))

  linarith [ht.1]

/-- Within a fixed class the free enzyme ratio identifies the whole state. -/
theorem ratio_injective (hk : Active k) (hx : IsPos x) (hy : IsPos y)
    (a : Balance k x) (b : Balance k y) (ht : totals x = totals y)
    (hr : x 1 / x 2 = y 1 / y 2) : x = y := by
  have h := proportional hk hx hy a b hr
  have h4 := le_antisymm (order_bound hy hx ht.symm (proportional hk hy hx b a hr.symm))
    (order_bound hx hy ht h)
  have eq (i : Fin 12) : scaled x i = scaled y i :=
    mul_right_cancel₀ (hy 4).ne' ((h i).trans (by rw [h4]))
  simp only [totals, Prod.mk.injEq] at ht
  have h3 : x 3 = y 3 := eq 3
  have h5 : x 5 = y 5 := eq 5
  have h6 : x 6 = y 6 := eq 6
  have h7 : x 7 = y 7 := eq 7
  have h10 : x 10 = y 10 := eq 10

  have h2 : x 2 = y 2 := by linarith [ht.2.2]
  have h1 : x 1 = y 1 := by linarith [ht.2.1]
  have free (i : Fin 12) (hi : x i * x 2 = y i * y 2) : x i = y i :=
    mul_right_cancel₀ (hy 2).ne' (by rwa [h2] at hi)
  have h0 := free 0 (eq 0)
  have h8 := free 8 (eq 8)
  have h9 := free 9 (eq 9)
  have h11 := free 11 (eq 11)

  funext i
  fin_cases i <;> assumption

end CatalysisHopfERK.ERK
