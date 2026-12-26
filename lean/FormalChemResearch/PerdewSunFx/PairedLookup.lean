module

public import FormalChemResearch.PerdewSunFx.BlockSound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks

theorem paired_lookup {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    {i : ℕ} {p : α} (h : List.Forall₂ r xs ys) (hi : xs[i]? = some p) :
    ∃ q, ys[i]? = some q ∧ r p q := by
  induction h generalizing i with
  | nil => simp at hi
  | cons h _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst p; exact ⟨_,rfl,h⟩
    | succ i => exact ih (i:=i) hi

end Blocks

end FormalChemResearch.PerdewSunFx.D128
