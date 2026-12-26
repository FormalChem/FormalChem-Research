module

public import FormalChemResearch.PerdewSunFx.Window
public import FormalChemResearch.PerdewSunFx.Budgets

public section
namespace FormalChemResearch.PerdewSunFx.Envelope

noncomputable section

@[expose] def superpose {ι : Type} (w : ι → Window) (mass : ι → ℕ) (den : ℕ)
    (ls : List ι) (x y : ℝ) : ℝ :=
  (ls.map (fun i => (mass i / (den:ℝ)) * (w i).correction x y)).sum

theorem superpose_symm {ι : Type} (w : ι → Window) (mass : ι → ℕ) (den : ℕ)
    (ls : List ι) (x y : ℝ) : superpose w mass den ls x y = superpose w mass den ls y x := by
  unfold superpose
  simp_rw [fun i => (w i).symm x y]

theorem superpose_positive {ι : Type} (w : ι → Window) (mass : ι → ℕ) (den : ℕ)
    (ls : List ι) {α : ℝ} (ha : 0 < α) : PositiveCorrection α (superpose w mass den ls) := by
  induction ls with
  | nil =>
    rw [show superpose w mass den [] = fun _ _ => 0 by funext; simp [superpose]]
    exact positive_zero α
  | cons i is ih =>
    rw [show superpose w mass den (i :: is) = fun x y => (mass i / (den:ℝ)) *
      (w i).correction x y + superpose w mass den is x y by funext; simp [superpose]]
    exact positive_add (positive_weight (show 0 ≤ (mass i : ℝ) / den by positivity)
      ((w i).positive ha)) ih

end
end FormalChemResearch.PerdewSunFx.Envelope
