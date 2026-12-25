module

public import FormalChemResearch.RefinedBMV.Charts.Bridge

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Clearing
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

def expression (q : Fin 7) (i : Fin 6) (N b c x y s v w : R) : R :=
  let p := coordinates N b c y q s v w
  row (scale (cleared N b c x y) p.1 p.2.1 p.2.2) i

theorem map_rising (f : R →+* S) (N : R) (d : ℕ) :
    f (rising N d) = rising (f N) d := by
  induction d with
  | zero => simp [rising]
  | succ d ih => simp [rising,ih]

theorem map_endpoint (f : R →+* S) (N b c : R) (l d : ℕ) :
    f (endpoint N b c l d) = endpoint (f N) (f b) (f c) l d := by
  simp [endpoint,map_rising,discr]

theorem map_divided (f : R →+* S) (N b c x y : R) (d l i j k : ℕ) :
    f (divided N b c x y d l i j k) =
      divided (f N) (f b) (f c) (f x) (f y) d l i j k := by
  induction d generalizing l i j k with
  | zero => simp [divided,map_endpoint,apply_ite f]
  | succ d ih =>
    cases i <;> cases j <;> cases k <;> simp [divided,map_endpoint,ih]

theorem map_cleared (f : R →+* S) (N b c x y : R) (i : ℕ) :
    f (cleared N b c x y i) = cleared (f N) (f b) (f c) (f x) (f y) i := by
  simp [cleared,map_endpoint,map_divided]

theorem map_row (f : R →+* S) (w : ℕ → R) (i : Fin 6) :
    f (row w i) = row (f ∘ w) i := by fin_cases i <;> simp [row,map_ofNat]

theorem map_expression (f : R →+* S) (q : Fin 7) (i : Fin 6) (N b c x y s v w : R) :
    f (expression q i N b c x y s v w) =
      expression q i (f N) (f b) (f c) (f x) (f y) (f s) (f v) (f w) := by
  rw [expression,expression,map_row]
  congr 1
  funext z
  fin_cases q <;> simp [coordinates,stair,scale,map_cleared]

theorem of_expression {n : ℕ} {q : Fin 7} {i : Fin 6}
    (h : ∀ r z s v w : ℝ, 1 < r → 1 < z → 0 ≤ s → 0 ≤ v → 0 ≤ w →
      0 ≤ expression q i (n:ℝ) (r^5) (z^5) (r^n) (z^n) s v w) :
    ClearedBound n q i := by
  intro hn r z hr hz s v w hs hv hw
  exact h r z s v w hr hz hs hv hw

end
end FormalChemResearch.RefinedBMV.Clearing
