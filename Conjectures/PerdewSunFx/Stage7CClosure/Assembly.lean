import Stage7CClosure.Interior
import Stage7CClosure.Direct
import Stage7CClosure.Objective

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

def slabBound (sl : TailSlabData) : Prop :=
  match sl.branch with
  | .zeroEndpoint thi den => zeroTailNonDirectBound certificate thi sl.Uslab ≤ (den : ℝ)
  | .posEndpoint a b den => posTailSpecBound certificate a b sl.Uslab ≤ (den : ℝ)

def TailChecks := ∀ sl ∈ spec.tailSlabs, slabBound sl

def cutoffOK (sl : TailSlabData) : Bool :=
  match sl.branch with
  | .zeroEndpoint .. => decide (sl.Uslab = 768)
  | .posEndpoint .. => true

theorem cutoffs : spec.tailSlabs.all cutoffOK = true := by decide +kernel

theorem tail (hc : TailChecks) :
    ∀ sl ∈ spec.tailSlabs, S7TailSlabSpecBoundOK certificate sl := by
  intro sl h
  have hm := List.all_eq_true.mp cutoffs sl h
  have hb := hc sl h
  obtain ⟨U,a,br⟩ := sl
  cases br with
  | posEndpoint => exact hb
  | zeroEndpoint =>
    have hu : U = 768 := of_decide_eq_true hm
    refine ⟨?_,hb⟩
    rw [hu,Rat.cast_ofNat]
    exact direct

theorem bridge (hi : InteriorChecks) (ht : TailChecks) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  ⟨profile_nonneg, profile_integral.1, interior hi, tail ht, small, budget⟩

variable {N : ℕ}

theorem exchange (hi : InteriorChecks) (ht : TailChecks) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  s7_global_exchange_bound_real γ (bridge hi ht) hρ

theorem unpolarized (hi : InteriorChecks) (ht : TailChecks) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  s7_unpolarized_exchange_bound γ (bridge hi ht) hρ

theorem thresholds :
    C / 2 ^ (1 / 3 : ℝ) < 867 / 1000 ∧
    C / (3 / 4 * (6 / Real.pi) ^ (1 / 3 : ℝ)) < 1174 / 1000 ∧
    (C / 2 ^ (1 / 3 : ℝ)) / (3 / 4 * (3 / Real.pi) ^ (1 / 3 : ℝ)) < 1174 / 1000 := by
  rw [s7_dirac_enhancement_eq]
  exact ⟨targets.1.trans (by norm_num), targets.2.trans (by norm_num),
    targets.2.trans (by norm_num)⟩

end Stage7C
