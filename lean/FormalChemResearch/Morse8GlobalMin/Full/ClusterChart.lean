module

public import FormalChemResearch.Morse8GlobalMin.Full.Diameter
public import FormalChemResearch.Morse8GlobalMin.Full.Band

@[expose] public section


/-! Energy lower bounds throughout the small archived critical boxes.
The chart enclosures are independent of any assertion that a global
minimizer belongs to a particular box. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxHeartbeats 1000000

abbrev SmallChart (n : ℕ) := Fin n → Fin 3 → Band
variable {n : ℕ}

def SmallChart.fits (b : SmallChart n) (X : Config 3 n) :=
  ∀ i a, (b i a).holds (X i a)

def edgeBand (b : SmallChart n) (i j : Fin n) :=
  bandSum fun a => (b i a-b j a)*(b i a-b j a)

def chartPairOK (q r : Band) : Prop :=
  0 ≤ r.hi ∧ r.lo^2 ≤ q.lo ∧ q.hi ≤ r.hi^2 ∧
    |3*(1-r.lo)| ≤ 8 ∧ |3*(1-r.hi)| ≤ 8

instance (q r : Band) : Decidable (chartPairOK q r) := by unfold chartPairOK; infer_instance

noncomputable def chartFloor (r : Band) : ℤ := (dyadic 64 (pairRange 12 r.lo r.hi)).1

noncomputable def chartTest (b : SmallChart n) (ranges : Fin n → Fin n → Band) (l : ℚ) :=
  decide ((∀ e ∈ unorderedPairs n, chartPairOK (edgeBand b e.1 e.2) (ranges e.1 e.2)) ∧
    l ≤ ((∑ e ∈ unorderedPairs n, chartFloor (ranges e.1 e.2) : ℤ):ℚ) / 2^64)

theorem small_chart_lower (b : SmallChart n) (ranges : Fin n → Fin n → Band)
    (l : ℚ) (h : chartTest b ranges l = true) (X : Config 3 n) (hx : b.fits X) :
    (l:ℝ) ≤ morseEnergy 3 3 n X := by
  obtain ⟨hbox,hl⟩ := of_decide_eq_true h
  have hh := (Rat.cast_le (K := ℝ)).mpr hl
  push_cast at hh
  rw [Finset.sum_div] at hh
  refine hh.trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨hu,ha,hb,he₁,he₂⟩ := hbox e he
  have hd : (edgeBand b e.1 e.2).holds (sqDist X e.1 e.2) := by
    apply sum_holds
    intro a
    rw [pow_two]
    have hp := (hx e.1 a).sub (hx e.2 a)
    exact hp.mul hp
  let r := ranges e.1 e.2
  have hr : r.holds (morseDistance X e.1 e.2) :=
    ⟨Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast ha) hd.1),
      Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hu, hd.2.trans (by exact_mod_cast hb)⟩⟩
  exact (dyadic_sound 64 _ _ (pairRange_sound 12 _ _ he₁ he₂ _ hr)).1

def ChartLocalization (b : SmallChart n) (l r d : ℚ) (P : Config 3 n → Prop) :=
  ∀ X, CollisionFree X → GeneralRigidityUniqueness.Stationary (morseEnergy 3 3 n) X →
    morseEnergy 3 3 n X ≤ l →
    (∀ i j, i ≠ j → (r:ℝ) < morseDistance X i j ∧ morseDistance X i j < d) →
    P X → ∃ Y, GeneralRigidityUniqueness.congruent X Y ∧ b.fits Y

theorem local_to_stationary {b : SmallChart n} {l r d : ℚ} {P : Config 3 n → Prop}
    (floor : ∀ X, b.fits X → (l:ℝ) ≤ morseEnergy 3 3 n X)
    (diam : ∀ X, morseEnergy 3 3 n X ≤ l → ∀ i j, i ≠ j → morseDistance X i j < d)
    (loc : ChartLocalization b l r d P) : StationaryCase n l r P := by
  intro X hf hs hu hr hp
  obtain ⟨Y,hy,hb⟩ := loc X hf hs hu (fun i j hn => ⟨hr _ _ hn,diam X hu i j hn⟩) hp
  rw [cluster_invariant n X Y hy]
  exact floor _ hb

end Morse8
