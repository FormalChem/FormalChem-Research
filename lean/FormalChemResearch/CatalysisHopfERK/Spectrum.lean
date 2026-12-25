module

public import Chemlib.Dynamics.LinearSystems
public import FormalChem.Foundations.Gershgorin

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open FormalChem.Foundations.Gershgorin
set_option maxHeartbeats 4000000

variable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)

/-- The row interval bounds can come from any enclosure of a similarity transform. -/
theorem interval_counts (S : Finset (Fin m)) (L H B : Fin m → ℝ)
    (hl : ∀ i, L i ≤ (A i i).re) (hh : ∀ i, (A i i).re ≤ H i)
    (hb : ∀ i, rowRadius A i ≤ B i)
    (pos : ∀ i ∈ S, B i < L i) (neg : ∀ i ∉ S, H i < -B i) :
    (A.charpoly.roots.filter (fun z => 0 < z.re)).card = S.card ∧
    (∀ z ∈ A.charpoly.roots, z.re ≠ 0) ∧
    (A.charpoly.roots.filter (fun z => z.re < 0)).card = Sᶜ.card := by
  classical
  have right {z : ℂ} (h : z ∈ rowDiscs A S) : 0 < z.re := by
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp h
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have ht := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
    rw [Complex.sub_re] at ht
    linarith [hl i, hb i, pos i hi]
  have left {z : ℂ} (h : z ∈ rowDiscs A Sᶜ) : z.re < 0 := by
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp h
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have ht := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).2
    rw [Complex.sub_re] at ht
    linarith [hh i, hb i, neg i (Finset.mem_compl.mp hi)]
  have dis : Disjoint (rowDiscs A S) (rowDiscs A Sᶜ) :=
    Set.disjoint_left.mpr fun _ h k => (right h).not_ge (left k).le
  have cover (z : ℂ) (hz : z ∈ A.charpoly.roots) : z ∈ rowDiscs A S ∨ z ∈ rowDiscs A Sᶜ := by
    obtain ⟨i,hi⟩ := root_mem_row_disc (A := A) (Polynomial.isRoot_of_mem_roots hz)
    by_cases h : i ∈ S
    · exact .inl (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr h,hi⟩)
  refine ⟨?_, fun z hz => (cover z hz).elim (fun h => (right h).ne') (fun h => (left h).ne), ?_⟩
  · rw [← separated_row_discs_count A S dis]
    apply congrArg Multiset.card
    apply Multiset.filter_congr
    intro z hz
    exact ⟨fun h => (cover z hz).resolve_right fun k => h.not_ge (left k).le, right⟩
  · rw [← separated_row_discs_count A Sᶜ (by rwa [compl_compl, disjoint_comm])]
    apply congrArg Multiset.card
    apply Multiset.filter_congr
    intro z hz
    exact ⟨fun h => (cover z hz).resolve_left fun k => h.not_ge (right k).le, left⟩

def IndexOne (J : Matrix (Fin 9) (Fin 9) ℂ) : Prop :=
  (J.charpoly.roots.filter (fun z => 0 < z.re)).card = 1 ∧
  (∀ z ∈ J.charpoly.roots, z.re ≠ 0) ∧
  (J.charpoly.roots.filter (fun z => z.re < 0)).card = 8

theorem indexOne_of_row_bounds (J : Matrix (Fin 9) (Fin 9) ℂ) (k : Fin 9)
    (h : rowRadius J k < (J k k).re)
    (hs : ∀ i, i ≠ k → (J i i).re < -rowRadius J i) : IndexOne J := by
  have count := interval_counts J {k} (fun i => (J i i).re) (fun i => (J i i).re)
    (rowRadius J) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun i hi => by
      obtain rfl := Finset.mem_singleton.mp hi
      exact h) (fun i hi => hs i (by simpa using hi))
  simpa [IndexOne, Finset.card_compl] using count

open Chemlib.Dynamics Chemlib.Dynamics.LinearSystems in
theorem stable_linear_of_row_bounds (J : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i, (complexify J i i).re < -rowRadius (complexify J) i) :
    LocallyAsymptoticallyStableWithin Set.univ J.mulVec 0 := by
  apply (asymptoticallyStable_iff_spectrum J).mpr
  intro z hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have eq : (complexify J).mulVec v = z • v := hv.apply_eq_smul
  obtain ⟨i,hi⟩ := gershgorin_row eq hv.2
  have ht := (abs_le.mp ((Complex.abs_re_le_norm _).trans hi)).2
  rw [Complex.sub_re] at ht
  linarith [h i]

end CatalysisHopfERK.ERK
