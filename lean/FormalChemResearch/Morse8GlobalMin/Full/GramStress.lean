module

public import FormalChemResearch.Morse8GlobalMin.Full.GramLine
public import FormalChemResearch.Morse8GlobalMin.Full.Physical

@[expose] public section


/-! A graph bound obtained by summing several squared coordinate contrasts.
The search vectors may be arbitrary integers with vanishing sum. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1500000

abbrev Family (N : ℕ) := List (Fin N → ℤ)
abbrev Weights := Family 8
variable {N : ℕ}
def crossTerm (vs : Family N) (e : EdgePair N) :=
  (vs.map fun v => v e.1*v e.2).sum

def balanced (vs : Family N) := vs.all fun v => decide (∑ i, v i = 0)

theorem cross_nonpos (X : Config 3 N) (vs : Family N) (h : balanced vs = true) :
    ∑ e ∈ unorderedPairs N, (crossTerm vs e:ℝ)*sqDist X e.1 e.2 ≤ 0 := by
  induction vs with
  | nil => simp [crossTerm]
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := Bool.and_eq_true_iff.mp h
    have hv' : ∑ i, (v i:ℝ) = 0 := by exact_mod_cast of_decide_eq_true hv
    have ht := ih hvs
    have he (e : EdgePair N) : crossTerm (v::vs) e = v e.1*v e.2 + crossTerm vs e := by
      simp [crossTerm]
    simp only [he,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib]
    rw [stress_identity X (fun i => (v i:ℝ)) hv']
    exact add_nonpos (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ht

structure GramStress where
  mask : ℕ
  vectors : Weights

def GramStress.mark (g : GramStress) (e : Pair) : Bool :=
  g.mask.testBit (edgeIndex e)
def GramStress.value (g : GramStress) :=
  ∑ e ∈ unorderedPairs 8, scoreZ (crossTerm g.vectors e) (g.mark e)
def GramStress.check (g : GramStress) : Bool :=
  balanced g.vectors &&
    decide (∀ e ∈ unorderedPairs 8, scoreOK (crossTerm g.vectors e) (g.mark e) = true) &&
    decide (-2204290079*gramDen < 1000*g.value)

theorem GramStress.sound (g : GramStress) (ok : g.check = true)
    (hc : gramBox.covered gramCheck) (X : Shape) (hx : Physical g.mask X) :
    (target:ℝ) < E X := by
  obtain ⟨h,hv⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hz,he⟩ := Bool.and_eq_true_iff.mp h
  have hd (e : Pair) (ho : e ∈ unorderedPairs 8) :
      (scoreZ (crossTerm g.vectors e) (g.mark e):ℝ) ≤
        100000*(gramDen:ℝ)*tilted (3/10) (morseDistance X e.1 e.2) +
        2500*((crossTerm g.vectors e:ℝ)*sqDist X e.1 e.2) := by
    have hw : g.mark e = true ↔ -(3/10) ≤ morsePair 3 (morseDistance X e.1 e.2) := by
      have hm : e ∈ graph g.mask ↔ g.mark e = true := by
        rw [graph,Finset.mem_filter,and_iff_right ho]
        rfl
      rw [← hm,← hx.graph_eq,weak,weakPairs,Finset.mem_filter,and_iff_right ho]
      rfl
    have ht := gram_score (of_decide_eq_true he e ho) hc
      (hx.separated _ _ (ne_of_lt (Finset.mem_filter.mp ho).2)) hw
    rw [show morseDistance X e.1 e.2^2 = sqDist X e.1 e.2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at ht
    exact ht
  have hh := Finset.sum_le_sum hd
  have ht : (∑ e ∈ unorderedPairs 8, tilted (3/10) (morseDistance X e.1 e.2)) = E X := by
    unfold tilted
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, morse_stationary_virial_zero
      (by norm_num : (0:ℝ) < 3) X hx.free hx.stationary, mul_zero, sub_zero]
    rfl
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht,← Int.cast_sum] at hh
  have hi := (Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hv)
  change (g.value:ℝ) ≤ _ at hh
  unfold gramDen at hi hh
  unfold target
  push_cast at hi hh ⊢
  linarith only [hi,hh,cross_nonpos X g.vectors hz]

theorem physical_of_rename {X : Shape} {m : ℕ} (hf : CollisionFree X)
    (hs : Stationary E X) (hu : E X ≤ target) (hx : Separated X)
    (p : Perm) (he : (weak X).image (rename p) = graph m) :
    Physical m (relabel p.symm X) := by
  have hr : congruent X (relabel p.symm X) := by
    refine ⟨p.symm,⟨1,0⟩,?_⟩
    ext i j
    simp [RigidMotion.act,GeneralRigidityUniqueness.translate]
  have hy : CollisionFree (relabel p.symm X) := fun _ _ hn => hf _ _ (p.symm.injective.ne hn)
  have hs' : Stationary E (relabel p.symm X) := by
    apply (stationary_iff_loads _ hy).mpr
    intro i a
    exact (Equiv.sum_comp p.symm (fun j => gamma X (p.symm i) j * (X (p.symm i) a-X j a))).trans
      ((stationary_iff_loads X hf).mp hs (p.symm i) a)
  have hu' := (invariant _ _ hr).symm.trans_le hu
  exact ⟨hy,hs',hu',fun _ _ hn => hx _ _ (p.symm.injective.ne hn),
    (relabel_weak p X).trans he⟩

theorem gram_graph_excluded (g : GramStress) (ok : g.check = true)
    (hc : gramBox.covered gramCheck) (X : Shape) (hf : CollisionFree X)
    (hs : Stationary E X) (hu : E X ≤ target) (hx : Separated X)
    (p : Perm) (he : (weak X).image (rename p) = graph g.mask) : False := by
  have h := physical_of_rename hf hs hu hx p he
  exact (not_lt_of_ge h.cap) (g.sound ok hc _ h)

end Morse8
