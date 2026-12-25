module

public import FormalChemResearch.CatalysisHopfERK.Planar

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]
  {N : ReactionNetwork (Fin 2) C R} {f r o : R} {a b : ℕ}

def elasticity (N : ReactionNetwork (Fin 2) C R) (g : R → ℝ) (i j : Fin 2) :=
  ∑ t, g t * (N.complexVec (N.source t) j : ℝ) * N.rxnVec t i

theorem Motif.components (h : Motif N f r o a b) (g : R → ℝ) :
    (∑ i, g i*N.rxnVec i 1) = g f - g r - g o ∧
    elasticity N g 0 1 = a*g r + b*g o ∧
    elasticity N g 1 0 = a*g f ∧
    elasticity N g 1 1 = -(g r + g o) := by
  have reduce (F : R → ℝ) (hh : ∀ i, i ≠ f → i ≠ r → i ≠ o → F i = 0) :
      ∑ i, F i = F f + (F r + F o) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({f,r,o} : Finset R))
      (by intro i _ hn; simp at hn; exact hh i hn.1 hn.2.1 hn.2.2)]
    simp [h.fr,h.fo,h.ro]
  unfold elasticity
  refine ⟨?_,?_,?_,?_⟩ <;> rw [reduce]
  all_goals first
    | (intro i hf hr ho; obtain ⟨s,t⟩ := h.others i hf hr ho; simp [ReactionNetwork.rxnVec,s,t])
    | (norm_num [ReactionNetwork.rxnVec,h.forward,h.intermediate,h.reverse,h.back,h.output,h.product]
       ; ring)

def extendFlow (r : R) (g : {i // i ≠ r} → ℝ) (i : R) :=
  if e : i ≠ r then g ⟨i,e⟩ else 0

theorem sum_deleted (r : R) (g : R → ℝ) (h : g r = 0) :
    (∑ i : {i // i ≠ r}, g i.val) = ∑ i, g i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne g r,h,zero_add]

theorem deleted_entry (N : ReactionNetwork (Fin 2) C R) (r : R) (k : Rates {i // i ≠ r})
    (x : V2) (i j : Fin 2) :
    massActionJac (omitChannel N r) k x i j * x j =
    elasticity N (extendFlow r (flow (omitChannel N r) k x)) i j := by
  rw [planar_entry]
  unfold elasticity
  rw [← sum_deleted r _ (by simp [extendFlow])]
  apply Finset.sum_congr rfl
  intro t _
  simp only [extendFlow,dite_eq_left t.property]
  rfl

theorem cooperative (J : M2) (h : 0 ≤ J 0 1) (g : 0 ≤ J 1 0) :
    0 ≤ J.trace^2 - 4*J.det ∧ ¬ Pair J.charpoly := by
  have hd : 0 ≤ J.trace^2 - 4*J.det := by
    rw [trace_fin_two,det_fin_two]
    nlinarith [sq_nonneg (J 0 0 - J 1 1),mul_nonneg h g]
  refine ⟨hd,fun hp => ?_⟩
  have eq : J.charpoly = mono2 (-J.trace) J.det := by
    rw [charpoly_fin_two]; simp [mono2]; ring
  rw [eq] at hp
  obtain ⟨t,d⟩ := pair_quadratic hp
  nlinarith

theorem Motif.spectrum (h : Motif N f r o a b) {g : R → ℝ} (hg : ∀ i, 0 ≤ g i)
    {J : M2} {x : V2} (hx : IsPos x) (e : ∀ i j, J i j*x j = elasticity N g i j) :
    0 ≤ J.trace^2 - 4*J.det ∧ ¬ Pair J.charpoly := by
  obtain ⟨_,h1,h2,_⟩ := h.components g
  apply cooperative
  · apply nonneg_of_mul_nonneg_left _ (hx 1)
    rw [e,h1]
    exact add_nonneg (mul_nonneg (by positivity) (hg r)) (mul_nonneg (by positivity) (hg o))
  · apply nonneg_of_mul_nonneg_left _ (hx 0)
    rw [e,h2]
    exact mul_nonneg (by positivity) (hg f)

theorem two_species_full (h : Motif N f r o a b) {k : Rates R} {x : V2}
    (hk : PosRates k) (hx : IsPos x) :
    let J := massActionJac N k x
    0 ≤ J.trace^2 - 4*J.det ∧ ¬ Pair J.charpoly :=
  h.spectrum (fun i => (flow_pos N hk hx i).le) hx (planar_entry N k x)

theorem two_species_deleted (h : Motif N f r o a b) {k : Rates {i // i ≠ r}} {x : V2}
    (hk : PosRates k) (hx : IsPos x) :
    let J := massActionJac (omitChannel N r) k x
    0 ≤ J.trace^2 - 4*J.det ∧ ¬ Pair J.charpoly := by
  apply h.spectrum _ hx (deleted_entry N r k x)
  intro i
  unfold extendFlow
  split
  · exact (flow_pos _ hk hx _).le
  · exact le_rfl

end CatalysisHopfERK.FeliuKaihnsa
