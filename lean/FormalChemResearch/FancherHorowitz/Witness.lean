module

public import FormalChemResearch.FancherHorowitz.Certificates.G5
public import FormalChemResearch.FancherHorowitz.Defs

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.G5
open Finset

def weight (p : List Nat) : Nat :=
  (if p[0]? == some 1 then 2 else 1) * (if p[1]? == some 2 then 2 else 1) *
    (if p[3]? == some 4 then 2 else 1)

def hit (p : List Nat) (a b : Nat) : Nat := if a != b && p[a]? == some b then 1 else 0

def marginal (r a b : Nat) : ℚ :=
  let ts := rows graph r
  ((ts.map fun x => weight x.1 * hit x.1 a b).sum : ℚ) /
    (ts.map fun x => weight x.1).sum

def allFamilies : List (List Row) :=
  ((List.range 5).map (rows graph)).foldr (fun row fs =>
    row.flatMap fun x => fs.map (x :: ·)) [[]]

def signature (f : List Row) := (f.map Prod.snd).sum

def uniqueRows : List (List Row) :=
  allFamilies.filter fun f => (allFamilies.filter fun g => signature g == signature f).length == 1

def entry (f : List Row) (r a b : Nat) : ℚ := hit (f[r]?.getD ([],0)).1 a b

abbrev Array3 (K : Type) := Nat → Nat → Nat → K

def sep {K : Type} [Ring K] (X : Array3 K) : K :=
  (X 4 0 2 - X 1 0 2) + (X 1 3 4 - X 0 3 4) +
    (X 2 1 2 - X 0 1 2) + (X 2 3 0 - X 0 3 0)

theorem gap_exact : sep marginal = 1438 / 1425 ∧ (sep marginal - 1) / 5 = 13 / 7125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem enumeration : allFamilies.length = 280 ∧ uniqueRows.length = 12 ∧
    uniqueRows.all (fun f => decide (sep (entry f) ≤ 1)) = true := by
  decide +kernel

noncomputable def liftQ (X : Array3 ℚ) : Array3 ℝ := fun r a b => X r a b

theorem separator (X : Array3 ℚ) : sep (liftQ X) = ((sep X : ℚ) : ℝ) := by
  simp [liftQ, sep]

theorem no_centered_mixture {I : Type} [Fintype I] (f : I → List Row)
    (hf : ∀ i, f i ∈ uniqueRows) (θ : I → ℝ) (hp : ∀ i, 0 ≤ θ i) (hn : ∑ i, θ i = 1) :
    ¬ ∀ r a b, liftQ marginal r a b - liftQ marginal 0 a b =
      ∑ i, θ i * (liftQ (entry (f i)) r a b - liftQ (entry (f i)) 0 a b) := by
  intro h
  have bound (i : I) : sep (liftQ (entry (f i))) ≤ 1 := by
    rw [separator]
    have hi := of_decide_eq_true (List.all_eq_true.mp enumeration.2.2 _ (hf i))
    exact_mod_cast hi
  have eq : sep (liftQ marginal) = ∑ i, θ i * sep (liftQ (entry (f i))) := by
    unfold sep
    rw [show liftQ marginal 4 0 2 - liftQ marginal 1 0 2 =
      (liftQ marginal 4 0 2 - liftQ marginal 0 0 2) -
      (liftQ marginal 1 0 2 - liftQ marginal 0 0 2) by ring]
    rw [h, h, h, h, h, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have le : sep (liftQ marginal) ≤ 1 := by
    rw [eq, ← hn]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (bound i)
  rw [separator, gap_exact.1] at le
  norm_num at le

theorem no_mixture {I : Type} [Fintype I] (f : I → List Row)
    (hf : ∀ i, f i ∈ uniqueRows) (θ : I → ℝ) (hp : ∀ i, 0 ≤ θ i) (hn : ∑ i, θ i = 1) :
    ¬ ∀ r a b, liftQ marginal r a b = ∑ i, θ i * liftQ (entry (f i)) r a b := by
  intro h
  apply no_centered_mixture f hf θ hp hn
  intro r a b
  simp only [h, mul_sub, sum_sub_distrib]

end FormalChemResearch.FancherHorowitz.Certificates.G5
