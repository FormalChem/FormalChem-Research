module

public import FormalChemResearch.FancherHorowitz.Families

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Finset Relation
open scoped Classical
noncomputable section
variable {n k : ℕ}

theorem connected_hub {G : Fin n → Fin n → Prop} (s : Fin n)
    (sym : ∀ ⦃x y⦄, G x y → G y x) (reach : ∀ x, ReflTransGen G s x)
    (x y : Fin n) : ReflTransGen G x y := by
  apply ReflTransGen.trans _ (reach y)
  have h := reach x
  induction h with
  | refl => exact .refl
  | tail _ g ih => exact ih.head (sym g)

abbrev ThetaLabels (a : Fin k → ℕ) := Option (Option (Σ i, Fin (a i - 1)))
abbrev thetaOrder (a : Fin k → ℕ) := 2 + ∑ i, (a i - 1)

namespace Theta
variable (a : Fin k → ℕ)

def label : ThetaLabels a ≃ Fin (thetaOrder a) :=
  Fintype.equivFinOfCardEq (by simp [ThetaLabels,thetaOrder,Fintype.card_sigma]; omega)

def point (i : Fin k) (j : ℕ) : Fin (thetaOrder a) :=
  label a (if h : 0 < j ∧ j < a i then some (some ⟨i,⟨j-1,by omega⟩⟩)
    else if j = 0 then none else some none)

theorem at_internal {i r : Fin k} {j : ℕ} {t : Fin (a r - 1)}
    (h : point a i j = label a (some (some ⟨r,t⟩))) : i = r ∧ j = t.val + 1 := by
  unfold point at h
  have e := (label a).injective h
  split at e
  · simp only [Option.some.injEq,Sigma.mk.injEq] at e
    obtain ⟨rfl,h⟩ := e
    have g := congrArg Fin.val (eq_of_heq h)
    simp only at g
    exact ⟨rfl,by omega⟩
  split at e <;> simp at e

theorem step (i : Fin k) (j : ℕ) : j < a i → point a i j ≠ point a i (j+1) := by
  intro hj h
  by_cases hz : j = 0
  · subst j
    simp [point] at h
    split at h <;> contradiction
  have h' : point a i j = label a (some (some ⟨i,⟨j-1,by omega⟩⟩)) := by
    simp [point,show 0 < j by omega,hj]
  have he := (at_internal a (h.symm.trans h')).2
  simp only at he
  omega
end Theta

open Theta

def generalizedThetaGraph (a : Fin k → ℕ) (x y : Fin (thetaOrder a)) :=
  ∃ i j, j < a i ∧ ((x = point a i j ∧ y = point a i (j+1)) ∨
    (y = point a i j ∧ x = point a i (j+1)))

theorem theta_symm {a : Fin k → ℕ} {x y} (h : generalizedThetaGraph a x y) :
    generalizedThetaGraph a y x := by
  obtain ⟨i,j,h,g⟩ := h
  exact ⟨i,j,h,g.symm⟩

theorem theta_loopless (a : Fin k → ℕ) (x) : ¬ generalizedThetaGraph a x x := by
  rintro ⟨i,j,h,g|g⟩ <;> exact step a i j h (g.1.symm.trans g.2)

theorem theta_connected (hk : 1 ≤ k) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∀ x y, ReflTransGen (generalizedThetaGraph a) x y := by
  apply connected_hub (label a none) (fun {_ _} => theta_symm)
  have reach (i) (j : ℕ) (h : j ≤ a i) :
      ReflTransGen (generalizedThetaGraph a) (label a none) (point a i j) := by
    induction j with
    | zero => simp [point,ReflTransGen.refl]
    | succ j ih => exact (ih (by omega)).tail ⟨i,j,h,.inl ⟨rfl,rfl⟩⟩
  intro x
  obtain ⟨_|(_|⟨i,t⟩),rfl⟩ := (label a).surjective x
  · exact .refl
  · let i : Fin k := ⟨0,hk⟩
    simpa [point,Nat.ne_of_gt (ha i)] using reach i (a i) le_rfl
  have ht : t.val+1 < a i := by omega
  simpa [point,ht] using reach i (t.val+1) ht.le

theorem theta_minorFree (a : Fin k → ℕ) :
    NoK4Minor (underlyingUndir (generalizedThetaGraph a)) := by
  apply noMinor_twoPoles (label a none) (label a (some none)) (fun {_ _} => theta_symm)
  intro x hp hq
  obtain ⟨_|(_|⟨i,t⟩),rfl⟩ := (label a).surjective x
  · contradiction
  · contradiction
  refine le_trans (b := ({point a i t.val, point a i (t.val+2)} : Finset _).card) ?_ card_le_two
  apply card_le_card
  intro y hy
  obtain ⟨_,z,hz,r,j,_,g⟩ := mem_exits.mp hy
  rw [mem_singleton.mp hz] at g
  rcases g with ⟨e,rfl⟩|⟨rfl,e⟩
  · obtain ⟨rfl,rfl⟩ := at_internal a e.symm
    exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨rfl,h⟩ := at_internal a e.symm
  rw [Nat.succ.inj h]
  exact mem_insert_self _ _

theorem conjectures_generalizedTheta (hk : 2 ≤ k) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i)
    [DecidableRel (generalizedThetaGraph a)] (W : Fin (thetaOrder a) → Fin (thetaOrder a) → ℝ)
    (hw : ∀ i j, generalizedThetaGraph a i j → 0 < W i j) : AllHulls (generalizedThetaGraph a) W :=
  allHulls_minorFree (theta_loopless a) (theta_connected (by omega) a ha) (theta_minorFree a) W hw

theorem conjectureADom_generalizedTheta (hk : 2 ≤ k) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i)
    [DecidableRel (generalizedThetaGraph a)] (W : Fin (thetaOrder a) → Fin (thetaOrder a) → ℝ)
    (hw : ∀ i j, generalizedThetaGraph a i j → 0 < W i j) : StrictHull (generalizedThetaGraph a) W :=
  (conjectures_generalizedTheta hk a ha W hw).1

theorem conjectures_theta_spanning_subgraph (a : Fin k → ℕ)
    {G : Fin (thetaOrder a) → Fin (thetaOrder a) → Prop} [DecidableRel G]
    (sub : ∀ i j, G i j → generalizedThetaGraph a i j) (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin (thetaOrder a) → Fin (thetaOrder a) → ℝ) (hw : ∀ i j, G i j → 0 < W i j) :
    AllHulls G W :=
  allHulls_minorFree (fun i h => theta_loopless a i (sub i i h)) hc
    (noK4Minor_of_subgraph (theta_minorFree a) (fun i j g => ⟨g.1,g.2.imp (sub i j) (sub j i)⟩)) W hw

abbrev K2k (k : ℕ) := generalizedThetaGraph (fun _ : Fin k => 2)

theorem conjectures_K2k (hk : 2 ≤ k) [DecidableRel (K2k k)]
    (W : Fin (thetaOrder (fun _ : Fin k => 2)) → Fin (thetaOrder (fun _ : Fin k => 2)) → ℝ)
    (hw : ∀ i j, K2k k i j → 0 < W i j) : AllHulls (K2k k) W :=
  conjectures_generalizedTheta hk _ (fun _ => by decide) W hw

end
end FormalChemResearch.FancherHorowitz.FiniteGraph
