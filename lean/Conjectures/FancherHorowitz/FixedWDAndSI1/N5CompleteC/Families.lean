import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Census

/-! A chart subtracts one outgoing datum at each vertex. At most three
free data remain. A common integral exposing vector on these coordinates
certifies each family independently of the polynomial certificates. -/

open Finset
namespace FancherHorowitz.FixedWDAndSI1.N5
abbrev K := Fin 3
abbrev Mat := V → K → ℤ

structure Chart where
  base : V → V
  free : K → Edge

def Chart.Valid (c : Chart) (es : List Edge) : Prop :=
  (∀ k l, c.free k = c.free l → k = l) ∧
  (∀ k, c.base (c.free k).1 ≠ (c.free k).2) ∧
  ∀ a b, graph es a b → c.base a = b ∨ ∃ k, c.free k = (a,b)

instance (c : Chart) (es) : Decidable (c.Valid es) := by unfold Chart.Valid; infer_instance

def Chart.col (c : Chart) (r : V) (p : V → V) (k : K) : ℤ :=
  if (c.free k).1 ≠ r ∧ p (c.free k).1 = (c.free k).2 then 1 else 0

def five {α : Type} (a b c d e : α) (i : V) : α :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

def three {α : Type} (a b c : α) (i : K) : α :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c

def options (es : List Edge) (r a : V) : List V :=
  if a = r then [r] else (es.filter fun e => e.1 == a).map Prod.snd

def candidates (es : List Edge) (r : V) : List (V → V) :=
  (options es r 0).flatMap fun a =>
  (options es r 1).flatMap fun b =>
  (options es r 2).flatMap fun c =>
  (options es r 3).flatMap fun d =>
  (options es r 4).map fun e => five a b c d e

private theorem mem_candidates {es : List Edge} {r : V} (T : RootedTree (graph es) r) :
    T.parent ∈ candidates es r := by
  have ho (i) : T.parent i ∈ options es r i := by
    by_cases h : i = r
    · simp [options, h, T.root_fixed]
    simp only [options, ite_eq_right h, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(i,T.parent i), ⟨T.valid_edge i h, rfl⟩, rfl⟩
  simp only [candidates, List.mem_flatMap, List.mem_map]
  exact ⟨_,ho 0,_,ho 1,_,ho 2,_,ho 3,_,ho 4, by funext i; fin_cases i <;> rfl⟩

def reaches (r : V) (p : V → V) : Bool :=
  decide (∀ i, p (p (p (p (p i)))) = r)

def Chart.score (c : Chart) (w : K → ℤ) (r : V) (p : V → V) : ℤ :=
  c.col r p 0 * w 0 + (c.col r p 1 * w 1 + c.col r p 2 * w 2)

structure Witness where
  code : V → Nat
  normal : K → ℤ

def Witness.parent (f : Witness) (r : V) := digit (f.code r)

def Witness.check (f : Witness) (es : List Edge) (c : Chart) : Bool :=
  decide (∀ r, f.parent r r = r ∧ (∀ i, i ≠ r → graph es i (f.parent r i)) ∧
    reaches r (f.parent r) ∧
    (candidates es r).all fun p => !(reaches r p) ||
      decide (c.score f.normal r p < c.score f.normal r (f.parent r)) ||
      decide (∀ i, p i = f.parent r i))

def Witness.mat (f : Witness) (c : Chart) : Mat := fun r => c.col r (f.parent r)

noncomputable section

def liftData (c : Chart) (d : K → ℝ) (e : Edge) : ℝ :=
  ∑ k, if c.free k = e then d k else 0

theorem factor (c : Chart) (d : K → ℝ) {G : Graph} (α : TreeFamily G) (r : V) :
    G_factor (liftData c d) α r = ∑ k, (c.col r (α r).parent k : ℝ) * d k := by
  simp only [G_factor, liftData, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single (c.free k)]
  · simp [M_mat, RootedTree.usesEdge, Chart.col]
  · intro e _ he
    simp [Ne.symm he]
  · simp

theorem Witness.sound {es : List Edge} {c : Chart} (f : Witness) (h : f.check es c) :
    ∃ α : TreeFamily (graph es), IsUniquelyConstructable _ α ∧
      ∀ r, (α r).parent = f.parent r := by
  unfold check at h
  rw [decide_eq_true_eq] at h
  let α : TreeFamily (graph es) := fun r =>
    ⟨f.parent r, (h r).1, (h r).2.1, of_decide_eq_true (h r).2.2.1⟩
  refine ⟨α, ?_, fun _ => rfl⟩
  let w := liftData c (fun k => (f.normal k : ℝ))
  have hs (β : TreeFamily (graph es)) (r) :
      treeScore w (β r) = (c.score f.normal r (β r).parent : ℝ) := by
    change cutTreeScore (β r) w = _
    rw [← G_factor_eq_cutTreeScore, factor]
    simp [Chart.score, K, Fin.sum_univ_succ]
  have hm : ∀ r (T : RootedTree (graph es) r), T ≠ α r →
      treeScore w T < treeScore w (α r) := by
    intro r T hn
    have ht := List.all_eq_true.mp (h r).2.2.2 _ (mem_candidates T)
    have hr : reaches r T.parent := decide_eq_true (T.reaches_root)
    simp only [hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at ht
    have lt := ht.resolve_right (fun eq => hn (RootedTree.ext (funext eq)))
    let β := Function.update α r T
    rw [← show β r = T from Function.update_self _ _ _, hs, hs]
    dsimp [β,α]
    rw [Function.update_self]
    exact_mod_cast lt
  intro τ he
  by_contra hn
  exact (ne_of_lt ((strict_family_iff_per_root w α).mpr hm τ hn)) (congrArg _ he)

end
end FancherHorowitz.FixedWDAndSI1.N5
