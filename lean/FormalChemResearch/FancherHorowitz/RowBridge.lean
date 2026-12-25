module

public import FormalChemResearch.FancherHorowitz.Rows

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Chemlib.Foundations.MatrixTree Finset Relation
open scoped Classical

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]

abbrev Label := {e : Fin N × Fin N // G e.1 e.2 ∧ e.1 ≠ e.2}
def network : Graph (Fin N) (Label G) := ⟨fun e => e.val.1, fun e => e.val.2⟩
omit [DecidableRel G] in
theorem loopless (e : Label G) : (network G).tail e ≠ (network G).head e := e.property.2

variable {G} {r : Fin N}

def Row.edges (T : Row G r) : Finset (Label G) := univ.filter fun e => T.usesEdge e.val

theorem Row.mem (T : Row G r) (e : Label G) :
    e ∈ T.edges ↔ e.val.1 ≠ r ∧ T.parent e.val.1 = e.val.2 := by
  simp [edges,usesEdge]

theorem Row.describe (T : Row G r) : Describes (network G) r T.edges T.parent := by
  refine ⟨T.root_fixed, fun e h => (T.mem e).mp h, fun i hi => ?_⟩
  have hne : i ≠ T.parent i := fun h => hi (T.legal.1.only h.symm)
  let a : Label G := ⟨(i,T.parent i),T.valid_edge i hi,hne⟩
  refine ⟨a, ⟨(T.mem a).mpr ⟨hi,rfl⟩, rfl⟩, fun e he => ?_⟩
  have ht : e.val.1 = i := he.2
  exact Subtype.ext (Prod.ext ht (((T.mem e).mp he.1).2.symm.trans (congrArg T.parent ht)))

theorem Row.tree (T : Row G r) : Tree (network G) r T.edges :=
  (rooted_iff _ T.describe).mpr T.legal.1

theorem of_tree (T : Finset (Label G)) (ht : Tree (network G) r T) :
    ∃ U : Row G r, U.edges = T := by
  obtain ⟨p,hd⟩ := describe_tree _ (loopless G) ht
  have h (i : Fin N) (hi : i ≠ r) : G i (p i) := by
    obtain ⟨e,⟨he,rfl⟩,_⟩ := hd.out i hi
    rw [(hd.edge e he).2]
    exact e.property.1
  let U : Row G r := ⟨p,(rooted_iff _ hd).mp ht,h⟩
  refine ⟨U,Finset.ext fun e => (U.mem e).trans ⟨?_,fun he => hd.edge e he⟩⟩
  rintro ⟨hne,he⟩
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := hd.out _ hne
  have eq : f = e := Subtype.ext (Prod.ext hf' (((hd.edge f hf).2).symm.trans
    ((congrArg p hf').trans he)))
  exact eq ▸ hf

variable (G)

theorem trees_of_strongly_connected {G : Fin N → Fin N → Prop} [DecidableRel G] (hc : ∀ i j, ReflTransGen G i j)
    (r : Fin N) : Nonempty (Row G r) := by
  have hs : Strong (network G) := by
    apply (strong_iff_reachable _).mpr
    intro i j
    induction hc i j with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      by_cases h : a = b
      · exact h ▸ ih
      exact ih.tail ⟨⟨(a,b),hab,h⟩,rfl,rfl⟩
  obtain ⟨T,_,ht⟩ := prune _ (drains_univ _ hs r)
  exact ⟨(of_tree T ht).choose⟩

def onLabel (w : Fin N → Fin N → ℝ) (e : Label G) := w e.val.1 e.val.2

theorem mass_bridge (w : Fin N → Fin N → ℝ) (T : Row G r) :
    massOf (onLabel G w) T.edges = rowMass w T := by
  let H := network G
  unfold massOf rowMass Exchange.productScore
  apply prod_bij (fun e _ => H.tail e)
  · exact fun e he => mem_erase.mpr ⟨(T.describe.edge e he).1,mem_univ _⟩
  · exact fun e he f hf heq =>
      (T.describe.out _ (T.describe.edge f hf).1).unique ⟨he,heq⟩ ⟨hf,rfl⟩
  · intro i hi
    obtain ⟨e,⟨he,he'⟩,_⟩ := T.describe.out _ (mem_erase.mp hi).1
    exact ⟨e,he,he'⟩
  intro e he
  change w e.val.1 e.val.2 = w e.val.1 (T.parent e.val.1)
  rw [((T.mem e).mp he).2]

theorem sum_rows (f : Finset (Label G) → ℝ) (r : Fin N) :
    ∑ T : Row G r, f T.edges = ∑ T ∈ trees (network G) r, f T := by
  apply sum_bij (fun T _ => T.edges)
  · exact fun T _ => mem_filter.mpr ⟨mem_univ _,T.tree⟩
  · intro T _ U _ he
    exact Row.ext (describes_unique _ T.describe (he.symm ▸ U.describe))
  · intro T hT
    obtain ⟨U,hu⟩ := of_tree T (mem_filter.mp hT).2
    exact ⟨U,mem_univ _,hu⟩
  exact fun _ _ => rfl

theorem partition_bridge (w : Fin N → Fin N → ℝ) (r : Fin N) :
    treeSum (network G) (onLabel G w) r = partition G w r := by
  unfold treeSum
  rw [← sum_rows]
  simp [mass_bridge,partition]

theorem balFlux_stationary (w : Fin N → Fin N → ℝ) (i : Fin N) :
    ∑ j, traffic G w j i = ∑ j, traffic G w i j := by
  let v (a : Fin N) : ℝ := if a = i then 1 else 0
  let f (a : Fin N × Fin N) := partition G w a.1 * w a.1 a.2 * (v a.1 - v a.2)
  have h := kirchhoff (network G) (loopless G) (onLabel G w) v
  simp only [partition_bridge] at h
  change ∑ a : Label G, f a.val = 0 at h
  rw [← sum_subtype (univ.filter (fun a : Fin N × Fin N => G a.1 a.2 ∧ a.1 ≠ a.2))
    (by simp) f, sum_filter, Fintype.sum_prod_type] at h
  have eq (a b : Fin N) :
      (if G a b ∧ a ≠ b then f (a,b) else 0) = traffic G w a b * (v a - v b) := by
    by_cases he : a = b <;> by_cases hg : G a b <;> simp_all only [traffic, f]
    <;> simp_all
  simp only [eq, mul_sub, sum_sub_distrib, sub_eq_zero] at h
  conv_rhs at h => rw [sum_comm]
  simpa [v,mul_ite] using h.symm

end FormalChemResearch.FancherHorowitz.FiniteGraph
