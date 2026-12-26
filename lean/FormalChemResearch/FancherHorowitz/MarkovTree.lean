module

public import FormalChemResearch.FancherHorowitz.BinaryCuts
public import FormalChemResearch.FancherHorowitz.Adjoint

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E)

def Functional (H : Finset E) : Prop := ∀ a, ∃! e, e ∈ H ∧ G.tail e = a

theorem tree_rows (hl : ∀ e, G.tail e ≠ G.head e) {r : V} {T : Finset E}
    (ht : Tree G r T) (a : V) :
    (∀ e ∈ T, G.tail e = a → r ≠ a) ∧
      ∀ e ∈ T, G.tail e = a → ∀ f ∈ T, G.tail f = a → e = f := by
  have hi : Inside G {a} ∅ := by
    intro B h hn hne
    exact (hne (Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hn, fun _ hx => h hx⟩)).elim
  obtain ⟨U, hu, hs, hr, ho⟩ := repair G ht.1 hi
  have sub := ht.2 U (fun e he => (hs e he).resolve_right (notMem_empty _)) hu.1
  have out (e : E) (he : G.tail e = a) : G.head e ∉ ({a} : Set V) :=
    fun h => hl e (he.trans (Eq.symm h))
  exact ⟨fun e he h => hr e (sub he) h (out e h),
    fun e he h f hf h' => ho e (sub he) h (out e h) f (sub hf) h' (out f h')⟩

theorem augment (hl : ∀ e, G.tail e ≠ G.head e) (e : E) {T : Finset E}
    (ht : Tree G (G.tail e) T) :
    e ∉ T ∧ Functional G (insert e T) ∧ Drains G (G.tail e) (insert e T) := by
  have hn (f : E) (hf : f ∈ T) : G.tail f ≠ G.tail e :=
    fun h => (tree_rows G hl ht _).1 f hf h rfl
  refine ⟨fun he => hn e he rfl, fun a => ?_, fun C hc hr => ?_⟩
  · by_cases ha : G.tail e = a
    · exact ⟨e, ⟨mem_insert_self .., ha⟩, fun f hf =>
        (mem_insert.mp hf.1).resolve_right fun h => hn f h (hf.2.trans ha.symm)⟩
    obtain ⟨f, hf, hfa, _⟩ := ht.1 {a} (Set.singleton_nonempty _) ha
    refine ⟨f, ⟨mem_insert_of_mem hf, hfa⟩, fun g hg => ?_⟩
    have hgt := (mem_insert.mp hg.1).resolve_left fun h => ha (h ▸ hg.2)
    exact (tree_rows G hl ht a).2 g hgt hg.2 f hf hfa
  obtain ⟨f, hf, h⟩ := ht.1 C hc hr
  exact ⟨f, mem_insert_of_mem hf, h⟩

theorem delete_mark {H : Finset E} (h : Functional G H) {e : E} (he : e ∈ H)
    (hd : Drains G (G.tail e) H) : Tree G (G.tail e) (H.erase e) := by
  constructor
  · intro C hc hr
    obtain ⟨f, hf, ht, hh⟩ := hd C hc hr
    exact ⟨f, mem_erase.mpr ⟨fun h => hr (h ▸ ht), hf⟩, ht, hh⟩
  intro U hu hU f hf
  obtain ⟨hne, hf'⟩ := mem_erase.mp hf
  have hn : G.tail e ≠ G.tail f := fun hx =>
    hne ((h _).unique ⟨hf', rfl⟩ ⟨he, hx⟩)
  obtain ⟨g, hg, ht, _⟩ := hU {G.tail f} (Set.singleton_nonempty _) hn
  have eq : g = f := (h _).unique ⟨(mem_erase.mp (hu hg)).2, ht⟩ ⟨hf', rfl⟩
  exact eq ▸ hg

def marks (H : Finset E) := H.filter fun e => Drains G (G.tail e) H

/-- In a functional graph, heads and tails of all possible marks form
the same set. Closure of the image proves surjectivity without orbit lengths. -/
theorem mark_telescoping {H : Finset E} (h : Functional G H) (v : V → ℝ) :
    ∑ e ∈ marks G H, dropAcross G v e = 0 := by
  let M := marks G H
  have next (e : E) (he : e ∈ M) : ∃ f ∈ M, G.tail f = G.head e := by
    obtain ⟨f, ⟨hf, ht⟩, _⟩ := h (G.head e)
    refine ⟨f, mem_filter.mpr ⟨hf, ?_⟩, ht⟩
    intro C hc hn
    rw [ht] at hn
    by_cases ha : G.tail e ∈ C
    · exact ⟨e, (mem_filter.mp he).1, ha, hn⟩
    exact (mem_filter.mp he).2 C hc ha
  choose! σ hσ htail using next
  have onto : Set.SurjOn σ ↑M ↑M := by
    intro e he
    let C : Set V := {a | ∃ i ∈ M, G.head i = a}
    have ha : G.tail e ∈ C := by
      by_contra hn
      obtain ⟨f, hf, ⟨i, hi, ht⟩, hh⟩ := (mem_filter.mp he).2 C ⟨_, e, he, rfl⟩ hn
      have eq : f = σ i := (h _).unique ⟨hf, ht.symm⟩
        ⟨(mem_filter.mp (hσ i hi)).1, htail i hi⟩
      exact hh ⟨σ i, hσ i hi, by rw [eq]⟩
    obtain ⟨i, hi, ht⟩ := ha
    exact ⟨i, hi, (h _).unique ⟨(mem_filter.mp (hσ i hi)).1, (htail i hi).trans ht⟩
      ⟨(mem_filter.mp he).1, rfl⟩⟩
  have im : M.image σ = M := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr hσ
    exact fun _ hi => mem_image.mpr (onto hi)
  have inj : Set.InjOn σ ↑M := card_image_iff.mp (congrArg card im)
  unfold dropAcross
  rw [sum_sub_distrib, sub_eq_zero]
  symm
  exact sum_bij (fun i _ => σ i) hσ (fun _ ha _ hb he => inj ha hb he)
    (fun _ he => by obtain ⟨i, hi, hiq⟩ := onto he; exact ⟨i, hi, hiq⟩) (fun i hi => by rw [htail i hi])

variable [Fintype E]

def trees (r : V) := univ.filter (Tree G r)
def massOf (W : E → ℝ) (T : Finset E) := ∏ e ∈ T, W e
def treeSum (W : E → ℝ) (r : V) := ∑ T ∈ trees G r, massOf W T

theorem treeSum_pos (hs : Strong G) (W : E → ℝ) (hw : ∀ e, 0 < W e) (r : V) :
    0 < treeSum G W r := by
  obtain ⟨T, _, ht⟩ := prune G (drains_univ G hs r)
  exact sum_pos (fun U _ => prod_pos (fun e _ => hw e))
    ⟨T, mem_filter.mpr ⟨mem_univ _, ht⟩⟩

theorem kirchhoff (hl : ∀ e, G.tail e ≠ G.head e) (W : E → ℝ) (v : V → ℝ) :
    (fun e => treeSum G W (G.tail e) * W e) ⬝ᵥ dropAcross G v = 0 := by
  let S (e : E) := univ.filter fun H : Finset E => Functional G H ∧ e ∈ marks G H
  have reindex (e : E) : treeSum G W (G.tail e) * W e * dropAcross G v e =
      ∑ H ∈ S e, massOf W H * dropAcross G v e := by
    unfold treeSum
    rw [sum_mul, sum_mul]
    apply sum_bij (fun T _ => insert e T)
    · intro T hT
      obtain ⟨_, hf, hd⟩ := augment G hl e (mem_filter.mp hT).2
      exact mem_filter.mpr ⟨mem_univ _, hf, mem_filter.mpr ⟨mem_insert_self .., hd⟩⟩
    · intro T hT U hU he
      have ht := (augment G hl e (mem_filter.mp hT).2).1
      have hu := (augment G hl e (mem_filter.mp hU).2).1
      simpa [ht, hu] using congrArg (fun P : Finset E => P.erase e) he
    · intro H hH
      obtain ⟨hf, hm⟩ := (mem_filter.mp hH).2
      obtain ⟨he, hd⟩ := mem_filter.mp hm
      exact ⟨H.erase e, mem_filter.mpr ⟨mem_univ _, delete_mark G hf he hd⟩, insert_erase he⟩
    · intro T hT
      have hn := (augment G hl e (mem_filter.mp hT).2).1
      simp [massOf, hn, mul_comm]
  simp only [dotProduct, reindex, S, sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro H _
  by_cases h : Functional G H
  · simp only [h, true_and, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← mul_sum, mark_telescoping G h, mul_zero]
  simp [h]

end FormalChemResearch.FancherHorowitz
