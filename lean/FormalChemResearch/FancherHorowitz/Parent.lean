module

public import FormalChemResearch.FancherHorowitz.IntegerExposure

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) {r : V} {T : Finset E} {p : V → V}

/-- A parent row records endpoints, retaining channel identity in the edge set. -/
structure Describes (r : V) (T : Finset E) (p : V → V) : Prop where
  fixed : p r = r
  edge : ∀ e ∈ T, G.tail e ≠ r ∧ p (G.tail e) = G.head e
  out : ∀ a, a ≠ r → ∃! e, e ∈ T ∧ G.tail e = a

theorem describe_tree (hl : ∀ e, G.tail e ≠ G.head e) (ht : Tree G r T) :
    ∃ p, Describes G r T p := by
  have out (a : V) (ha : a ≠ r) : ∃! e, e ∈ T ∧ G.tail e = a := by
    obtain ⟨e, he, h, _⟩ := ht.1 {a} (Set.singleton_nonempty _) ha.symm
    exact ⟨e, ⟨he,h⟩, fun f hf => (tree_rows G hl ht a).2 f hf.1 hf.2 e he h⟩
  let p (a : V) := if h : a ≠ r then G.head (out a h).choose else r
  refine ⟨p, by simp [p], fun e he => ?_, out⟩
  have hn := ((tree_rows G hl ht _).1 e he rfl).symm
  refine ⟨hn, ?_⟩
  rw [show p (G.tail e) = _ from dite_eq_left hn]
  exact congrArg G.head ((out _ hn).unique (out _ hn).choose_spec.1 ⟨he,rfl⟩)

theorem rooted_iff (h : Describes G r T p) : Tree G r T ↔ Exchange.RootMap r p := by
  constructor
  · intro ht
    refine ⟨h.fixed, fun a => ?_⟩
    by_contra ha
    let C := {i | ¬ Exchange.Reach p i r}
    obtain ⟨e, he, hn, hh⟩ := ht.1 C ⟨a,ha⟩ (fun h => h .refl)
    exact hh (fun hr => hn (Exchange.Reach.step.trans ((h.edge e he).2.symm ▸ hr)))
  intro hp
  constructor
  · intro C hc hr
    by_contra! hn
    obtain ⟨a, ha⟩ := hc
    apply hr
    apply (hp.path a).forward (A := fun i => i ∈ C) ha
    intro i hi
    obtain ⟨e, ⟨he, rfl⟩, _⟩ := h.out i (fun he => hr (he ▸ hi))
    rw [(h.edge e he).2]
    exact hn e he hi
  intro U hu hd e he
  have hn := (h.edge e he).1
  obtain ⟨f, hf, ht, _⟩ := hd {G.tail e} (Set.singleton_nonempty _) hn.symm
  have eq := (h.out _ hn).unique ⟨hu hf,ht⟩ ⟨he,rfl⟩
  exact eq ▸ hf

theorem describes_unique (h : Describes G r T p) {q : V → V} (h' : Describes G r T q) :
    p = q := by
  funext a
  by_cases ha : a = r
  · rw [ha, h.fixed, h'.fixed]
  obtain ⟨e, ⟨he,rfl⟩, _⟩ := h.out a ha
  rw [(h.edge e he).2, (h'.edge e he).2]

variable [Fintype V] {F : V → Finset E} {P : V → V → V}

theorem parent_cost (h : Describes G r T p) (L : V → V → ℤ) (hd : ∀ a, L a a = 0) :
    cost (fun e => (L (G.tail e) (G.head e) : ℝ)) T = (Exchange.total L p : ℝ) := by
  unfold Exchange.total
  rw [← add_sum_erase _ _ (mem_univ r), h.fixed, hd, zero_add, Int.cast_sum]
  apply sum_bij (fun e _ => G.tail e)
  · exact fun e he => mem_erase.mpr ⟨(h.edge e he).1, mem_univ _⟩
  · intro e he f hf heq
    exact (h.out _ (h.edge f hf).1).unique ⟨he,heq⟩ ⟨hf,rfl⟩
  · intro a ha
    obtain ⟨e, ⟨he,ht⟩, _⟩ := h.out a (mem_erase.mp ha).1
    exact ⟨e,he,ht⟩
  intro e he
  rw [(h.edge e he).2]

/-- Exchange all outgoing channels at selected sites by a permutation of
roots. If the new parent rows still drain, uniqueness forces each label
to remain in its original row. -/
theorem channel_exchange (h : UniqueFamily G F) (hd : ∀ a, Describes G a (F a) (P a))
    (S : Finset V) (σ : Equiv.Perm V) (fix : ∀ i ∈ S, σ i = i)
    (ok : ∀ i, Exchange.RootMap i (Exchange.mix S (P i) (P (σ i)))) :
    ∀ i e, G.tail e ∈ S → (e ∈ F (σ i) ↔ e ∈ F i) := by
  let H (i : V) := (F i).filter (fun e => G.tail e ∉ S) ∪
    (F (σ i)).filter (fun e => G.tail e ∈ S)
  have mem (i : V) (e : E) : e ∈ H i ↔ e ∈ F (if G.tail e ∈ S then σ i else i) := by
    by_cases ht : G.tail e ∈ S <;> simp [H, ht]
  have ht (i : V) : Tree G i (H i) := by
    refine (rooted_iff G (p := Exchange.mix S (P i) (P (σ i))) ?_).mpr (ok i)
    refine ⟨(ok i).fixed, fun e he => ?_, fun a ha => ?_⟩
    · rw [mem] at he
      by_cases hn : G.tail e ∈ S
      · rw [ite_eq_left hn] at he
        obtain ⟨hne,heq⟩ := (hd _).edge e he
        exact ⟨fun he => hne ((fix _ hn).symm.trans (congrArg σ he)),
          by simpa [Exchange.mix, hn] using heq⟩
      rw [ite_eq_right hn] at he
      simpa [Exchange.mix, hn] using (hd _).edge e he
    let j := if a ∈ S then σ i else i
    have hj : a ≠ j := by
      unfold j
      split
      · rename_i hs
        exact fun he => ha (σ.injective ((fix a hs).trans he))
      exact ha
    have iff (e : E) : e ∈ H i ∧ G.tail e = a ↔ e ∈ F j ∧ G.tail e = a := by
      rw [mem]
      by_cases he : G.tail e = a <;> simp [he, j]
    simp_rw [iff]
    exact (hd j).out _ hj
  have eq : H = F := by
    apply h.2 H ht
    intro w
    have split (i j : V) : Disjoint ((F i).filter fun e => G.tail e ∉ S)
        ((F j).filter fun e => G.tail e ∈ S) :=
      disjoint_left.mpr fun _ ha hb => (mem_filter.mp ha).2 (mem_filter.mp hb).2
    unfold H cost
    simp_rw [sum_union (split _ _), sum_add_distrib]
    rw [Equiv.sum_comp σ (fun i => ∑ e ∈ (F i).filter (fun e => G.tail e ∈ S), w e)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_union (split i i)]
    congr 1
    ext e
    simp only [mem_union, mem_filter]
    tauto
  intro i e he
  simpa [he, eq] using (mem i e).symm

end FormalChemResearch.FancherHorowitz
