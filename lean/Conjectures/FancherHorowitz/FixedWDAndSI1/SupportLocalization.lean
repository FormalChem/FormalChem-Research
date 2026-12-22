import Conjectures.FancherHorowitz.MultigraphLifting
import Mathlib.Topology.Algebra.Ring.Real

/-! Localization of uniqueness and strict dominance to used arcs and channels. -/

namespace FancherHorowitz.FixedWDAndSI1

open Filter
open scoped Topology

noncomputable section

variable {N : ℕ} {G H : Fin N → Fin N → Prop} {r : Fin N}

/-- One positive parameter works simultaneously for every competing tree at every root. -/
private theorem strict_perturbation {T : Fin N → Type*} [∀ i, Finite (T i)]
    (σ : ∀ i, T i) (f : ∀ i, T i → ℝ → ℝ) (hc : ∀ i t, Continuous (f i t))
    (h : ∀ i t, t ≠ σ i → f i t 0 < f i (σ i) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i t, t ≠ σ i → f i t ε < f i (σ i) ε := by
  have ha : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i t, t ≠ σ i → f i t ε < f i (σ i) ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
    by_cases he : t = σ i
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    exact ((hc i t).continuousAt.eventually_lt (hc i (σ i)).continuousAt
      (h i t he)).mono fun _ ht _ => ht
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hp.and (ha.filter_mono nhdsWithin_le_nhds)).exists

def supportGraph (σ : TreeFamily G) (u v : Fin N) : Prop := 0 < edgeMultiset σ (u,v)

instance (σ : TreeFamily G) : DecidableRel (supportGraph σ) :=
  fun u v => inferInstanceAs (Decidable (0 < edgeMultiset σ (u,v)))

theorem supportGraph_le (σ : TreeFamily G) : ∀ u v, supportGraph σ u v → G u v := by
  intro u v h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  have he : u ≠ i ∧ (σ i).parent u = v := of_decide_eq_true (Finset.mem_filter.mp hi).2
  exact he.2 ▸ (σ i).valid_edge u he.1

theorem supportGraph_loopless (σ : TreeFamily G) (u : Fin N) : ¬ supportGraph σ u u := by
  intro h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  have he : u ≠ i ∧ (σ i).parent u = u := of_decide_eq_true (Finset.mem_filter.mp hi).2
  exact he.1 ((Function.iterate_fixed he.2 N).symm.trans ((σ i).reaches_root u))

theorem parent_mem_support (σ : TreeFamily G) (i v : Fin N) (hv : v ≠ i) :
    supportGraph σ v ((σ i).parent v) :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp [RootedTree.usesEdge, hv]⟩⟩

/-- In particular every vertex of the support admits an in-tree. -/
def supportFamily (σ : TreeFamily G) : TreeFamily (supportGraph σ) :=
  fun i => ⟨(σ i).parent, (σ i).root_fixed, parent_mem_support σ i, (σ i).reaches_root⟩

private def embedTree (h : ∀ u v, H u v → G u v) (t : RootedTree H r) : RootedTree G r :=
  ⟨t.parent, t.root_fixed, fun v hv => h _ _ (t.valid_edge v hv), t.reaches_root⟩

private def embedFamily (h : ∀ u v, H u v → G u v) (σ : TreeFamily H) : TreeFamily G :=
  fun i => embedTree h (σ i)

private theorem unique_embed_iff (h : ∀ u v, H u v → G u v) (σ : TreeFamily H) :
    IsUniquelyConstructable G (embedFamily h σ) ↔ IsUniquelyConstructable H σ := by
  constructor
  · intro hu τ ht
    exact funext fun i => RootedTree.ext (congrArg (RootedTree.parent (G := G))
      (congrFun (hu (embedFamily h τ) ht) i))
  · intro hu τ ht
    have hv (i v : Fin N) (hne : v ≠ i) : H v ((τ i).parent v) := by
      apply supportGraph_le σ
      change edgeMultiset τ = edgeMultiset σ at ht
      rw [supportGraph, ← ht]
      exact parent_mem_support τ i v hne
    let ρ : TreeFamily H := fun i =>
      ⟨(τ i).parent, (τ i).root_fixed, hv i, (τ i).reaches_root⟩
    exact congrArg (embedFamily h) (hu ρ ht)

theorem unique_iff_support (σ : TreeFamily G) :
    IsUniquelyConstructable G σ ↔ IsUniquelyConstructable (supportGraph σ) (supportFamily σ) :=
  unique_embed_iff (supportGraph_le σ) (supportFamily σ)

private theorem dominant_embed_iff (h : ∀ u v, H u v → G u v) (σ : TreeFamily H) :
    IsDominant G (embedFamily h σ) ↔ IsDominant H σ := by
  classical
  constructor
  · rintro ⟨W, hw, hm⟩
    exact ⟨W, fun u v he => hw u v (h u v he), fun i t ht =>
      hm i (embedTree h t) fun he =>
        ht (RootedTree.ext (congrArg (RootedTree.parent (G := G)) he))⟩
  rintro ⟨W, hw, hm⟩
  let V (ε : ℝ) (u v : Fin N) := if H u v then W u v else ε
  let f (i : Fin N) (t : RootedTree G i) (ε : ℝ) := treeWeight (V ε) t
  have hc (i) (t : RootedTree G i) : Continuous (f i t) := by
    apply continuous_finsetProd
    intro v _
    by_cases he : H v (t.parent v)
    · simp only [V, ite_eq_left he]
      exact continuous_const
    · simp only [V, ite_eq_right he]
      exact continuous_id
  have he (i) (t : RootedTree H i) : f i (embedTree h t) 0 = treeWeight W t :=
    Finset.prod_congr rfl fun v hv => ite_eq_left (t.valid_edge v (Finset.mem_erase.mp hv).1)
  have hz (i) (t : RootedTree G i) (ht : t ≠ embedFamily h σ i) :
      f i t 0 < f i (embedFamily h σ i) 0 := by
    rw [embedFamily, he]
    by_cases hall : ∀ v, v ≠ i → H v (t.parent v)
    · let s : RootedTree H i := ⟨t.parent, t.root_fixed, hall, t.reaches_root⟩
      exact (he i s).trans_lt (hm i s fun hs => ht (congrArg (embedTree h) hs))
    push Not at hall
    obtain ⟨v, hv, hn⟩ := hall
    have ht0 : f i t 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) (ite_eq_right hn)
    rw [ht0]
    exact Finset.prod_pos fun v hv => hw _ _ ((σ i).valid_edge v (Finset.mem_erase.mp hv).1)
  obtain ⟨ε, hε, hmax⟩ := strict_perturbation (embedFamily h σ) f hc hz
  refine ⟨V ε, fun u v _ => ?_, hmax⟩
  unfold V
  split
  · exact hw _ _ ‹_›
  · exact hε

theorem dominant_iff_support (σ : TreeFamily G) :
    IsDominant G σ ↔ IsDominant (supportGraph σ) (supportFamily σ) :=
  dominant_embed_iff (supportGraph_le σ) (supportFamily σ)

def SI1 (G : Fin N → Fin N → Prop) : Prop :=
  ∀ σ, IsUniquelyConstructable G σ ↔ IsDominant G σ

theorem SI1.of_supergraph (h : ∀ u v, H u v → G u v) (hg : SI1 G) : SI1 H :=
  fun σ => (unique_embed_iff h σ).symm.trans ((hg _).trans (dominant_embed_iff h σ))

/-- Every support is loopless, even if the ambient relation admits loops. -/
theorem si1_complete_iff (N : ℕ) :
    SI1 (completeDigraph N) ↔ ∀ G : Fin N → Fin N → Prop,
      Nonempty (TreeFamily G) → SI1 G := by
  constructor
  · intro h G _ σ
    have hsub (u v) (huv : supportGraph σ u v) : completeDigraph N u v :=
      fun (he : u = v) => supportGraph_loopless σ v (he ▸ huv)
    rw [unique_iff_support, dominant_iff_support]
    exact SI1.of_supergraph hsub h (supportFamily σ)
  · intro h σ
    exact h _ ⟨σ⟩ σ

variable {C : Type*} [Fintype C] [DecidableEq C] {M : MultiDigraph N C}

/-- Restrict channels individually, even when they share endpoints. -/
def onChannels (M : MultiDigraph N C) (P : C → Prop) [DecidablePred P] :
    MultiDigraph N {c // P c} :=
  ⟨fun c => M.src c, fun c => M.tgt c, fun c => M.loopless c⟩

section Restriction

variable {P : C → Prop} [DecidablePred P]

private def forgetTree (t : MultiRootedTree (onChannels M P) r) : MultiRootedTree M r where
  toRootedTree := embedTree (fun _ _ ⟨c, h⟩ => ⟨c.val, h⟩) t.toRootedTree
  channel v := ⟨(t.outChan v).val, MultiDigraph.mem_channels.mpr
    ⟨t.src_outChan v, t.tgt_outChan v⟩⟩

private def forgetFamily (σ : MultiTreeFamily (onChannels M P)) : MultiTreeFamily M :=
  fun i => forgetTree (σ i)

private theorem forgetTree_injective :
    Function.Injective (forgetTree (M := M) (P := P) (r := r)) := by
  intro t s he
  exact MultiRootedTree.ext fun v => Subtype.ext
    (congrArg (fun t : MultiRootedTree M r => t.outChan v) he)

private def restrictTree (t : MultiRootedTree M r) (h : ∀ v, P (t.outChan v)) :
    MultiRootedTree (onChannels M P) r where
  toRootedTree := ⟨t.toRootedTree.parent, t.toRootedTree.root_fixed,
    fun v hv => ⟨⟨t.outChan ⟨v,hv⟩, h _⟩, t.src_outChan _, t.tgt_outChan _⟩,
    t.toRootedTree.reaches_root⟩
  channel v := ⟨⟨t.outChan v, h v⟩, MultiDigraph.mem_channels.mpr
    ⟨t.src_outChan v, t.tgt_outChan v⟩⟩

private theorem forget_count (σ : MultiTreeFamily (onChannels M P)) (c : {c // P c}) :
    multiEdgeMultiset (forgetFamily σ) c.val = multiEdgeMultiset σ c := by
  unfold multiEdgeMultiset
  congr 1
  ext i
  simp only [Finset.mem_filter, MultiRootedTree.multiUsesChan_iff]
  exact and_congr_right fun _ => exists_congr fun v =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem used_channel (σ : MultiTreeFamily M) (i : Fin N) (v : {v : Fin N // v ≠ i}) :
    0 < multiEdgeMultiset σ ((σ i).outChan v) :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (σ i).multiUsesChan_outChan v⟩⟩

private theorem mem_of_count (σ : MultiTreeFamily (onChannels M P)) (c : C)
    (hc : 0 < multiEdgeMultiset (forgetFamily σ) c) : P c := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
  obtain ⟨v, rfl⟩ := MultiRootedTree.multiUsesChan_iff.mp (Finset.mem_filter.mp hi).2
  exact ((σ i).outChan v).property

private theorem multi_unique_iff (σ : MultiTreeFamily (onChannels M P)) :
    MultiIsUniquelyConstructable M (forgetFamily σ) ↔
      MultiIsUniquelyConstructable (onChannels M P) σ := by
  constructor
  · intro hu τ ht
    have he : multiEdgeMultiset (forgetFamily τ) = multiEdgeMultiset (forgetFamily σ) := by
      funext c
      by_cases hc : P c
      · exact (forget_count τ ⟨c,hc⟩).trans
          ((congrFun ht _).trans (forget_count σ ⟨c,hc⟩).symm)
      · exact (Nat.eq_zero_of_not_pos (mt (mem_of_count τ c) hc)).trans
          (Nat.eq_zero_of_not_pos (mt (mem_of_count σ c) hc)).symm
    exact funext fun i => forgetTree_injective (congrFun (hu _ he) i)
  · intro hu τ ht
    have hp (i) (v) : P ((τ i).outChan v) :=
      mem_of_count σ _ (ht ▸ used_channel τ i v)
    let ρ : MultiTreeFamily (onChannels M P) := fun i => restrictTree (τ i) (hp i)
    have he : multiEdgeMultiset ρ = multiEdgeMultiset σ := by
      funext c
      rw [← forget_count, ← forget_count]
      exact congrFun ht c.val
    exact congrArg forgetFamily (hu ρ he)

private theorem multi_dominant_iff (σ : MultiTreeFamily (onChannels M P)) :
    MultiIsDominant M (forgetFamily σ) ↔ MultiIsDominant (onChannels M P) σ := by
  constructor
  · rintro ⟨W, hw, hm⟩
    exact ⟨fun c => W c, fun c => hw _, fun i t ht =>
      hm i (forgetTree t) fun he => ht (forgetTree_injective he)⟩
  rintro ⟨W, hw, hm⟩
  let V (ε : ℝ) (c : C) := if hc : P c then W ⟨c,hc⟩ else ε
  let f (i : Fin N) (t : MultiRootedTree M i) (ε : ℝ) := multiTreeWeight (V ε) t
  have hc (i) (t : MultiRootedTree M i) : Continuous (f i t) := by
    apply continuous_finsetProd
    intro v _
    by_cases hv : P (t.outChan v)
    · simp only [V, dite_eq_left hv]
      exact continuous_const
    · simp only [V, dite_eq_right hv]
      exact continuous_id
  have he (i) (t : MultiRootedTree (onChannels M P) i) :
      f i (forgetTree t) 0 = multiTreeWeight W t :=
    Finset.prod_congr rfl fun v _ => dite_eq_left (t.outChan v).property
  have hz (i) (t : MultiRootedTree M i) (ht : t ≠ forgetFamily σ i) :
      f i t 0 < f i (forgetFamily σ i) 0 := by
    rw [forgetFamily, he]
    by_cases hall : ∀ v, P (t.outChan v)
    · exact (he i (restrictTree t hall)).trans_lt
        (hm i _ fun hs => ht (congrArg forgetTree hs))
    obtain ⟨v, hv⟩ := not_forall.mp hall
    have ht0 : f i t 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (dite_eq_right hv)
    rw [ht0]
    exact Finset.prod_pos fun v _ => hw _
  obtain ⟨ε, hε, hmax⟩ := strict_perturbation (forgetFamily σ) f hc hz
  refine ⟨V ε, fun c => ?_, hmax⟩
  unfold V
  split
  · exact hw _
  · exact hε

end Restriction

abbrev multiSupport (σ : MultiTreeFamily M) :=
  onChannels M (fun c => 0 < multiEdgeMultiset σ c)

def multiSupportFamily (σ : MultiTreeFamily M) : MultiTreeFamily (multiSupport σ) :=
  fun i => restrictTree (σ i) (used_channel σ i)

theorem multiUnique_iff_support (σ : MultiTreeFamily M) :
    MultiIsUniquelyConstructable M σ ↔
      MultiIsUniquelyConstructable (multiSupport σ) (multiSupportFamily σ) :=
  multi_unique_iff (multiSupportFamily σ)

theorem multiDominant_iff_support (σ : MultiTreeFamily M) :
    MultiIsDominant M σ ↔ MultiIsDominant (multiSupport σ) (multiSupportFamily σ) :=
  multi_dominant_iff (multiSupportFamily σ)

/-- Permuting the roots independently for each source preserves channel counts
if the destinations at that source are unchanged. Uniqueness forces invariance. -/
private theorem channels_fixed {σ : MultiTreeFamily M} (hu : MultiIsUniquelyConstructable M σ)
    (p : Fin N → Equiv.Perm (Fin N)) (hp : ∀ u, p u u = u)
    (hd : ∀ u i, (σ (p u i)).toRootedTree.parent u = (σ i).toRootedTree.parent u)
    (i u : Fin N) (hi : u ≠ i) (hj : u ≠ p u i) :
    (σ (p u i)).outChan ⟨u,hj⟩ = (σ i).outChan ⟨u,hi⟩ := by
  have hn (v k : Fin N) (hv : v ≠ k) : v ≠ p v k :=
    fun he => hv ((p v).injective ((hp v).trans he))
  let τ : MultiTreeFamily M := fun k => ⟨(σ k).toRootedTree, fun v =>
    ⟨(σ (p v.val k)).outChan ⟨v.val, hn _ _ v.property⟩, MultiDigraph.mem_channels.mpr
      ⟨(σ _).src_outChan _, ((σ _).tgt_outChan _).trans (hd _ _)⟩⟩⟩
  have he : multiEdgeMultiset τ = multiEdgeMultiset σ := by
    funext c
    have heq (k : Fin N) :
        (τ k).multiUsesChan c = (σ (p (M.src c) k)).multiUsesChan c := by
      by_cases hk : M.src c = k
      · subst k
        rw [hp, MultiRootedTree.multiUsesChan_root, MultiRootedTree.multiUsesChan_root]
      · simp only [MultiRootedTree.multiUsesChan, dite_eq_left hk, dite_eq_left (hn _ _ hk)]
        rfl
    unfold multiEdgeMultiset
    simp_rw [heq]
    simpa only [Finset.sum_boole, Nat.cast_id] using
      Equiv.sum_comp (p (M.src c)) (fun k => if (σ k).multiUsesChan c then (1 : ℕ) else 0)
  exact congrArg (fun t : MultiRootedTree M i => t.outChan ⟨u,hi⟩) (congrFun (hu _ he) i)

/-- All occurrences of an arc in a unique family use one channel. -/
theorem unique_is_lift {σ : MultiTreeFamily M} (hu : MultiIsUniquelyConstructable M σ) :
    ∃ sel : M.ChannelSelection, σ = liftFamily (fun i => (σ i).toRootedTree) sel := by
  classical
  have choose_channel (a : M.Arc) : ∃ c : M.Channel a.val.1 a.val.2,
      ∀ i (hi : a.val.1 ≠ i), (σ i).toRootedTree.parent a.val.1 = a.val.2 →
        (σ i).outChan ⟨a.val.1, hi⟩ = c.val := by
    obtain ⟨⟨u,v⟩, ha⟩ := a
    change ∃ c : M.Channel u v, ∀ i (hi : u ≠ i), (σ i).toRootedTree.parent u = v →
      (σ i).outChan ⟨u,hi⟩ = c.val
    by_cases h : ∃ j, u ≠ j ∧ (σ j).toRootedTree.parent u = v
    · obtain ⟨j, hj, hv⟩ := h
      refine ⟨⟨(σ j).outChan ⟨u,hj⟩, MultiDigraph.mem_channels.mpr
        ⟨(σ j).src_outChan _, ((σ j).tgt_outChan _).trans hv⟩⟩, ?_⟩
      intro i hi he
      let p (x : Fin N) := if x = u then Equiv.swap i j else Equiv.refl _
      have hp (x) : p x x = x := by
        by_cases hx : x = u
        · subst x
          simpa only [p, ite_true] using Equiv.swap_apply_of_ne_of_ne hi hj
        · simp [p, hx]
      have hd (x k) : (σ (p x k)).toRootedTree.parent x = (σ k).toRootedTree.parent x := by
        by_cases hx : x = u
        · subst x
          rw [show p u = Equiv.swap i j by simp [p]]
          by_cases hk : k = i
          · subst k; rw [Equiv.swap_apply_left, he, hv]
          by_cases hl : k = j
          · subst k; rw [Equiv.swap_apply_right, he, hv]
          rw [Equiv.swap_apply_of_ne_of_ne hk hl]
        · rw [show p x = Equiv.refl _ by simp [p, hx]]; rfl
      have hpi : p u i = j := by simp [p]
      have hfix := channels_fixed hu p hp hd i u hi (by rw [hpi]; exact hj)
      have htr (k) (hk : u ≠ k) (e : k = j) :
          (σ k).outChan ⟨u,hk⟩ = (σ j).outChan ⟨u,hj⟩ := by subst k; rfl
      exact hfix.symm.trans (htr _ _ hpi)
    · obtain ⟨c,hc⟩ := ha
      exact ⟨⟨c, MultiDigraph.mem_channels.mpr hc⟩, fun i hi he => (h ⟨i,hi,he⟩).elim⟩
  choose sel hs using choose_channel
  refine ⟨sel, funext fun i => MultiRootedTree.ext fun v => ?_⟩
  exact hs ⟨(v.val, (σ i).toRootedTree.parent v),
    (σ i).toRootedTree.valid_edge _ v.property⟩ i v.property rfl

private theorem lift_count (σ : TreeFamily M.underlying) (sel : M.ChannelSelection) (c : C) :
    multiEdgeMultiset (liftFamily σ sel) c =
      if (sel (M.channelArc c)).val = c then edgeMultiset σ (M.src c, M.tgt c) else 0 := by
  have use (i) : (liftFamily σ sel i).multiUsesChan c = true ↔
      (σ i).usesEdge (M.src c, M.tgt c) = true ∧ (sel (M.channelArc c)).val = c := by
    by_cases hi : M.src c = i
    · subst i; simp
    simp only [MultiRootedTree.multiUsesChan, dite_eq_left hi, decide_eq_true_eq,
      RootedTree.usesEdge]
    let a : M.Arc := ⟨(M.src c, (σ i).parent (M.src c)), (σ i).valid_edge _ hi⟩
    have he (h : (σ i).parent (M.src c) = M.tgt c) : a = M.channelArc c :=
      Subtype.ext (Prod.ext rfl h)
    change (sel a).val = c ↔ _
    constructor
    · intro hc
      have ht : (σ i).parent (M.src c) = M.tgt c :=
        (MultiDigraph.mem_channels.mp (sel a).property).2.symm.trans (congrArg M.tgt hc)
      exact ⟨⟨hi, ht⟩, by rw [← he ht]; exact hc⟩
    · rintro ⟨⟨_,ht⟩, hc⟩
      rw [he ht, hc]
  by_cases hc : (sel (M.channelArc c)).val = c <;>
    simp [multiEdgeMultiset, edgeMultiset, use, hc]

def MultiSI1 (M : MultiDigraph N C) : Prop :=
  ∀ σ, MultiIsUniquelyConstructable M σ ↔ MultiIsDominant M σ

theorem multiSI1_of_underlying (h : SI1 M.underlying) : MultiSI1 M := by
  intro σ
  refine ⟨fun hu => ?_, multiIsDominant_implies_unique⟩
  obtain ⟨sel, he⟩ := unique_is_lift hu
  let α : TreeFamily M.underlying := fun i => (σ i).toRootedTree
  have ha : IsUniquelyConstructable M.underlying α := by
    intro β hb
    have hm : multiEdgeMultiset (liftFamily β sel) = multiEdgeMultiset σ := by
      rw [he]
      funext c
      rw [lift_count, lift_count, hb]
    exact congrArg (fun τ : MultiTreeFamily M => fun i => (τ i).toRootedTree) (hu _ hm)
  exact he.symm ▸ liftFamily_isDominant ((h α).mp ha) sel

/-- Restricting to a fixed channel choice recovers simple-graph dominance. -/
theorem multiSI1_iff_underlying : MultiSI1 M ↔ SI1 M.underlying := by
  refine ⟨fun hm α => ⟨fun hu => ?_, IsDominant.isUniquelyConstructable⟩,
    multiSI1_of_underlying⟩
  have hs (a : M.Arc) : Nonempty (M.Channel a.val.1 a.val.2) := by
    obtain ⟨c, hc⟩ := a.property
    exact ⟨⟨c, MultiDigraph.mem_channels.mpr hc⟩⟩
  let sel : M.ChannelSelection := fun a => Classical.choice (hs a)
  obtain ⟨W, hw, hmax⟩ := (hm _).mp (liftFamily_isUniquelyConstructable hu sel)
  let V (u v : Fin N) := if h : M.underlying u v then W (sel ⟨(u,v),h⟩) else 1
  have he (i) (t : RootedTree M.underlying i) :
      treeWeight V t = multiTreeWeight W (liftTree t sel) := by
    unfold treeWeight
    rw [Finset.prod_subtype _ (p := fun u => u ≠ i) (by simp)]
    exact Finset.prod_congr rfl fun v _ => dite_eq_left (t.valid_edge _ v.property)
  refine ⟨V, fun u v h => ?_, fun i t ht => ?_⟩
  · dsimp only [V]
    rw [dite_eq_left h]
    exact hw _
  · rw [he, he]
    exact hmax i _ fun e => ht (congrArg MultiRootedTree.toRootedTree e)

universe w

/-- The hypothesis of an in-tree at every root expresses strong connectivity.
The channel type may be in any universe. -/
theorem si1_complete_iff_multigraphs (N : ℕ) :
    SI1 (completeDigraph N) ↔ ∀ (C : Type w) [Fintype C] [DecidableEq C]
      (M : MultiDigraph N C), Nonempty (MultiTreeFamily M) → MultiSI1 M := by
  constructor
  · intro h C _ _ M hM
    apply multiSI1_of_underlying
    obtain ⟨σ⟩ := hM
    exact (si1_complete_iff N).mp h _ ⟨fun i => (σ i).toRootedTree⟩
  · intro h
    let E := ULift.{w} {e : Fin N × Fin N // e.1 ≠ e.2}
    let M : MultiDigraph N E := ⟨fun c => c.down.val.1, fun c => c.down.val.2,
      fun c => c.down.property⟩
    have he : M.underlying = completeDigraph N := by
      funext u v
      apply propext
      constructor
      · exact fun huv (e : u = v) => M.underlying_loopless v (e ▸ huv)
      · exact fun huv => ⟨⟨⟨(u,v),huv⟩⟩, rfl, rfl⟩
    rw [← he]
    intro σ
    let sel : M.ChannelSelection := fun a =>
      ⟨⟨⟨a.val, (show completeDigraph N a.val.1 a.val.2 by
          rw [← he]; exact a.property)⟩⟩,
        MultiDigraph.mem_channels.mpr ⟨rfl,rfl⟩⟩
    exact multiSI1_iff_underlying.mp (h E M ⟨liftFamily σ sel⟩) σ

end

end FancherHorowitz.FixedWDAndSI1
