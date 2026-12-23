import Conjectures.FancherHorowitz.TreewidthTwoComplete
import Conjectures.FancherHorowitz.MarkovTreeBridge

/-!
# Tree decompositions of width at most two

We use the same adjacency relations and connected branch sets as
`TreewidthTwoComplete`. Rooting the bag tree lets us prove the subtree
intersection property by comparing the shallowest nodes of the subtrees.
In the converse direction the induction deletes a vertex and completes
its neighbourhood to a clique before attaching a new leaf.
-/

namespace FancherHorowitz
open Relation Finset

/-- A finite rooted tree. The root is its own parent as a convention only.
Depth decreases by one at every nonroot parent step, so each chain reaches the root. -/
structure BagTree where
  Node : Type
  finite : Finite Node
  root : Node
  parent : Node → Node
  fixed : parent root = root
  depth : Node → ℕ
  step : ∀ i, i ≠ root → depth i = depth (parent i) + 1
  zero : depth root = 0

/-- The undirected edges of the bag tree. -/
def BagTree.Adj (T : BagTree) (i j : T.Node) : Prop :=
  i ≠ j ∧ (T.parent i = j ∨ T.parent j = i)

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- Bags cover all vertices and edges. For each vertex the nodes carrying it
are connected in the tree induced on just those nodes. -/
structure TreeDecomposition (G : Fin N → Fin N → Prop) where
  tree : BagTree
  bag : tree.Node → Finset (Fin N)
  cover : ∀ x, ∃ i, x ∈ bag i
  edge : ∀ ⦃x y⦄, G x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  connected : ∀ x i j, x ∈ bag i → x ∈ bag j →
    InducedReachable tree.Adj {k | x ∈ bag k} i j

/-- The empty graph may use a single empty bag. -/
def HasTreewidthLeTwo (G : Fin N → Fin N → Prop) : Prop :=
  ∃ D : TreeDecomposition G, ∀ i, (D.bag i).card ≤ 3

/-- The branch-set exclusion predicate used in the response theorems. -/
abbrev K4MinorFree (G : Fin N → Fin N → Prop) : Prop := NoK4Minor G

namespace BagTree

variable {T : BagTree}

private theorem shallower {i : T.Node} (hi : T.parent i ≠ i) :
    T.depth (T.parent i) < T.depth i := by
  have h := T.step i (fun e => hi (e ▸ T.fixed))
  omega

private theorem reversePath {S : Set T.Node} {i j : T.Node}
    (p : InducedReachable T.Adj S i j) : InducedReachable T.Adj S j i := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

private theorem minimum (T : BagTree) (S : Set T.Node) (h : S.Nonempty) :
    ∃ m ∈ S, ∀ i ∈ S, T.depth m ≤ T.depth i := by
  classical
  let : Finite T.Node := T.finite
  let : Fintype T.Node := Fintype.ofFinite T.Node
  obtain ⟨m, hm, hmin⟩ := (univ.filter (· ∈ S)).exists_min_image T.depth
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  exact ⟨m, (mem_filter.mp hm).2, fun i hi => hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩

-- Orient the path toward a shallowest node by cancelling backtracking steps.
private theorem ascend {S : Set T.Node} {m i : T.Node}
    (hmin : ∀ j ∈ S, T.depth m ≤ T.depth j)
    (p : InducedReachable T.Adj S m i) :
    ReflTransGen (fun x y => T.parent x = y ∧ y ∈ S ∧ T.depth y < T.depth x) i m := by
  induction p with
  | refl => exact .refl
  | @tail a b _ h ih =>
    rcases h.2.2 with ⟨hne, hab | hba⟩
    · rcases ih.cases_head with he | ⟨c, hc, hp⟩
      · have hlt := shallower (T := T) (i := a) (fun e => hne (e.symm.trans hab))
        rw [hab, he] at hlt
        exact ((hmin b h.2.1).not_gt hlt).elim
      · exact (hc.1.symm.trans hab) ▸ hp
    · have hlt := shallower (T := T) (i := b) (fun e => hne (hba.symm.trans e))
      rw [hba] at hlt
      exact ih.head ⟨hba, h.1, hlt⟩

private theorem parent_mem {S : Set T.Node} {m i : T.Node}
    (hmin : ∀ j ∈ S, T.depth m ≤ T.depth j)
    (p : InducedReachable T.Adj S m i) (hne : i ≠ m) :
    T.parent i ∈ S ∧ T.depth (T.parent i) < T.depth i := by
  obtain ⟨j, hj, _⟩ := (ascend hmin p).cases_head.resolve_left hne
  rw [hj.1]
  exact hj.2

/-- Helly's property for the four subtrees of a minor model. -/
private theorem helly (T : BagTree) (S : Fin 4 → Set T.Node)
    (hne : ∀ i, (S i).Nonempty)
    (hc : ∀ i a b, a ∈ S i → b ∈ S i → InducedReachable T.Adj (S i) a b)
    (hp : ∀ i j, i ≠ j → (S i ∩ S j).Nonempty) :
    ∃ a, ∀ i, a ∈ S i := by
  choose m hm hmin using fun i => T.minimum (S i) (hne i)
  obtain ⟨i, _, hmax⟩ := univ.exists_max_image (fun i => T.depth (m i)) univ_nonempty
  refine ⟨m i, fun j => ?_⟩
  by_cases hij : i = j
  · exact hij ▸ hm i
  obtain ⟨a, ha, hsmall⟩ := T.minimum _ (hp i j hij)
  by_cases he : a = m i
  · exact he ▸ ha.2
  obtain ⟨hi, hlt⟩ := parent_mem (hmin i) (hc i _ _ (hm i) ha.1) he
  have hne' : a ≠ m j := by
    intro e
    have h := (hmin i _ hi).trans_lt hlt
    exact (hmax j (mem_univ _)).not_gt (e ▸ h)
  have hj := (parent_mem (hmin j) (hc j _ _ (hm j) ha.2) hne').1
  exact ((hsmall _ ⟨hi, hj⟩).not_gt hlt).elim

end BagTree

namespace TreeDecomposition

private def meets (D : TreeDecomposition G) (B : Finset (Fin N)) : Set D.tree.Node :=
  {i | ∃ x ∈ B, x ∈ D.bag i}

-- Each edge of a branch path supplies a bag shared by the two vertex subtrees.
private theorem branchPath (D : TreeDecomposition G) {B : Finset (Fin N)}
    {x y : Fin N} (hx : x ∈ B) (p : InducedReachable G B x y)
    {i j : D.tree.Node} (hi : x ∈ D.bag i) (hj : y ∈ D.bag j) :
    InducedReachable D.tree.Adj (D.meets B) i j := by
  have within (z : Fin N) (hz : z ∈ B) (a b : D.tree.Node)
      (ha : z ∈ D.bag a) (hb : z ∈ D.bag b) :
      InducedReachable D.tree.Adj (D.meets B) a b :=
    ReflTransGen.mono (fun _ _ h => ⟨⟨z, hz, h.1⟩, ⟨z, hz, h.2.1⟩, h.2.2⟩)
      a b (D.connected z a b ha hb)
  induction p generalizing j with
  | refl => exact within x hx i j hi hj
  | tail _ h ih =>
    obtain ⟨k, hk, hk'⟩ := D.edge h.2.2
    exact (ih hk).trans (within _ h.2.1 k j hk' hj)

end TreeDecomposition

/-- Four disjoint, pairwise adjacent branches would meet a single bag. -/
theorem hasTreewidthLeTwo_imp_k4MinorFree (h : HasTreewidthLeTwo G) : K4MinorFree G := by
  obtain ⟨D, hw⟩ := h
  rintro ⟨B, hne, hd, hc, he⟩
  have hS (i : Fin 4) : (D.meets (B i)).Nonempty := by
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨a, ha⟩ := D.cover x
    exact ⟨a, x, hx, ha⟩
  have hp (i j : Fin 4) (hij : i ≠ j) : (D.meets (B i) ∩ D.meets (B j)).Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := he i j hij
    obtain ⟨a, ha, ha'⟩ := D.edge hxy
    exact ⟨a, ⟨x, hx, ha⟩, y, hy, ha'⟩
  obtain ⟨a, ha⟩ := D.tree.helly (fun i => D.meets (B i)) hS
    (fun i _ _ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => D.branchPath hx (hc i x hx y hy) hx' hy') hp
  change ∀ i, ∃ x ∈ B i, x ∈ D.bag a at ha
  choose x hx ha' using ha
  have hinj : Function.Injective x := by
    intro i j e
    by_contra hne'
    exact disjoint_left.mp (hd hne') (hx i) (e.symm ▸ hx j)
  have hcard := card_le_card_of_injOn (s := univ) (t := D.bag a) x
    (fun i _ => ha' i) hinj.injOn
  simpa using hcard.trans (hw a)

section Elimination

variable {U : Fin (N + 1) → Fin (N + 1) → Prop}

/-- Delete v and make its remaining neighbours S a clique. -/
private def fill (U : Fin (N + 1) → Fin (N + 1) → Prop)
    (v : Fin (N + 1)) (S : Finset (Fin N)) (i j : Fin N) : Prop :=
  U (v.succAbove i) (v.succAbove j) ∨ (i ≠ j ∧ i ∈ S ∧ j ∈ S)

-- When there is no fill edge, lift each branch along the deletion embedding.
private theorem deletion_free (hm : NoK4Minor U) (v : Fin (N + 1)) :
    NoK4Minor (fun i j => U (v.succAbove i) (v.succAbove j)) := by
  rintro ⟨B, hn, hd, hc, he⟩
  let e := v.succAboveEmb
  refine hm ⟨fun i => (B i).map e, by simpa using hn, ?_, ?_, ?_⟩
  · intro i j hij
    rw [disjoint_map]
    exact hd hij
  · intro i x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact ReflTransGen.lift e (fun _ _ h =>
      ⟨mem_map_of_mem e h.1, mem_map_of_mem e h.2.1, h.2.2⟩) a b (hc i a ha b hb)
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := he i j hij
    exact ⟨e a, mem_map_of_mem e ha, e b, mem_map_of_mem e hb, hab⟩

-- For two neighbours contract v onto the first. The other incident edge
-- then realizes the fill edge, even when it was absent in U.
private theorem fill_free (hs : ∀ ⦃x y⦄, U x y → U y x) (hm : NoK4Minor U)
    (v : Fin (N + 1)) (S : Finset (Fin N)) (hS : S.card ≤ 2)
    (hn : ∀ i ∈ S, U v (v.succAbove i)) : NoK4Minor (fill U v S) := by
  by_cases h : S.card ≤ 1
  · apply noK4Minor_of_subgraph (deletion_free hm v)
    exact fun _ _ he => he.resolve_right fun e =>
      e.1 (card_le_one.mp h _ e.2.1 _ e.2.2)
  obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  let π : Fin (N + 1) → Fin N := v.insertNth a id
  have hv : π v = a := by simp [π]
  have he (i : Fin N) : π (v.succAbove i) = i := by simp [π]
  have ha := hn a (by simp)
  have hb := hn b (by simp)
  apply noK4Minor_of_contract hm π (fun i => ⟨_, he i⟩)
  · intro i x y hx hy
    have hxy := hx.trans hy.symm
    rcases v.eq_self_or_eq_succAbove x with ex | ⟨j, ex⟩ <;> subst x <;>
      rcases v.eq_self_or_eq_succAbove y with ey | ⟨k, ey⟩ <;> subst y
    · exact .refl
    · rw [hv, he] at hxy
      exact ReflTransGen.single ⟨hx, hy, hxy ▸ ha⟩
    · rw [he, hv] at hxy
      exact ReflTransGen.single ⟨hx, hy, hxy.symm ▸ hs ha⟩
    · rw [he, he] at hxy
      subst k
      exact .refl
  · intro i j hij
    rcases hij with hu | ⟨hne, hi, hj⟩
    · exact ⟨_, _, he i, he j, hu⟩
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨_, _, hv, he _, hb⟩
    · exact ⟨_, _, he _, hv, hs hb⟩
    · exact (hne rfl).elim

private def BagTree.attach (T : BagTree) (a : T.Node) : BagTree where
  Node := Option T.Node
  finite := by
    let : Finite T.Node := T.finite
    infer_instance
  root := some T.root
  parent
    | none => some a
    | some i => some (T.parent i)
  fixed := congrArg some T.fixed
  depth
    | none => T.depth a + 1
    | some i => T.depth i
  step := by
    rintro (_ | i) hi
    · rfl
    · exact T.step i (fun e => hi (congrArg some e))
  zero := T.zero

-- The empty clique can be attached at the root, a singleton at any
-- occurrence of its vertex, and a pair at a bag covering its edge.
private theorem attachment (v : Fin (N + 1)) (S : Finset (Fin N)) (hS : S.card ≤ 2)
    (D : TreeDecomposition (fill U v S)) : ∃ a, S ⊆ D.bag a := by
  by_cases h : S.card ≤ 1
  · rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨D.tree.root, empty_subset _⟩
    obtain ⟨a, ha⟩ := D.cover i
    exact ⟨a, fun j hj => (card_le_one.mp h i hi j hj) ▸ ha⟩
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨a, hi, hj⟩ := D.edge (x := i) (y := j) (.inr ⟨hij, by simp, by simp⟩)
  exact ⟨a, by simp [insert_subset_iff, hi, hj]⟩

private theorem extend_decomposition (hs : ∀ ⦃x y⦄, U x y → U y x)
    (v : Fin (N + 1)) (S : Finset (Fin N)) (hS : S.card ≤ 2)
    (hn : ∀ i, U v (v.succAbove i) → i ∈ S)
    (ht : HasTreewidthLeTwo (fill U v S)) : HasTreewidthLeTwo U := by
  obtain ⟨D, hw⟩ := ht
  obtain ⟨a, ha⟩ := attachment v S hS D
  let e := v.succAboveEmb
  let T := D.tree.attach a
  let B : Option D.tree.Node → Finset (Fin (N + 1))
    | none => insert v (S.map e)
    | some i => (D.bag i).map e
  have hv : v ∈ B none := mem_insert_self _ _
  have leaf (i : Fin N) (hi : U v (v.succAbove i)) : v.succAbove i ∈ B none :=
    mem_insert_of_mem (mem_map_of_mem e (hn i hi))
  refine ⟨⟨T, B, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rcases v.eq_self_or_eq_succAbove x with h | ⟨i, h⟩ <;> subst x
    · exact ⟨none, hv⟩
    obtain ⟨b, hb⟩ := D.cover i
    exact ⟨some b, mem_map_of_mem e hb⟩
  · intro x y hxy
    rcases v.eq_self_or_eq_succAbove x with ex | ⟨i, ex⟩ <;> subst x <;>
      rcases v.eq_self_or_eq_succAbove y with ey | ⟨j, ey⟩ <;> subst y
    · exact ⟨none, hv, hv⟩
    · exact ⟨none, hv, leaf j hxy⟩
    · exact ⟨none, leaf i (hs hxy), hv⟩
    · obtain ⟨b, hi, hj⟩ := D.edge (x := i) (y := j) (.inl hxy)
      exact ⟨some b, mem_map_of_mem e hi, mem_map_of_mem e hj⟩
  · intro x
    have old (i j : D.tree.Node) (hi : x ∈ B (some i)) (hj : x ∈ B (some j)) :
        InducedReachable T.Adj {k | x ∈ B k} (some i) (some j) := by
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hi
      apply ReflTransGen.lift some _ i j (D.connected z i j hz ((mem_map' e).mp hj))
      rintro b c ⟨hb, hc, hne, he⟩
      exact ⟨mem_map_of_mem e hb, mem_map_of_mem e hc,
        fun h => hne (Option.some.inj h), he.imp (congrArg some) (congrArg some)⟩
    have fromLeaf (j : D.tree.Node) (hi : x ∈ B none) (hj : x ∈ B (some j)) :
        InducedReachable T.Adj {k | x ∈ B k} none (some j) := by
      obtain ⟨z, _, rfl⟩ := mem_map.mp hj
      have hz := (mem_insert.mp hi).resolve_left (v.succAbove_ne z)
      have hparent : e z ∈ B (some a) := mem_map_of_mem e (ha ((mem_map' e).mp hz))
      exact (old a j hparent hj).head ⟨hi, hparent, by exact nofun, Or.inl rfl⟩
    rintro (_ | i) (_ | j) hi hj
    · exact .refl
    · exact fromLeaf j hi hj
    · exact BagTree.reversePath (fromLeaf i hj hi)
    · exact old i j hi hj
  · rintro (_ | i)
    · exact (card_insert_le _ _).trans (by rw [card_map]; omega)
    · simpa only [B, card_map] using hw i

end Elimination

/-- Repeatedly delete a low-degree vertex and restore it in a new leaf bag.
No connectivity or nonemptiness assumption on the graph is needed. -/
theorem k4MinorFree_imp_hasTreewidthLeTwo
    (hs : ∀ ⦃x y⦄, G x y → G y x) (hl : ∀ x, ¬ G x x)
    (hm : K4MinorFree G) : HasTreewidthLeTwo G := by
  classical
  induction N with
  | zero =>
    let T : BagTree := ⟨Unit, inferInstance, (), id, rfl, fun _ => 0,
      fun i hi => (hi (Subsingleton.elim _ _)).elim, rfl⟩
    exact ⟨⟨T, fun _ => ∅, fun x => x.elim0, fun {x} => x.elim0,
      fun x => x.elim0⟩, fun _ => by simp⟩
  | succ N ih =>
    obtain ⟨v, hv⟩ := noK4Minor_exists_deg_le_two (Nat.succ_pos N) hs hl hm
    let S := univ.filter fun i => G v (v.succAbove i)
    have hn (i : Fin N) : i ∈ S ↔ G v (v.succAbove i) := by simp [S]
    have hS : S.card ≤ 2 := by
      rw [← card_map (f := v.succAboveEmb)]
      refine le_trans (card_le_card ?_) hv
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (hn i).mp hi⟩
    apply extend_decomposition hs v S hS (fun i => (hn i).mpr)
    apply ih
    · rintro i j (he | ⟨hne, hi, hj⟩)
      · exact .inl (hs he)
      · exact .inr ⟨hne.symm, hj, hi⟩
    · exact fun i h => h.elim (hl _) (fun e => e.1 rfl)
    · exact fill_free hs hm v S hS (fun i => (hn i).mp)

/-- The explicit width-two characterization for finite simple graphs. -/
theorem hasTreewidthLeTwo_iff_k4MinorFree
    (hs : ∀ ⦃x y⦄, G x y → G y x) (hl : ∀ x, ¬ G x x) :
    HasTreewidthLeTwo G ↔ K4MinorFree G :=
  ⟨hasTreewidthLeTwo_imp_k4MinorFree, k4MinorFree_imp_hasTreewidthLeTwo hs hl⟩

/-- On the underlying simple graph the two structural hypotheses are
interchangeable without any conditions on the directed relation. -/
theorem hasTreewidthLeTwo_underlyingUndir_iff :
    HasTreewidthLeTwo (underlyingUndir G) ↔ NoK4Minor (underlyingUndir G) :=
  hasTreewidthLeTwo_iff_k4MinorFree (fun {_ _} h => ⟨h.1.symm, h.2.symm⟩)
    (fun _ h => h.1 rfl)

section Response

variable [DecidableRel G]

theorem conjectures_treewidthLeTwo (hl : ∀ x, ¬ G x x)
    (hc : ∀ x y, ReflTransGen G x y) (ht : HasTreewidthLeTwo (underlyingUndir G))
    (W : Fin N → Fin N → ℝ) (hw : ∀ x y, G x y → 0 < W x y) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d :=
  conjectures_noK4Minor hl hc (hasTreewidthLeTwo_imp_k4MinorFree ht) W hw

/-- The two-sided Fancher–Horowitz observable bound (Eq. 8). -/
theorem observable_bound_treewidthLeTwo (hl : ∀ x, ¬ G x x)
    (hc : ∀ x y, ReflTransGen G x y) (ht : HasTreewidthLeTwo (underlyingUndir G))
    (W : Fin N → Fin N → ℝ) (hw : ∀ x y, G x y → 0 < W x y)
    (d : Fin N × Fin N → ℝ) (Q : Fin N → ℝ) :
    ∃ lo hi : TreeFamily G, IsUniquelyConstructable G lo ∧ IsUniquelyConstructable G hi ∧
      covariance (steadyState G W) Q (G_factor d lo) ≤
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ∧
      (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
        covariance (steadyState G W) Q (G_factor d hi) := by
  obtain ⟨lo, hi, hlo, hhi, _, hb⟩ := conjectureC_implies_observable_bound
    ((conjectures_treewidthLeTwo hl hc ht W hw).2.2 d) Q
  exact ⟨lo, hi, hlo, hhi, hb⟩

/-- The same bound with the actual CTMC log derivatives along a rate curve. -/
theorem ctmc_observable_bound_treewidthLeTwo (hl : ∀ x, ¬ G x x)
    (hc : ∀ x y, ReflTransGen G x y) (ht : HasTreewidthLeTwo (underlyingUndir G))
    (K : ℝ → Fin N → Fin N → ℝ) (x : ℝ) (hw : ∀ i j, G i j → 0 < K x i j)
    (hk : ∀ i j, G i j → DifferentiableAt ℝ (fun t => K t i j) x) (Q : Fin N → ℝ) :
    let π := fun t => steadyState G (K t)
    let d := fun e : Fin N × Fin N => deriv (fun t => Real.log (K t e.1 e.2)) x
    ∃ lo hi : TreeFamily G, IsUniquelyConstructable G lo ∧ IsUniquelyConstructable G hi ∧
      covariance (π x) Q (G_factor d lo) ≤
        (∑ r, π x r * Q r * deriv (fun t => Real.log (π t r)) x) ∧
      (∑ r, π x r * Q r * deriv (fun t => Real.log (π t r)) x) ≤
        covariance (π x) Q (G_factor d hi) := by
  intro π d
  have hder (r : Fin N) : deriv (fun t => Real.log (π t r)) x =
      logResponse G (K x) d r := (ctmc_logResponse hc hw hk r).deriv
  simp only [hder]
  exact observable_bound_treewidthLeTwo hl hc ht (K x) hw d Q

end Response
end FancherHorowitz
