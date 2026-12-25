module

public import FormalChemResearch.FancherHorowitz.Multigraph

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Finset Relation
open scoped Classical

variable {V : Type} [Fintype V] {G : V → V → Prop}

noncomputable def exits (G : V → V → Prop) (S : Finset V) :=
  univ.filter fun y => y ∉ S ∧ ∃ x ∈ S, G x y

theorem mem_exits {S : Finset V} {y : V} :
    y ∈ exits G S ↔ y ∉ S ∧ ∃ x ∈ S, G x y := by simp [exits]

omit [Fintype V] in
theorem edge_out {R : V → V → Prop} {S : Finset V} {x y : V}
    (h : ReflTransGen R x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, R a b := by
  induction h with
  | refl => exact (hy hx).elim
  | @tail a b _ he ih =>
    by_cases ha : a ∈ S
    · exact ⟨a,ha,b,hy,he⟩
    exact ih ha

/-- Growing a connected part consumes an old exit, a new exit, or both. -/
theorem exits_card {B : Finset V} (hn : B.Nonempty)
    (hc : ∀ x ∈ B, ∀ y ∈ B, InducedReachable (underlyingUndir G) B x y)
    {k : ℕ} (hd : ∀ x ∈ B, (exits G {x}).card ≤ k)
    (hs : k ≤ 1 ∨ (k ≤ 2 ∧ ∀ ⦃x y⦄, G x y → G y x)) :
    (exits G B).card ≤ k := by
  obtain ⟨x,hx⟩ := hn
  let sets := B.powerset.filter fun S => x ∈ S ∧ (exits G S).card ≤ k
  obtain ⟨S,hm,hmax⟩ := exists_max_image sets card
    ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),mem_singleton_self _,hd x hx⟩⟩
  obtain ⟨hsub,hxS,hS⟩ := mem_filter.mp hm
  suffices B ⊆ S by rwa [Subset.antisymm this (mem_powerset.mp hsub)]
  intro y hy
  by_contra h
  obtain ⟨a,ha,b,hb,_,hbB,hab,he⟩ := edge_out (hc x hx y hy) hxS h
  have hnew : (exits G (insert b S)).card ≤ k := by
    have sub : exits G (insert b S) ⊆ (exits G S).erase b ∪ (exits G {b}).erase a := by
      intro z hz
      obtain ⟨hz,c,hc,hcz⟩ := mem_exits.mp hz
      obtain ⟨hne,hzS⟩ := not_or.mp (mt mem_insert.mpr hz)
      rcases mem_insert.mp hc with rfl | hc
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => hzS (e.symm ▸ ha),
          mem_exits.mpr ⟨mt mem_singleton.mp hne,_,mem_singleton_self _,hcz⟩⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨hne,mem_exits.mpr ⟨hzS,_,hc,hcz⟩⟩)
    have hle := (card_le_card sub).trans (card_union_le _ _)
    have h1 := card_le_card (erase_subset b (exits G S))
    have h2 := card_le_card (erase_subset a (exits G {b}))
    have h3 := hd b hbB
    have left (g : G a b) := card_erase_lt_of_mem (mem_exits.mpr ⟨hb,a,ha,g⟩)
    have right (g : G b a) := card_erase_lt_of_mem (mem_exits.mpr
      (show a ∉ ({b} : Finset V) ∧ ∃ z ∈ ({b} : Finset V), G z a from
        ⟨mt mem_singleton.mp hab,b,mem_singleton_self _,g⟩))
    rcases hs with h | ⟨h,sym⟩
    · rcases he with he | he
      · have := left he
        omega
      have := right he
      omega
    have g := he.elim id (fun e => sym e)
    have := left g
    have := right (sym g)
    omega
  have hlt := hmax (insert b S) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hbB (mem_powerset.mp hsub)),mem_insert_of_mem hxS,hnew⟩)
  rw [card_insert_of_notMem hb] at hlt
  omega

omit [Fintype V] in
theorem exceptional {B : Fin 4 → Finset V} (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (x : V) : ∃ i, ∀ j, j ≠ i → x ∉ B j := by
  by_cases h : ∃ i, x ∈ B i
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,fun j hj h => disjoint_left.mp (hd hj) h hi⟩
  exact ⟨0,fun j _ hj => h ⟨j,hj⟩⟩

theorem noMinor_twoPoles (p q : V) (sym : ∀ ⦃x y⦄, G x y → G y x)
    (hd : ∀ x, x ≠ p → x ≠ q → (exits G {x}).card ≤ 2) :
    NoK4Minor (underlyingUndir G) := by
  rintro ⟨B,hn,hdis,hc,he⟩
  obtain ⟨a,ha⟩ := exceptional hdis p
  obtain ⟨b,hb⟩ := exceptional hdis q
  obtain ⟨i,hi,hj⟩ : ∃ i : Fin 4, i ≠ a ∧ i ≠ b := by exact (by decide : ∀ a b : Fin 4, ∃ i, i ≠ a ∧ i ≠ b) a b
  have bound := exits_card (hn i) (hc i) (fun x hx => hd x (by rintro rfl; exact ha i hi hx)
    (by rintro rfl; exact hb i hj hx)) (.inr ⟨le_rfl,sym⟩)
  have meet (j : Fin 3) : ∃ y ∈ exits G (B i), y ∈ B (i.succAbove j) := by
    have h := i.succAbove_ne j
    obtain ⟨x,hx,y,hy,_,g⟩ := he i _ h.symm
    exact ⟨y,mem_exits.mpr ⟨disjoint_left.mp (hdis h) hy,x,hx,g.elim id (fun e => sym e)⟩,hy⟩
  choose f hf hg using meet
  have inj : Function.Injective f := by
    intro j k h
    by_contra hn
    exact disjoint_left.mp (hdis (fun h => hn (Fin.succAbove_right_injective h))) (hg j) (h.symm ▸ hg k)
  have h := card_le_card (show univ.image f ⊆ exits G (B i) by
    simpa [image_subset_iff] using hf)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at h
  omega

theorem singleBranching_minorFree (hc : ∀ i j, ReflTransGen G i j)
    (s : V) (hd : ∀ x, x ≠ s → (exits G {x}).card ≤ 1) :
    NoK4Minor (underlyingUndir G) := by
  rintro ⟨B,hn,hdis,hcon,he⟩
  obtain ⟨e,hs⟩ := exceptional hdis s
  let U := (univ.erase e).biUnion B
  have mem (i) (hi : i ≠ e) : B i ⊆ U := subset_biUnion_of_mem B (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have hout : s ∉ U := by
    intro h
    obtain ⟨i,hi,hsi⟩ := mem_biUnion.mp h
    exact hs i (mem_erase.mp hi).1 hsi
  obtain ⟨x,hx⟩ := hn (e.succAbove 0)
  obtain ⟨u,hu,v,hv,huv⟩ := edge_out (hc x s) (mem _ (e.succAbove_ne 0) hx) hout
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  have hie := (mem_erase.mp hi).1
  have uniq (j) (hj : j ≠ e) := card_le_one.mp (exits_card (hn j) (hcon j)
    (fun x hx => hd x (fun h => hs j hj (h ▸ hx))) (.inl le_rfl))
  have ev : v ∈ exits G (B i) := mem_exits.mpr ⟨fun h => hv (mem i hie h),u,hu,huv⟩
  have touch (j k) (h : j ≠ k) : (∃ y ∈ B k, y ∈ exits G (B j)) ∨
      (∃ y ∈ B j, y ∈ exits G (B k)) := by
    obtain ⟨a,ha,b,hb,_,g|g⟩ := he j k h
    · exact .inl ⟨b,hb,mem_exits.mpr ⟨disjoint_left.mp (hdis h.symm) hb,a,ha,g⟩⟩
    exact .inr ⟨a,ha,mem_exits.mpr ⟨disjoint_left.mp (hdis h) ha,b,hb,g⟩⟩
  have forced (j) (hj : j ≠ e) (hji : j ≠ i) : exits G (B j) ⊆ B i := by
    rcases touch j i hji with ⟨a,ha,h⟩ | ⟨a,ha,h⟩
    · exact fun _ hy => (uniq j hj _ h _ hy) ▸ ha
    exact (hv ((uniq i hie _ h _ ev) ▸ mem j hj ha)).elim
  obtain ⟨j,k,hj,hk,hji,hki,hjk⟩ := (by decide :
    ∀ e i : Fin 4, ∃ j k, j ≠ e ∧ k ≠ e ∧ j ≠ i ∧ k ≠ i ∧ j ≠ k) e i
  rcases touch j k hjk with ⟨a,ha,h⟩ | ⟨a,ha,h⟩
  · exact disjoint_left.mp (hdis hki) ha (forced j hj hji h)
  exact disjoint_left.mp (hdis hji) ha (forced k hk hki h)

end FormalChemResearch.FancherHorowitz.FiniteGraph
