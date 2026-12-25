module

public import FormalChemResearch.ZZUnimodality.Blocks.Tiles

@[expose] public section
namespace FormalChemResearch.ZZ.Blocks
open Polynomial
abbrev SideIdx := Fin 6
private def cornerEmbedding (a : Cell) (i : SideIdx) : SideIdx ↪ Vertex :=
  ⟨fun j => corner a (i+j),fun _ _ eq => add_left_cancel (corner_injective a eq)⟩

private def tileEmbedding (a : Cell) (i : SideIdx) : Option SideIdx ↪ Tile where
  toFun
    | none => .inl a
    | some j => .inr (side a (i+j))
  inj' := by
    rintro (_|x) (_|y) eq
    · rfl
    · cases eq
    · cases eq
    · exact congrArg some (add_left_cancel (side_injective a (Sum.inr.inj eq)))

private def patternSites : Option SideIdx → Finset SideIdx
  | none => Finset.univ
  | some j => {j,j+1}

private def patternPool : Finset (Option SideIdx) := Finset.univ.erase (some 0)

private theorem cornerImage (a : Cell) (i : SideIdx) :
    Finset.univ.map (cornerEmbedding a i) = corners a := by
  ext v
  simp only [corners,Finset.mem_map,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => ⟨i+j,h⟩,fun ⟨j,h⟩ => ⟨j-i,by change corner a (i+(j-i)) = v; simpa [add_comm i] using h⟩⟩

private theorem footImage (a : Cell) (i : SideIdx) (t : Option SideIdx) :
    (patternSites t).map (cornerEmbedding a i) = sites (tileEmbedding a i t) := by
  cases t with
  | none => exact cornerImage a i
  | some j => simp [patternSites,cornerEmbedding,tileEmbedding,sites,side,Sym2.toFinset_mk_eq,Function.Embedding.coeFn_mk,add_assoc]; rfl

private theorem poolImage (a : Cell) (i : SideIdx) :
    patternPool.map (tileEmbedding a i) = tilesAwayFrom {a} (side a i) := by
  ext t
  cases t with
  | inl c =>
    simp only [tilesAwayFrom, Finset.inl_mem_disjSum, Finset.mem_singleton, Finset.mem_map]
    constructor
    · rintro ⟨(_|j),_,eq⟩
      · exact (Sum.inl.inj eq).symm
      · contradiction
    · rintro rfl; exact ⟨none,by decide,rfl⟩
  | inr e =>
    simp only [tilesAwayFrom, Finset.inr_mem_disjSum, Finset.mem_erase, edges, Finset.singleton_biUnion,
      Finset.mem_image, Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro ⟨(_|j),hj,eq⟩
      · contradiction
      · obtain rfl := Sum.inr.inj eq
        refine ⟨fun h => (Finset.mem_erase.mp hj).1 (congrArg some ?_),i+j,rfl⟩
        exact add_left_cancel (by simpa using side_injective a h : i+j = i+0)
    · rintro ⟨ne,j,rfl⟩
      exact ⟨some (j-i),by
        apply Finset.mem_erase.mpr
        refine ⟨fun h => ne ?_,Finset.mem_univ _⟩
        exact congrArg (side a) (sub_eq_zero.mp (Option.some.inj h)),
        by change Sum.inr (side a (i+(j-i))) = _; simp [add_comm i]⟩

private def localPackings (R : Finset SideIdx) : Finset (Finset (Option SideIdx)) :=
  patternPool.powerset.filter fun s =>
    (∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint (patternSites t) (patternSites u)) ∧ s.biUnion patternSites = R

private def tally (R : Finset SideIdx) : ℕ × ℕ :=
  (((localPackings R).filter fun s => none ∉ s).card, ((localPackings R).filter fun s => none ∈ s).card)

private theorem localCount (a : Cell) (i : SideIdx) (R : Finset SideIdx) :
    packingPoly (tilesAwayFrom {a} (side a i)) (R.map (cornerEmbedding a i)) =
      ((tally R).1 : ℕ[X]) + ((tally R).2 : ℕ[X]) * X := by
  classical
  let f := tileEmbedding a i
  let g := cornerEmbedding a i
  have pack (s : Finset (Option SideIdx)) : packs (s.map f) ↔
      ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint (patternSites t) (patternSites u) := by
    constructor
    · intro h t ht u hu ne
      apply (Finset.disjoint_map g).mp
      simpa only [g,footImage] using h (Finset.mem_map_of_mem f ht) (Finset.mem_map_of_mem f hu) (f.injective.ne ne)
    · intro h x hx y hy ne
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
      change Disjoint (sites (tileEmbedding a i t)) (sites (tileEmbedding a i u))
      simpa only [g,footImage] using
        (show Disjoint ((patternSites t).map g) ((patternSites u).map g) from (Finset.disjoint_map g).mpr (h t ht u hu fun eq => ne (congrArg f eq)))
  have span (s : Finset (Option SideIdx)) : covered (s.map f) = (s.biUnion patternSites).map g := by
    induction s using Finset.induction_on with
    | empty => simp [covered]
    | insert x s _ ih =>
      simp only [Finset.map_insert,covered, Finset.biUnion_insert, Finset.map_union,← ih,footImage,g,f]
  have pool := poolImage a i
  unfold packingPoly
  rw [← Finset.sum_filter]
  trans ∑ s ∈ localPackings R, (if none ∈ s then (X : ℕ[X]) else 1)
  · symm
    apply Finset.sum_bij (fun s _ => s.map f)
    · intro s hs
      obtain ⟨hl,pw,sv⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (pool ▸ Finset.map_subset_map.mpr (Finset.mem_powerset.mp hl)), (pack s).mpr pw,?_⟩
      rw [span,sv]
    · exact fun _ _ _ _ eq => Finset.map_injective f eq
    · intro t ht
      obtain ⟨dom,pw,sv⟩ := Finset.mem_filter.mp ht
      have sub := Finset.mem_powerset.mp dom
      rw [← pool] at sub
      obtain ⟨s,hs,rfl⟩ := Finset.subset_map_iff.mp sub
      exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,(pack s).mp pw,
        Finset.map_injective g ((span s).symm.trans sv)⟩,rfl⟩
    · intro s _
      rw [Finset.prod_map]
      by_cases hn : none ∈ s
      · rw [ite_eq_left hn,Finset.prod_eq_single none]
        · rfl
        · rintro (_|t) _ h <;> first | exact (h rfl).elim | rfl
        · exact fun h => (h hn).elim
      · rw [ite_eq_right hn]
        symm
        exact Finset.prod_eq_one fun t ht => by cases t <;> first | exact (hn ht).elim | rfl
  · rw [← Finset.sum_filter_add_sum_filter_not (localPackings R) (fun s => none ∉ s)]
    simp [tally, Finset.sum_ite, Finset.filter_filter]

private def Outward {G : Finset Cell} (H : Finset Cell) (a x : G) (i : SideIdx) :=
  ∃ w : (dualGraph G).Walk a x, w.IsPath ∧ w.snd.val ≠ a.val+dir i ∧
    ∀ y ∈ w.support, y.val ∈ H

private theorem outward_self {G H : Finset Cell} {a : G} {i : SideIdx} (ha : a.val ∈ H) :
    Outward H a a i := by
  refine ⟨.nil,.nil,fun h => adj_irrefl a.val ⟨i,h⟩,?_⟩
  simpa using ha

private theorem precede {G H S : Finset Cell} (tree : Catacondensed G)
    {a x : G} {i j : SideIdx} {c : G} (hc : c.val = a.val+dir j)
    (out : Outward S c x (j+3)) (ha : a.val ∈ H) (sub : S ⊆ H) (ne : j ≠ i) :
    Outward H a x i := by
  obtain ⟨w,pw,back,scope⟩ := out
  have adj : (dualGraph G).Adj a c := ⟨j,hc⟩
  have no : a ∉ w.support := by
    intro hu
    have e := (dual_tree tree).isAcyclic.eq_snd_of_adj_start pw adj.symm hu
    exact back ((congrArg Subtype.val e).symm.trans (by rw [hc,reverse_dir]))
  exact ⟨w.cons adj,pw.cons no,(by rw [w.snd_cons,hc]; exact distinct_directions ne),
    by intro y hy; rcases List.mem_cons.mp hy with rfl|hy; exact ha; exact sub (scope y hy)⟩

private theorem outward_path {G H : Finset Cell} {a : Cell} {i : SideIdx}
    (branch : Growth a i H) (tree : Catacondensed G) (sub : H ⊆ G)
    {x : Cell} (hx : x ∈ H) : Outward H ⟨a,sub branch.root_mem⟩ ⟨x,sub hx⟩ i := by
  induction branch generalizing x with
  | @leaf a i =>
    obtain rfl := Finset.mem_singleton.mp hx
    exact outward_self (by simp)
  | @left a i L l ih | @right a i L l ih | @straight a i L l ih =>
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact outward_self (by simp)
    · apply precede tree rfl (ih ((Finset.subset_insert a L).trans sub) h) (by simp) (Finset.subset_insert a L)
      first | exact (by decide : ∀ i : SideIdx, i+2 ≠ i) i
            | exact (by decide : ∀ i : SideIdx, i+4 ≠ i) i
            | exact (by decide : ∀ i : SideIdx, i+3 ≠ i) i
  | @fork a i L R l r ih jh =>
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact outward_self (by simp)
    · rcases Finset.mem_union.mp h with h|h
      · have sl : L ⊆ insert a (L ∪ R) := Finset.subset_union_left.trans (Finset.subset_insert ..)
        exact precede tree rfl (ih (sl.trans sub) h) (by simp) sl ((by decide : ∀ i : SideIdx, i+2 ≠ i) i)
      · have sr : R ⊆ insert a (L ∪ R) := Finset.subset_union_right.trans (Finset.subset_insert ..)
        exact precede tree rfl (jh (sr.trans sub) h) (by simp) sr ((by decide : ∀ i : SideIdx, i+4 ≠ i) i)

private def ArmPath {G : Finset Cell} (a x c : G) (S : Finset Cell) :=
  ∃ w : (dualGraph G).Walk a x, w.IsPath ∧ w.snd = c ∧
    a ≠ x ∧ ∀ y ∈ w.support, y = a ∨ y.val ∈ S

private theorem legPath {G S : Finset Cell} (tree : Catacondensed G) {a : G} {j : SideIdx}
    (b : Growth (a.val+dir j) (j+3) S) (sub : S ⊆ G) {x} (hx : x ∈ S) :
    ArmPath a ⟨x,sub hx⟩ ⟨_,sub b.root_mem⟩ S := by
  obtain ⟨w,pw,back,scope⟩ := outward_path b tree sub hx
  let c : G := ⟨_, sub b.root_mem⟩
  have adj : (dualGraph G).Adj a c := ⟨j,rfl⟩
  have no : a ∉ w.support := by
    intro hu
    have e := (dual_tree tree).isAcyclic.eq_snd_of_adj_start pw adj.symm hu
    exact back ((congrArg Subtype.val e).symm.trans (reverse_dir a.val j).symm)
  exact ⟨w.cons adj,pw.cons no,w.snd_cons _,fun eq => no (eq ▸ w.end_mem_support), by
    intro y hy
    exact (List.mem_cons.mp hy).imp id (scope y)⟩

private theorem legs_disjoint {G L R : Finset Cell} (tree : Catacondensed G) {a : G}
    {j k : SideIdx} (ne : j ≠ k) (l : Growth (a.val+dir j) (j+3) L)
    (r : Growth (a.val+dir k) (k+3) R) (sl : L ⊆ G) (sr : R ⊆ G) : Disjoint L R := by
  apply Finset.disjoint_left.mpr
  intro x xl xr
  obtain ⟨p,hp,ps,_⟩ := legPath tree l sl xl
  obtain ⟨q,hq,qs,_⟩ := legPath tree r sr xr
  have eq : p = q := Subtype.mk.inj ((dual_tree tree).isAcyclic.subsingleton_path _ _ |>.elim ⟨p,hp⟩ ⟨q,hq⟩)
  exact distinct_directions ne (congrArg Subtype.val (ps.symm.trans (eq ▸ qs)))

private theorem legs_nonadjacent {G L R : Finset Cell} (tree : Catacondensed G) {a : G}
    {j k : SideIdx} (ne : j ≠ k) (l : Growth (a.val+dir j) (j+3) L)
    (r : Growth (a.val+dir k) (k+3) R) (sl : L ⊆ G) (sr : R ⊆ G)
    {x y} (xl : x ∈ L) (yr : y ∈ R) : ¬ Adj x y := by
  intro adj
  obtain ⟨p,hp,_,ax,scopeP⟩ := legPath tree l sl xl
  obtain ⟨q,hq,_,ay,scopeQ⟩ := legPath tree r sr yr
  have dis := Finset.disjoint_left.mp (legs_disjoint tree ne l r sl sr)
  have no : (⟨x,sl xl⟩ : G) ∉ q.support := fun h =>
    (scopeQ _ h).elim (fun e => ax e.symm) (dis xl)
  have mem := (dual_tree tree).isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq adj no
  exact (scopeP _ mem).elim (fun e => ay e.symm) (fun h => dis h yr)

theorem Growth.catacondensed_of_subset {G H : Finset Cell} {a i} (b : Growth a i H)
    (tree : Catacondensed G) (sub : H ⊆ G) : Catacondensed H := by
  let f : dualGraph H →g dualGraph G := ⟨fun x => ⟨x.val,sub x.property⟩,fun h => h⟩
  apply (catacondensed_iff_tree _).mpr
  refine ⟨?_,(dual_tree tree).isAcyclic.comap f (fun _ _ h => Subtype.ext (congrArg (fun y : G => y.val) h))⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a,b.root_mem⟩,?_⟩
  intro x
  obtain ⟨p,_,_,scope⟩ := outward_path b tree sub x.property
  let S : Set G := {y | y.val ∈ H}
  let back : (dualGraph G).induce S →g dualGraph H := ⟨fun y => ⟨y.val.val,y.property⟩,fun h => h⟩
  exact ⟨(p.induce S scope).map back⟩

private theorem side_mem (a : Cell) (j : SideIdx) : side a j ∈ sides a :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

private theorem side_card (a : Cell) (i : SideIdx) : (side a i).toFinset.card = 2 := by
  have ne : corner a i ≠ corner a (i+1) := (corner_injective a).ne ((by decide : ∀ i : SideIdx, i ≠ i+1) i)
  simp [side,Sym2.toFinset_mk_eq,ne]

private theorem vertsOfCell {a : Cell} {H : Finset Cell} (ha : a ∈ H) : corners a ⊆ vertices H :=
  fun _ hv => Finset.mem_biUnion.mpr ⟨a,ha,hv⟩

private theorem edgesOfCell {a : Cell} {H : Finset Cell} (ha : a ∈ H) : sides a ⊆ edges H :=
  fun _ he => Finset.mem_biUnion.mpr ⟨a,ha,he⟩

private theorem child_only {G S : Finset Cell} (tree : Catacondensed G) {a : G} {j : SideIdx}
    (b : Growth (a.val+dir j) (j+3) S) (sub : S ⊆ G) :
    a.val ∉ S ∧ ∀ x ∈ S, Adj a.val x → x = a.val+dir j := by
  constructor
  · intro h
    obtain ⟨_,_,_,ne,_⟩ := legPath tree b sub h
    exact ne rfl
  · intro x hx ax
    obtain ⟨w,pw,hs,_,_⟩ := legPath tree b sub hx
    have e := (dual_tree tree).isAcyclic.eq_snd_of_adj_start pw (show (dualGraph G).Adj a ⟨x,sub hx⟩ from ax)
      w.end_mem_support
    exact congrArg Subtype.val (e.trans hs)

private structure Interface (A B : Finset Cell) (a : Cell) (j : SideIdx) : Prop where
  root : a ∈ A
  child : a+dir j ∈ B
  apart : Disjoint A B
  only : ∀ x ∈ A, ∀ y ∈ B, Adj x y → x = a ∧ y = a+dir j

private theorem single_interface {G B : Finset Cell} (tree : Catacondensed G)
    {a : G} {j : SideIdx} (b : Growth (a.val+dir j) (j+3) B) (sub : B ⊆ G) :
    Interface {a.val} B a.val j := by
  have h := child_only tree b sub
  refine ⟨by simp,b.root_mem,by simpa using h.1,?_⟩
  intro x hx y hy adj
  obtain rfl := Finset.mem_singleton.mp hx
  exact ⟨rfl,h.2 _ hy adj⟩

private theorem fork_interface {G L R : Finset Cell} (tree : Catacondensed G)
    {a : G} {j k : SideIdx} (ne : j ≠ k) (l : Growth (a.val+dir j) (j+3) L)
    (r : Growth (a.val+dir k) (k+3) R) (sl : L ⊆ G) (sr : R ⊆ G) :
    Interface (insert a.val L) R a.val k := by
  have h := child_only tree r sr
  refine ⟨Finset.mem_insert_self ..,r.root_mem,Finset.disjoint_insert_left.mpr ⟨h.1,legs_disjoint tree ne l r sl sr⟩,?_⟩
  intro x hx y hy adj
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨rfl,h.2 _ hy adj⟩
  · exact (legs_nonadjacent tree ne l r sl sr hx hy adj).elim

private theorem Interface.vertex_overlap {A B a j} (h : Interface A B a j) :
    vertices A ∩ vertices B = (side a j).toFinset := by
  rw [← shared_vertices_side]
  ext v
  simp only [vertices, Finset.mem_inter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x,hx,vx⟩,y,hy,vy⟩
    have ne : x ≠ y := fun e => Finset.disjoint_left.mp h.apart hx (e ▸ hy)
    obtain ⟨rfl,rfl⟩ := h.only _ hx _ hy (adj_of_common_vertex ne vx vy)
    exact ⟨vx,vy⟩
  · rintro ⟨vx,vy⟩
    exact ⟨⟨_,h.root,vx⟩,_,h.child,vy⟩

private theorem Interface.edge_overlap {A B a j} (h : Interface A B a j) :
    edges A ∩ edges B = {side a j} := by
  have sh : side a j ∈ sides (a+dir j) := side_add_opposite a j ▸ side_mem (a+dir j) (j+3)
  have small : sides a ∩ sides (a+dir j) = {side a j} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨side_mem ..,sh⟩))
      (by simp [adj_shared_edges (show Adj a (a+dir j) from ⟨j,rfl⟩)])).symm
  ext e
  simp only [edges,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
    have ne : x ≠ y := fun eq => Finset.disjoint_left.mp h.apart hx (eq ▸ hy)
    obtain ⟨v,w⟩ := e
    have ve : v ∈ s(v,w).toFinset := by simp
    obtain ⟨rfl,rfl⟩ := h.only _ hx _ hy (adj_of_common_vertex ne (endpoints_subset ex ve) (endpoints_subset ey ve))
    exact Finset.mem_singleton.mp (small ▸ Finset.mem_inter.mpr ⟨ex,ey⟩)
  · rintro rfl
    exact ⟨⟨_,h.root,side_mem ..⟩,_,h.child,sh⟩

private def region (H : Finset Cell) (a : Cell) (i : SideIdx) (R : Finset SideIdx) :=
  (vertices H \ corners a) ∪ R.map (cornerEmbedding a i)

private noncomputable def crossSection (H : Finset Cell) (a : Cell) (i : SideIdx) (R : Finset SideIdx) :=
  packingPoly (tilesAwayFrom H (side a i)) (region H a i R)

private noncomputable def initial (R : Finset SideIdx) : ℕ[X] :=
  ((tally R).1 : ℕ[X]) + ((tally R).2 : ℕ[X])*X

private abbrev endPair (k : SideIdx) := patternSites (some k)

private noncomputable def addPort (k : SideIdx) (u c : ℕ[X])
    (f : Finset SideIdx → ℕ[X]) (R : Finset SideIdx) : ℕ[X] :=
  f R * u + if endPair k ⊆ R then f (R \ endPair k) * c else 0

private theorem slice_single (a : Cell) (i : SideIdx) : crossSection {a} a i = initial := by
  funext R
  simpa only [crossSection,region,corners,vertices,Finset.singleton_biUnion,Finset.sdiff_self,Finset.empty_union,initial]
    using localCount a i R

private theorem region_full {H : Finset Cell} {a : Cell} (ha : a ∈ H) (i : SideIdx) :
    region H a i Finset.univ = vertices H := by
  rw [region,cornerImage,Finset.sdiff_union_of_subset (vertsOfCell ha)]

private theorem pairImage (a : Cell) (i k : SideIdx) :
    (endPair k).map (cornerEmbedding a i) = (side a (i+k)).toFinset := footImage a i (some k)

private theorem region_hole (H : Finset Cell) (a : Cell) (i : SideIdx) (R : Finset SideIdx)
    (k : SideIdx) : region H a i (R \ endPair k) = region H a i R \ (side a (i+k)).toFinset := by
  have sub := endpoints_subset (side_mem a (i+k))
  simp only [region,Finset.map_sdiff,pairImage,Finset.union_sdiff_distrib]
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.sdiff_disjoint.mono_right sub)]

private theorem port_slice {H : Finset Cell} {a : Cell} (ha : a ∈ H) (i : SideIdx) :
    usingSide H (side a i) = crossSection H a i (Finset.univ \ endPair 0) ∧
    avoidingSide H (side a i) = crossSection H a i Finset.univ := by
  simp [crossSection, region_hole,region_full ha, use_packing (edgesOfCell ha (side_mem a i)),avoid_packing]

private theorem child_even {B : Finset Cell} (t : Catacondensed B) {e : Edge}
    (he : e ∈ edges B) (two : e.toFinset.card = 2) :
    Even (vertices B \ e.toFinset).card := by
  rw [Finset.card_sdiff_of_subset (edge_verts he),(counts t).1,two]
  exact ⟨2*B.card,by omega⟩

private theorem covered_branch (H : Finset Cell) (e : Edge) : covered (tilesAwayFrom H e) = vertices H := by
  rw [tilesAwayFrom,covered_disjSum,Finset.union_eq_left]
  intro v hv
  obtain ⟨f,hf,vf⟩ := Finset.mem_biUnion.mp hv
  exact edge_verts (Finset.mem_of_mem_erase hf) vf

private theorem pool_even (H : Finset Cell) (e : Edge) {z : Tile}
    (hz : z ∈ tilesAwayFrom H e) : Even (sites z).card := by
  cases z with
  | inl a => rw [sites,faceVerts_card]; decide
  | inr f =>
    obtain ⟨a,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase (Finset.inr_mem_disjSum.mp hz))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    rw [sites,side_card]
    decide

private theorem region_logic {a b f p m : Prop} (ov : a ∧ b ↔ p) (fa : f → a) (pf : p → f) :
    ((a ∨ b) ∧ ¬ f ∨ m) ↔ (a ∧ ¬ f ∨ m) ∨ b ∧ ¬ p := by tauto

private theorem attach_slice {A B a i k} (h : Interface A B a (i+k))
    (tree : Catacondensed B) (nk : k ≠ 0) :
    crossSection (A ∪ B) a i = addPort k (usingSide B (side a (i+k))) (avoidingSide B (side a (i+k))) (crossSection A a i) := by
  classical
  let e := side a (i+k)
  let parent := side a i
  let P := e.toFinset
  let I := vertices B \ P
  have ep : e ≠ parent := fun eq => nk (add_left_cancel (by simpa [e,parent] using side_injective a eq : i+k = i+0))
  have ev := h.edge_overlap
  have vv := h.vertex_overlap
  change edges A ∩ edges B = {e} at ev
  change vertices A ∩ vertices B = P at vv
  have eA : e ∈ edges A := edgesOfCell h.root (side_mem ..)
  have parA : parent ∈ edges A := edgesOfCell h.root (side_mem ..)
  have eB : e ∈ edges B := (Finset.mem_inter.mp (ev.symm ▸ Finset.mem_singleton_self e)).2
  have parB : parent ∉ edges B := fun h => ep.symm (Finset.mem_singleton.mp (ev ▸ Finset.mem_inter.mpr ⟨parA,h⟩))
  have footprint : P ⊆ corners a := endpoints_subset (side_mem ..)
  have vertApart : Disjoint (vertices A) I := by
    apply Finset.disjoint_left.mpr
    intro x ax ix
    exact (Finset.mem_sdiff.mp ix).2 (vv ▸ Finset.mem_inter.mpr ⟨ax,(Finset.mem_sdiff.mp ix).1⟩)
  have tilesApart : Disjoint (tilesAwayFrom A parent) (tilesAwayFrom B e) := by
    apply Finset.disjoint_left.mpr
    rintro (x|f) hx hy
    · exact Finset.disjoint_left.mp h.apart (Finset.inl_mem_disjSum.mp hx) (Finset.inl_mem_disjSum.mp hy)
    · have af := Finset.inr_mem_disjSum.mp hx
      have bf := Finset.inr_mem_disjSum.mp hy
      exact (Finset.ne_of_mem_erase bf) (Finset.mem_singleton.mp (ev ▸
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase af,Finset.mem_of_mem_erase bf⟩))
  have pools : tilesAwayFrom (A ∪ B) parent = tilesAwayFrom A parent ∪ tilesAwayFrom B e := by
    ext z
    cases z with
    | inl x => simp [tilesAwayFrom]
    | inr f =>
      simp only [tilesAwayFrom,Finset.inr_mem_disjSum,Finset.mem_erase,Finset.mem_union]
      rw [show edges (A ∪ B) = edges A ∪ edges B from Finset.union_biUnion]
      simp only [Finset.mem_union]
      by_cases fe : f = e
      · subst f; simp [ep,eA]
      · by_cases fp : f = parent
        · subst f; simp [parB]
        · simp [fp,fe]
  have fullB : I ∪ P = vertices B := Finset.sdiff_union_of_subset (edge_verts eB)
  funext R
  let Q := region A a i R
  have Qsub : Q ⊆ vertices A := Finset.union_subset Finset.sdiff_subset
    ((Finset.map_subset_map.mpr (Finset.subset_univ R)).trans ((cornerImage a i) ▸ vertsOfCell h.root))
  have regions : region (A ∪ B) a i R = Q ∪ I := by
    have fa := vertsOfCell h.root
    ext x
    have ov := Finset.ext_iff.mp vv x
    simp only [Finset.mem_inter] at ov
    have faX : x ∈ corners a → x ∈ vertices A := fun hx => fa hx
    have fpX : x ∈ P → x ∈ corners a := fun hx => footprint hx
    simp only [region,Q,I,show vertices (A ∪ B) = vertices A ∪ vertices B from Finset.union_biUnion,
      Finset.mem_union,Finset.mem_sdiff]
    exact region_logic ov faX fpX
  have en : P ⊆ Q ↔ endPair k ⊆ R := by
    rw [← Finset.map_subset_map (f := cornerEmbedding a i),pairImage]
    constructor
    · intro h x hx
      exact (Finset.mem_union.mp (h hx)).resolve_left (fun no => (Finset.mem_sdiff.mp no).2 (footprint hx))
    · exact fun h => h.trans Finset.subset_union_right
  unfold crossSection addPort
  rw [regions,pools,tilePoly_glue tilesApart (covered_branch A parent ▸ vertApart)
    (vertApart.mono_left Qsub) (show Disjoint I P from Finset.sdiff_disjoint)
    (by rw [fullB,covered_branch]) (side_card ..) (child_even tree eB (side_card ..))
    (fun z hz => pool_even B e hz)]
  simp only [en,fullB,region_hole,use_packing eB,avoid_packing,Q,I,P,e,parent]


private abbrev allCorners : Finset SideIdx := Finset.univ
private abbrev vacantCorners := allCorners \ endPair 0

private theorem initial_table :
    tally allCorners = (1, 1) ∧
    tally (allCorners \ endPair 0) = (1, 0) ∧
    tally (allCorners \ endPair 2) = (0, 0) ∧
    tally (allCorners \ endPair 3) = (1, 0) ∧
    tally (allCorners \ endPair 4) = (0, 0) ∧
    tally ((allCorners \ endPair 0) \ endPair 2) = (1, 0) ∧
    tally ((allCorners \ endPair 0) \ endPair 3) = (0, 0) ∧
    tally ((allCorners \ endPair 0) \ endPair 4) = (1, 0) ∧
    tally ((allCorners \ endPair 4) \ endPair 2) = (0, 0) ∧
    tally (((allCorners \ endPair 0) \ endPair 4) \ endPair 2) = (1, 0) := by decide +kernel

theorem leaf_profile (a : Cell) (i : Fin 6) :
    usingSide {a} (side a i) = 1 ∧ avoidingSide {a} (side a i) = 1 + X := by
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_singleton_self a) i
  rw [hu,hc,slice_single]
  obtain ⟨full,vacant,_⟩ := initial_table
  simp [initial,full,vacant]

private theorem angular_table (k : SideIdx) (hk : k = 2 ∨ k = 4) (u c : ℕ[X]) :
    addPort k u c initial vacantCorners = u+c ∧
    addPort k u c initial allCorners = (1+X)*u := by
  obtain ⟨f,v,f2,_,f4,v2,_,v4,_,_⟩ := initial_table
  rcases hk with rfl|rfl
  · have hv : endPair 2 ⊆ vacantCorners := by decide
    simp [addPort,initial,hv,vacantCorners,f,v,f2,v2]
  · have hv : endPair 4 ⊆ vacantCorners := by decide
    simp [addPort,initial,hv,vacantCorners,f,v,f4,v4]

private theorem straight_table (u c : ℕ[X]) :
    addPort 3 u c initial vacantCorners = u ∧
    addPort 3 u c initial allCorners = c+(1+X)*u := by
  obtain ⟨f,v,_,f3,_,_,v3,_,_,_⟩ := initial_table
  have hv : endPair 3 ⊆ vacantCorners := by decide
  simp [addPort,initial,hv,vacantCorners,f,v,f3,v3,add_comm]

private theorem fork_table (u c v d : ℕ[X]) :
    addPort 4 v d (addPort 2 u c initial) vacantCorners = (u+c)*(v+d) ∧
    addPort 4 v d (addPort 2 u c initial) allCorners = (1+X)*(u*v) := by
  obtain ⟨f,z,f2,_,f4,z2,_,z4,f42,z42⟩ := initial_table
  have h4 : endPair 4 ⊆ vacantCorners := by decide
  have h2 : endPair 2 ⊆ vacantCorners := by decide
  have h24 : endPair 2 ⊆ vacantCorners \ endPair 4 := by decide
  have hF : endPair 2 ⊆ allCorners \ endPair 4 := by decide
  simp [addPort,initial,h4,h2,h24,hF,vacantCorners,f,z,f2,f4,z2,z4,f42,z42]
  constructor <;> ring

private theorem slice_one {a : Cell} {i k : SideIdx} {B : Finset Cell}
    (b : Growth (a+dir (i+k)) (i+k+3) B) (tree : Catacondensed (insert a B))
    (nk : k ≠ 0) :
    crossSection (insert a B) a i = addPort k (usingSide B (side a (i+k))) (avoidingSide B (side a (i+k))) initial := by
  let av : (insert a B : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  have sub := Finset.subset_insert a B
  have intf := single_interface tree (a := av) b sub
  simpa only [Finset.singleton_union,slice_single] using attach_slice intf (b.catacondensed_of_subset tree sub) nk

theorem angular_profile {a : Cell} {i k : SideIdx} {B : Finset Cell}
    (hk : k = 2 ∨ k = 4) (b : Growth (a+dir (i+k)) (i+k+3) B)
    (tree : Catacondensed (insert a B)) :
    usingSide (insert a B) (side a i) = usingSide B (side a (i+k)) + avoidingSide B (side a (i+k)) ∧
    avoidingSide (insert a B) (side a i) = (1+X)*usingSide B (side a (i+k)) := by
  have nk : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_insert_self a B) i
  rw [hu,hc,slice_one b tree nk]
  exact angular_table k hk _ _

theorem straight_profile {a : Cell} {i : SideIdx} {B : Finset Cell}
    (b : Growth (a+dir (i+3)) (i+3+3) B) (tree : Catacondensed (insert a B)) :
    usingSide (insert a B) (side a i) = usingSide B (side a (i+3)) ∧
    avoidingSide (insert a B) (side a i) = avoidingSide B (side a (i+3)) + (1+X)*usingSide B (side a (i+3)) := by
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_insert_self a B) i
  rw [hu,hc,slice_one b tree (by decide)]
  exact straight_table _ _

theorem fork_profile {a : Cell} {i : SideIdx} {L R : Finset Cell}
    (l : Growth (a+dir (i+2)) (i+2+3) L) (r : Growth (a+dir (i+4)) (i+4+3) R)
    (tree : Catacondensed (insert a (L ∪ R))) :
    usingSide (insert a (L ∪ R)) (side a i) = (usingSide L (side a (i+2))+avoidingSide L (side a (i+2))) *
        (usingSide R (side a (i+4))+avoidingSide R (side a (i+4))) ∧
    avoidingSide (insert a (L ∪ R)) (side a i) = (1+X)*(usingSide L (side a (i+2))*usingSide R (side a (i+4))) := by
  let av : (insert a (L ∪ R) : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  have sl : L ⊆ insert a (L ∪ R) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have sr : R ⊆ insert a (L ∪ R) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have al : insert a L ⊆ insert a (L ∪ R) := Finset.insert_subset_insert _ Finset.subset_union_left
  have nk : i+2 ≠ i+4 := (by decide : ∀ i : SideIdx, i+2 ≠ i+4) i
  have intf := fork_interface tree (a := av) nk l r sl sr
  have first := slice_one l ((Growth.left l).catacondensed_of_subset tree al) (by decide)
  have second := attach_slice intf (r.catacondensed_of_subset tree sr) (by decide : (4 : SideIdx) ≠ 0)
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_insert_self a (L ∪ R)) i
  rw [Finset.insert_union] at second
  rw [hu,hc,second,first]
  exact fork_table _ _ _ _

theorem growth_insert_card {a : Cell} {j : Fin 6} {B : Finset Cell}
    (b : Growth (a+dir j) (j+3) B) (tree : Catacondensed (insert a B)) :
    (insert a B).card = B.card + 1 := by
  let av : (insert a B : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  exact Finset.card_insert_of_notMem (child_only tree (a := av) b (Finset.subset_insert a B)).1

theorem growth_fork_card {a : Cell} {i : Fin 6} {L R : Finset Cell}
    (l : Growth (a+dir (i+2)) (i+2+3) L) (r : Growth (a+dir (i+4)) (i+4+3) R)
    (tree : Catacondensed (insert a (L ∪ R))) :
    (insert a (L ∪ R)).card = L.card + R.card + 1 := by
  let av : (insert a (L ∪ R) : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  have sl : L ⊆ insert a (L ∪ R) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have sr : R ⊆ insert a (L ∪ R) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hl := (child_only tree (a := av) l sl).1
  have hr := (child_only tree (a := av) r sr).1
  have dis := legs_disjoint tree (a := av) ((by decide : ∀ i : Fin 6, i+2 ≠ i+4) i) l r sl sr
  rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_union.mp h).elim hl hr), Finset.card_union_of_disjoint dis]

/-- Extend through the outgoing side repeatedly, preserving the outgoing orientation. -/
def linearChain (a : Cell) (i : Fin 6) (H : Finset Cell) : ℕ → Cell × Finset Cell
  | 0 => (a,H)
  | n+1 =>
    let (c,B) := linearChain a i H n
    (c+dir i,insert (c+dir i) B)

private theorem run_branch {a i H} (b : Growth a i H) (n : ℕ) :
    Growth (linearChain a i H n).1 i (linearChain a i H n).2 := by
  induction n with
  | zero => exact b
  | succ n ih =>
    apply Growth.straight
    simpa only [linearChain,reverse_dir,show i+3+3 = i from (by decide : ∀ i : Fin 6, i+3+3 = i) i] using ih

theorem straight_run_profile {a i H} (b : Growth a i H) (n : ℕ)
    (tree : Catacondensed (linearChain a i H n).2) :
    usingSide (linearChain a i H n).2 (side (linearChain a i H n).1 i) = usingSide H (side a i) ∧
    avoidingSide (linearChain a i H n).2 (side (linearChain a i H n).1 i) =
      avoidingSide H (side a i) + (n : ℕ[X])*(1+X)*usingSide H (side a i) := by
  induction n with
  | zero => simp [linearChain]
  | succ n ih =>
    let c := (linearChain a i H n).1
    let B := (linearChain a i H n).2
    have cur : Growth c i B := run_branch b n
    have old := ih (cur.catacondensed_of_subset tree (Finset.subset_insert (c+dir i) B))
    have move : Growth (c+dir i+dir (i+3)) (i+3+3) B := by
      simpa only [reverse_dir,show i+3+3 = i from (by decide : ∀ i : Fin 6, i+3+3 = i) i] using cur
    have step := straight_profile move tree
    simp only [side_add_opposite] at step
    change usingSide (insert (c+dir i) B) (side (c+dir i) i) = _ ∧
      avoidingSide (insert (c+dir i) B) (side (c+dir i) i) = _
    rw [step.1,step.2]
    change usingSide B (side c i) = _ ∧ avoidingSide B (side c i) = _ at old
    rw [old.1,old.2,Nat.cast_succ]
    exact ⟨rfl,by ring⟩

end FormalChemResearch.ZZ.Blocks
