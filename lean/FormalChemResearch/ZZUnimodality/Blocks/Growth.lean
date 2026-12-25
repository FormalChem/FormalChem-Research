module

public import FormalChemResearch.ZZUnimodality.Blocks.Packing

@[expose] public section
namespace FormalChemResearch.ZZ.Blocks
open Polynomial
theorem adj_irrefl (a : Cell) : ¬ Adj a a := fun h => ((adj_iff_bounds _ _).mp h).1 rfl

theorem adj_symm {a b : Cell} (h : Adj a b) : Adj b a := by
  rw [adj_iff_bounds] at h ⊢
  exact ⟨h.1.symm,by omega⟩

theorem dir_injective : Function.Injective dir := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem endpoints_subset {a : Cell} {e : Edge} (h : e ∈ sides a) : e.toFinset ⊆ corners a := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  intro v hv
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl|rfl <;> simp [corners]

theorem adj_of_common_vertex {a b : Cell} {v : Vertex} (ne : a ≠ b)
    (ha : v ∈ corners a) (hb : v ∈ corners b) : Adj a b :=
  contact ne (v := v) (by simpa [vertices,corners] using ha) (by simpa [vertices,corners] using hb)

theorem adj_shared_edges {a b : Cell} (h : Adj a b) : (sides a ∩ sides b).card = 1 := by
  simpa [edges,sides] using (common h).2

theorem faceVerts_card (a : Cell) : (corners a).card = 6 := by
  simpa [vertices,corners] using six_vertices a

theorem side_add_opposite (a : Cell) (i : Fin 6) :
    side (a+dir i) (i+3) = side a i := by
  have h : side (dir i) (i+3) = side 0 i := by fin_cases i <;> decide
  have e := congrArg (Sym2.map (shift a)) h
  simpa only [side,Sym2.map_mk, ← shift_corner,add_zero] using e

theorem shared_vertices_side (a : Cell) (i : Fin 6) :
    corners a ∩ corners (a+dir i) = (side a i).toFinset := by
  have e : side a i ∈ sides a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have e' : side a i ∈ sides (a+dir i) := by
    rw [← side_add_opposite]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_inter (endpoints_subset e) (endpoints_subset e'))
  have hc := (common (show Adj a (a+dir i) from ⟨i,rfl⟩)).1
  simp only [vertices,Finset.singleton_biUnion] at hc
  have ne := (corner_injective a).ne (show i ≠ i+1 by fin_cases i <;> decide)
  simpa [side,Sym2.toFinset_mk_eq,ne,corners] using hc.le

theorem noTriangleCore {H : System} (t : Catacondensed H)
    (B : Set Cell) (sub : ∀ c ∈ B, c ∈ H)
    (two : ∀ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ Adj a b ∧ Adj a c) :
    ∀ a, a ∉ B := by
  intro x hx
  apply no_core (fun y => y ∈ B) t _ x (sub _ hx) hx
  intro a _ ha
  obtain ⟨b,hb,c,hc,n,ab,ac⟩ := two a ha
  exact ⟨b,sub _ hb,c,sub _ hc,ab,ac,n,hb,hc⟩

/-- A rooted construction, indexed by its actual cells, root cell and incoming side. -/
inductive Growth : Cell → Fin 6 → Finset Cell → Prop
  | leaf {a i} : Growth a i {a}
  | left {a i L} : Growth (a + dir (i+2)) (i+2+3) L →
      Growth a i (insert a L)
  | right {a i R} : Growth (a + dir (i+4)) (i+4+3) R →
      Growth a i (insert a R)
  | fork {a i L R} : Growth (a + dir (i+2)) (i+2+3) L →
      Growth (a + dir (i+4)) (i+4+3) R → Growth a i (insert a (L ∪ R))
  | straight {a i S} : Growth (a + dir (i+3)) (i+3+3) S →
      Growth a i (insert a S)

theorem Growth.root_mem {a i H} (h : Growth a i H) : a ∈ H := by
  cases h <;> simp

private abbrev Allowed (i j : Fin 6) := j = i+2 ∨ j = i+3 ∨ j = i+4

def FreePort (H : Finset Cell) (a : Cell) (i : Fin 6) : Prop :=
  ∀ j, a + dir j ∈ H → j = i+2 ∨ j = i+3 ∨ j = i+4

theorem reverse_dir (a : Cell) (i : Fin 6) : a + dir i + dir (i+3) = a := by
  have h : dir i + dir (i+3) = 0 := by fin_cases i <;> decide
  rw [add_assoc, h, add_zero]

theorem distinct_directions {a : Cell} {i j : Fin 6} (ne : i ≠ j) :
    a + dir i ≠ a + dir j := fun e => ne (dir_injective (add_left_cancel e))

theorem shared_sides_separated {H : Finset Cell} (tree : Catacondensed H)
    {a : Cell} (ha : a ∈ H) {i j : Fin 6} (hi : a+dir i ∈ H) (hj : a+dir j ∈ H)
    (ne : j ≠ i) : j = i+2 ∨ j = i+3 ∨ j = i+4 := by
  by_contra no
  have bad : Adj (dir i) (dir j) := by
    have claim : ∀ i j : Fin 6, j ≠ i → ¬ Allowed i j →
        ∃ k : Fin 6, dir j = dir i + dir k := by decide
    exact claim i j ne no
  obtain ⟨k,hk⟩ := bad
  have ij : Adj (a+dir i) (a+dir j) := ⟨k,by rw [hk,add_assoc]⟩
  let b := a+dir i
  let c := a+dir j
  have ab : Adj a b := ⟨i,rfl⟩
  have ac : Adj a c := ⟨j,rfl⟩
  have ab' : a ≠ b := fun e => adj_irrefl a (e ▸ ab)
  have ac' : a ≠ c := fun e => adj_irrefl a (e ▸ ac)
  have bc' : b ≠ c := (distinct_directions ne).symm
  let T : Set Cell := {x | x = a ∨ x = b ∨ x = c}
  apply noTriangleCore tree T _ _ a (Or.inl rfl)
  · rintro x (rfl|rfl|rfl) <;> assumption
  · rintro x (rfl|rfl|rfl)
    · exact ⟨b,Or.inr (Or.inl rfl),c,Or.inr (Or.inr rfl),bc',ab,ac⟩
    · exact ⟨a,Or.inl rfl,c,Or.inr (Or.inr rfl),ac',adj_symm ab,ij⟩
    · exact ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),ab',adj_symm ac,adj_symm ij⟩

private theorem enter_child {G : Finset Cell} (tree : Catacondensed G)
    {a : Cell} {j : Fin 6} (ha : a ∈ G) (hc : a+dir j ∈ G) {S : Finset Cell}
    (sub : S ⊆ G) (fresh : a ∉ S) : FreePort S (a+dir j) (j+3) := by
  intro k hk
  apply shared_sides_separated tree hc (i := j+3) (by simpa [reverse_dir] using ha) (sub hk)
  rintro rfl
  exact fresh (by simpa [reverse_dir] using hk)

private theorem new_child_allowed {G : Finset Cell} (tree : Catacondensed G)
    {a p b : Cell} {j k : Fin 6} (ha : a ∈ G) (hc : a+dir j ∈ G)
    (hb : b ∈ G) (ne : b ≠ a) (hbdir : b = p+dir k) (eq : p = a+dir j) :
    Allowed (j+3) k := by
  subst p
  subst b
  apply shared_sides_separated tree hc (i := j+3) (by simpa [reverse_dir] using ha) hb
  rintro rfl
  exact ne (reverse_dir _ _)

private theorem grow_branch {a i H} (h : Growth a i H)
    {G : Finset Cell} (tree : Catacondensed G) (sub : H ⊆ G)
    {p b : Cell} {k : Fin 6} (hp : p ∈ H) (hb : b ∈ G) (fresh : b ∉ H)
    (eq : b = p+dir k) (ad : p = a → Allowed i k) : Growth a i (insert b H) := by
  induction h with
  | leaf =>
    have pa := Finset.mem_singleton.mp hp
    subst p
    rcases ad rfl with hk|hk|hk <;> subst k <;> subst b <;> rw [Finset.pair_comm]
    · exact .left .leaf
    · exact .straight .leaf
    · exact .right .leaf
  | @left a i L l ih =>
    have ha := sub (Finset.mem_insert_self a L)
    have sl := (Finset.subset_insert a L).trans sub
    have al := sl l.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a L)
    by_cases pa : p = a
    · subst p
      have hd : k ≠ i+2 := fun h => fresh (Finset.mem_insert_of_mem (eq ▸ h ▸ l.root_mem))
      have sep := shared_sides_separated tree ha al (eq ▸ hb) hd
      have choice := ad rfl
      have four : k = i+4 := by
        exact (by decide : ∀ i k : Fin 6, Allowed i k → Allowed (i+2) k → k = i+4) i k choice sep
      subst k
      subst b
      simpa only [Finset.union_singleton, Finset.insert_comm] using (Growth.fork l .leaf)
    · have more := ih sl ((Finset.mem_insert.mp hp).resolve_left pa)
            (fun h => fresh (Finset.mem_insert_of_mem h)) (new_child_allowed tree ha al hb ba eq)
      rw [Finset.insert_comm]
      exact .left more
  | @right a i R r ih =>
    have ha := sub (Finset.mem_insert_self a R)
    have sr := (Finset.subset_insert a R).trans sub
    have ar := sr r.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a R)
    by_cases pa : p = a
    · subst p
      have hd : k ≠ i+4 := fun h => fresh (Finset.mem_insert_of_mem (eq ▸ h ▸ r.root_mem))
      have sep := shared_sides_separated tree ha ar (eq ▸ hb) hd
      have two : k = i+2 :=
        (by decide : ∀ i k : Fin 6, Allowed i k → Allowed (i+4) k → k = i+2) i k (ad rfl) sep
      subst k
      subst b
      simpa only [Finset.singleton_union, Finset.insert_comm] using (Growth.fork .leaf r)
    · have more := ih sr ((Finset.mem_insert.mp hp).resolve_left pa)
            (fun h => fresh (Finset.mem_insert_of_mem h)) (new_child_allowed tree ha ar hb ba eq)
      rw [Finset.insert_comm]
      exact .right more
  | @straight a i S s ih =>
    have ha := sub (Finset.mem_insert_self a S)
    have ss := (Finset.subset_insert a S).trans sub
    have as' := ss s.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a S)
    by_cases pa : p = a
    · subst p
      have hd : k ≠ i+3 := fun h => fresh (Finset.mem_insert_of_mem (eq ▸ h ▸ s.root_mem))
      have sep := shared_sides_separated tree ha as' (eq ▸ hb) hd
      exact False.elim ((by decide : ∀ i k : Fin 6, Allowed i k → ¬ Allowed (i+3) k)
        i k (ad rfl) sep)
    · have more := ih ss ((Finset.mem_insert.mp hp).resolve_left pa)
            (fun h => fresh (Finset.mem_insert_of_mem h)) (new_child_allowed tree ha as' hb ba eq)
      rw [Finset.insert_comm]
      exact .straight more
  | @fork a i L R l r ihl ihr =>
    have ha := sub (Finset.mem_insert_self a (L ∪ R))
    have sl := Finset.subset_union_left.trans ((Finset.subset_insert a (L ∪ R)).trans sub)
    have sr := Finset.subset_union_right.trans ((Finset.subset_insert a (L ∪ R)).trans sub)
    have al := sl l.root_mem
    have ar := sr r.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a (L ∪ R))
    by_cases pa : p = a
    · subst p
      have nl : k ≠ i+2 := fun h =>
        fresh (Finset.mem_insert_of_mem (Finset.mem_union_left _ (eq ▸ h ▸ l.root_mem)))
      have nr : k ≠ i+4 := fun h =>
        fresh (Finset.mem_insert_of_mem (Finset.mem_union_right _ (eq ▸ h ▸ r.root_mem)))
      have sep := shared_sides_separated tree ha al (eq ▸ hb) nl
      exact (nr ((by decide : ∀ i k : Fin 6, Allowed i k → Allowed (i+2) k → k = i+4)
        i k (ad rfl) sep)).elim
    · rcases Finset.mem_union.mp ((Finset.mem_insert.mp hp).resolve_left pa) with hp | hp
      · have more := ihl sl hp (fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
            (new_child_allowed tree ha al hb ba eq)
        rw [Finset.insert_comm, ← Finset.insert_union]
        exact .fork more r
      · have more := ihr sr hp (fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
            (new_child_allowed tree ha ar hb ba eq)
        rw [Finset.insert_comm, ← Finset.union_insert]
        exact .fork l more

/-- Every admissible root port gives a bottom-up construction of the actual lattice cell set. -/
theorem grow_at {H : Finset Cell} (tree : Catacondensed H)
    {a : Cell} (ha : a ∈ H) (i : Fin 6) (ad : FreePort H a i) : Growth a i H := by
  induction tree generalizing a i with
  | start c =>
    obtain rfl := Finset.mem_singleton.mp ha
    exact .leaf
  | @attach H b t fresh one ih =>
    have full := Catacondensed.attach (a := b) t fresh one
    obtain ⟨p,⟨hp,j,hj⟩,_⟩ := one
    have bp : Adj b p := ⟨j,hj⟩
    rcases Finset.mem_insert.mp ha with rfl|ha
    · have ch := ad j (Finset.mem_insert_of_mem (hj ▸ hp))
      have childAd := enter_child full (Finset.mem_insert_self a H)
        (Finset.mem_insert_of_mem (hj ▸ hp)) (Finset.subset_insert a H) fresh
      have child := ih (hj ▸ hp) (j+3) childAd
      rcases ch with hj|hj|hj <;> subst j
      · exact .left child
      · exact .straight child
      · exact .right child
    · obtain ⟨k,hk⟩ := adj_symm bp
      have old := ih ha i (fun j hj => ad j (Finset.mem_insert_of_mem hj))
      exact grow_branch old full (Finset.subset_insert b H) hp (Finset.mem_insert_self b H)
        fresh hk (fun pa => ad k (pa ▸ hk ▸ Finset.mem_insert_self b H))


/-- Root a leaf using either free side two positions from its unique neighbor. -/
theorem rooted_grammar_at_leaf {H : Finset Cell} (tree : Catacondensed H) {a : Cell}
    (ha : a ∈ H) (leaf : ∀ j k, a+dir j ∈ H → a+dir k ∈ H → j = k) :
    ∃ i, FreePort H a i ∧ Growth a i H := by
  by_cases h : ∃ j, a+dir j ∈ H
  · obtain ⟨j,hj⟩ := h
    have ad : FreePort H a (j+4) := by
      intro k hk
      rw [leaf k j hk hj]
      exact Or.inl ((by decide : ∀ j : Fin 6, j = j+4+2) j)
    exact ⟨_,ad,grow_at tree ha _ ad⟩
  · have ad : FreePort H a 0 := fun k hk => (h ⟨k,hk⟩).elim
    exact ⟨_,ad,grow_at tree ha _ ad⟩

theorem catacondensed_grammar_complete {H : Finset Cell} (tree : Catacondensed H) :
    ∃ a ∈ H, ∃ i, FreePort H a i ∧ Growth a i H := by
  cases tree with
  | start a =>
    refine ⟨a,by simp,rooted_grammar_at_leaf (.start _) (by simp) ?_⟩
    intro j _ hj _
    have eq : a+dir j = a := Finset.mem_singleton.mp hj
    exact (adj_irrefl a ⟨j,eq.symm⟩).elim
  | @attach H b t fresh one =>
    refine ⟨b,Finset.mem_insert_self ..,rooted_grammar_at_leaf (Catacondensed.attach (a := b) t fresh one)
      (Finset.mem_insert_self ..) ?_⟩
    have old {j} (hj : b+dir j ∈ insert b H) : b+dir j ∈ H :=
      (Finset.mem_insert.mp hj).resolve_left fun eq => adj_irrefl b ⟨j,eq.symm⟩
    intro j k hj hk
    exact dir_injective (add_left_cancel (one.unique ⟨old hj,⟨j,rfl⟩⟩ ⟨old hk,⟨k,rfl⟩⟩))

end FormalChemResearch.ZZ.Blocks
