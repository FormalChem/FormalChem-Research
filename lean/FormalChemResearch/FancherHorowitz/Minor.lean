module

public import FormalChemResearch.FancherHorowitz.Gray

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Relation

def underlyingUndir {V : Type*} (H : V → V → Prop) : V → V → Prop :=
  fun a b => a ≠ b ∧ (H a b ∨ H b a)

def InducedReachable {V : Type*} (H : V → V → Prop) (A : Set V) :=
  ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ H a b)

def HasK4Minor {V : Type*} (H : V → V → Prop) : Prop :=
  ∃ parts : Fin 4 → Finset V, (∀ i, (parts i).Nonempty) ∧
    Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
    (∀ i, ∀ a ∈ parts i, ∀ b ∈ parts i, InducedReachable H (parts i) a b) ∧
    ∀ i j, i ≠ j → ∃ a ∈ parts i, ∃ b ∈ parts j, H a b

def NoK4Minor {V : Type*} (H : V → V → Prop) := HasK4Minor H → False

theorem noK4Minor_of_subgraph {V : Type*} {U H : V → V → Prop}
    (hU : NoK4Minor U) (hsub : ∀ u v, H u v → U u v) : NoK4Minor H := by
  rintro ⟨B, hne, hdisj, hconn, hedge⟩
  refine hU ⟨B, hne, hdisj, ?_, ?_⟩
  · intro i u hu v hv
    exact ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, hsub _ _ h.2.2⟩) u v (hconn i u hu v hv)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hedge i j hij
    exact ⟨u, hu, v, hv, hsub u v huv⟩

theorem noK4Minor_of_contract {V W : Type*} [Fintype V] {U : V → V → Prop}
    {H : W → W → Prop} (hU : NoK4Minor U) (π : V → W)
    (hsurj : Function.Surjective π)
    (hfiber : ∀ x u v, π u = x → π v = x →
      InducedReachable U {z | π z = x} u v)
    (hedge : ∀ x y, H x y → ∃ u v, π u = x ∧ π v = y ∧ U u v) :
    NoK4Minor H := by
  classical
  rintro ⟨B, hne, hdisj, hconn, hadj⟩
  let A (i : Fin 4) := Finset.univ.filter fun u => π u ∈ B i
  have hmem (i : Fin 4) (u : V) : u ∈ A i ↔ π u ∈ B i := by simp [A]
  refine hU ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨u, rfl⟩ := hsurj x
    exact ⟨u, (hmem i u).2 hx⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hu hv =>
      Finset.disjoint_left.mp (hdisj hij) ((hmem i _).1 hu) ((hmem j _).1 hv)
  · intro i u hu v hv
    have liftPath : ∀ {x y : W}, x ∈ B i →
        InducedReachable H (B i : Set W) x y →
        ∀ a b : V, π a = x → π b = y →
          InducedReachable U (A i : Set V) a b := by
      intro x y hx hxy
      induction hxy with
      | refl =>
        intro a b ha hb
        exact ReflTransGen.mono (fun _ _ h =>
          ⟨(hmem i _).2 (h.1 ▸ hx), (hmem i _).2 (h.2.1 ▸ hx), h.2.2⟩)
          a b (hfiber x a b ha hb)
      | tail _ hyz ih =>
        intro a b ha hb
        obtain ⟨c, d, hc, hd, hcd⟩ := hedge _ _ hyz.2.2
        refine ((ih a c ha hc).tail ⟨(hmem i c).2 (hc ▸ hyz.1),
          (hmem i d).2 (hd ▸ hyz.2.1), hcd⟩).trans ?_
        exact ReflTransGen.mono (fun _ _ h =>
          ⟨(hmem i _).2 (h.1 ▸ hyz.2.1), (hmem i _).2 (h.2.1 ▸ hyz.2.1), h.2.2⟩)
          d b (hfiber _ d b hd hb)
    exact liftPath ((hmem i u).1 hu) (hconn i _ ((hmem i u).1 hu) _ ((hmem i v).1 hv))
      u v rfl rfl
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
    obtain ⟨u, v, hu, hv, huv⟩ := hedge x y hxy
    exact ⟨u, (hmem i u).2 (hu ▸ hx), v, (hmem j v).2 (hv ▸ hy), huv⟩

private theorem noK4Minor_of_embedding {V W : Type*} {U : V → V → Prop}
    {H : W → W → Prop} (hU : NoK4Minor U) (e : W ↪ V)
    (hedge : ∀ a b, H a b → U (e a) (e b)) : NoK4Minor H := by
  classical
  rintro ⟨B, hne, hd, hc, he⟩
  refine hU ⟨fun i => (B i).map e, ?_, ?_, ?_, ?_⟩
  · simpa using hne
  · intro i j hij
    rw [Finset.disjoint_map]
    exact hd hij
  · intro i a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact ReflTransGen.lift e (fun _ _ h =>
      ⟨Finset.mem_map_of_mem _ h.1, Finset.mem_map_of_mem _ h.2.1, hedge _ _ h.2.2⟩)
      x y (hc i x hx y hy)
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := he i j hij
    exact ⟨e a, Finset.mem_map_of_mem _ ha, e b, Finset.mem_map_of_mem _ hb, hedge _ _ hab⟩

section Separator

variable {V : Type*} {U : V → V → Prop}

private theorem inducedReachable_symm (hU : ∀ ⦃x y⦄, U x y → U y x) {S : Set V} {a b : V}
    (h : InducedReachable U S a b) : InducedReachable U S b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1, h.1, hU h.2.2⟩

private def ConnectedOutside (H : V → V → Prop) (cut : Finset V) :=
  ∀ i ∉ cut, ∀ j ∉ cut, InducedReachable H {v | v ∉ cut} i j

variable [Fintype V] [DecidableEq V]

open scoped Classical in
private noncomputable def outsideComponent (H : V → V → Prop) (cut : Finset V) (i : V) :=
  Finset.filter (fun j => j ∉ cut ∧ InducedReachable H {v | v ∉ cut} i j) Finset.univ

private theorem mem_outsideComponent {S : Finset V} {v w : V} :
    w ∈ outsideComponent U S v ↔ w ∉ S ∧ InducedReachable U {z | z ∉ S} v w := by
  classical
  simp [outsideComponent]

private theorem outsideComponent_step {S : Finset V} {v a b : V}
    (ha : a ∈ outsideComponent U S v) (hb : b ∉ S) (hab : U a b) :
    b ∈ outsideComponent U S v := by
  obtain ⟨haS, ha⟩ := mem_outsideComponent.mp ha
  exact mem_outsideComponent.mpr ⟨hb, ha.tail ⟨haS, hb, hab⟩⟩

private theorem outsideComponent_connected (hU : ∀ ⦃x y⦄, U x y → U y x) {S : Finset V} {v : V}
    {a b : V} (ha : a ∈ outsideComponent U S v)
    (hb : b ∈ outsideComponent U S v) :
    InducedReachable U (outsideComponent U S v : Set V) a b := by
  have liftPath (x : V) (hx : InducedReachable U {z | z ∉ S} v x) :
      InducedReachable U (outsideComponent U S v : Set V) v x := by
    induction hx with
    | refl => exact .refl
    | tail hp he ih =>
      exact ih.tail ⟨mem_outsideComponent.mpr ⟨he.1, hp⟩,
        mem_outsideComponent.mpr ⟨he.2.1, hp.tail he⟩, he.2.2⟩
  exact (inducedReachable_symm hU (liftPath a (mem_outsideComponent.mp ha).2)).trans
    (liftPath b (mem_outsideComponent.mp hb).2)

private theorem outsideComponent_attaches {S : Finset V} {v x : V}
    (hv : v ∉ S) (hx : x ∈ S) (hconn : ConnectedOutside U (S.erase x)) :
    ∃ a ∈ outsideComponent U S v, U a x := by
  by_contra! h
  have hp := hconn v (fun hv' => hv (Finset.mem_of_mem_erase hv')) x
    (Finset.notMem_erase x S)
  have hclosure (y : V) (hy : InducedReachable U {z | z ∉ S.erase x} v y) :
      y ∈ outsideComponent U S v := by
    induction hy with
    | refl => exact mem_outsideComponent.mpr ⟨hv, .refl⟩
    | @tail a b _ he ih =>
      by_cases hb : b ∈ S
      · have hb' : b = x := by
          by_contra hne
          exact he.2.1 (Finset.mem_erase.mpr ⟨hne, hb⟩)
        exact (h a ih (hb' ▸ he.2.2)).elim
      · exact outsideComponent_step ih hb he.2.2
  exact (mem_outsideComponent.mp (hclosure x hp)).1 hx

private theorem triangle_minor_of_connectedOutside (hU : ∀ ⦃x y⦄, U x y → U y x)
    {a b c v : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : U a b) (eac : U a c) (ebc : U b c) (hv : v ∉ ({a, b, c} : Finset V))
    (hconn : ∀ S : Finset V, S.card ≤ 2 → ConnectedOutside U S) : HasK4Minor U := by
  classical
  let S : Finset V := {a, b, c}
  let C := outsideComponent U S v
  have hCa : a ∉ C := fun h => (mem_outsideComponent.mp h).1 (by simp [S])
  have hCb : b ∉ C := fun h => (mem_outsideComponent.mp h).1 (by simp [S])
  have hCc : c ∉ C := fun h => (mem_outsideComponent.mp h).1 (by simp [S])
  have hC (x : V) (hx : x ∈ S) : ∃ y ∈ C, U y x := by
    apply outsideComponent_attaches hv hx
    apply hconn
    rw [Finset.card_erase_of_mem hx]
    exact Nat.sub_le_iff_le_add.mpr Finset.card_le_three
  obtain ⟨ya, hya, hya'⟩ := hC a (by simp [S])
  obtain ⟨yb, hyb, hyb'⟩ := hC b (by simp [S])
  obtain ⟨yc, hyc, hyc'⟩ := hC c (by simp [S])
  let B : Fin 4 → Finset V := ![C, {a}, {b}, {c}]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact ⟨v, mem_outsideComponent.mpr ⟨hv, .refl⟩⟩ | simp [B]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [B, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
        ne_comm]
  · intro i x hx y hy
    fin_cases i
    · exact outsideComponent_connected hU hx hy
    all_goals
      simp [B] at hx hy
      subst x
      subst y
      exact .refl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢
    all_goals first
      | exact ⟨ya, hya, hya'⟩
      | exact ⟨yb, hyb, hyb'⟩
      | exact ⟨yc, hyc, hyc'⟩
      | exact ⟨ya, hya, hU hya'⟩
      | exact ⟨yb, hyb, hU hyb'⟩
      | exact ⟨yc, hyc, hU hyc'⟩
      | assumption
      | exact hU eab
      | exact hU eac
      | exact hU ebc

private theorem mem_outsideComponent_of_common (hU : ∀ ⦃x y⦄, U x y → U y x) {S : Finset V}
    {a b x : V} (hb : b ∉ S) (ha : x ∈ outsideComponent U S a)
    (hc : x ∈ outsideComponent U S b) : b ∈ outsideComponent U S a :=
  mem_outsideComponent.mpr ⟨hb, (mem_outsideComponent.mp ha).2.trans
    (inducedReachable_symm hU (mem_outsideComponent.mp hc).2)⟩

private theorem choose_separator_side (hU : ∀ ⦃x y⦄, U x y → U y x) {S K : Finset V}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → U x y) (hS : ¬ ConnectedOutside U S) :
    ∃ a b, a ∉ S ∧ b ∉ S ∧ b ∉ outsideComponent U S a ∧
      Disjoint (outsideComponent U S a) K := by
  classical
  unfold ConnectedOutside at hS
  push Not at hS
  obtain ⟨a, ha, b, hb, hab⟩ := hS
  have hnot : b ∉ outsideComponent U S a := fun h => hab (mem_outsideComponent.mp h).2
  by_cases hd : Disjoint (outsideComponent U S a) K
  · exact ⟨a, b, ha, hb, hnot, hd⟩
  · rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨x, hx, hxK⟩ := hd
    refine ⟨b, a, hb, ha, ?_, Finset.disjoint_left.mpr ?_⟩
    · exact fun h => hab (inducedReachable_symm hU (mem_outsideComponent.mp h).2)
    · intro y hy hyK
      have hyS := (mem_outsideComponent.mp hy).1
      have hne : x ≠ y := fun h =>
        hnot (mem_outsideComponent_of_common hU hb (h ▸ hx) hy)
      exact hnot (mem_outsideComponent_of_common hU hb
        (outsideComponent_step hx hyS (hK x hxK y hyK hne)) hy)

private theorem separator_side_minor (hU : ∀ ⦃x y⦄, U x y → U y x) (hminor : NoK4Minor U)
    {S : Finset V} (hS : S.card ≤ 2) {a b : V} (hb : b ∉ S)
    (hbc : b ∉ outsideComponent U S a)
    (hmin : ∀ x ∈ S, ConnectedOutside U (S.erase x)) :
    let C := outsideComponent U S a
    let J : {x // x ∈ C ∪ S} → {x // x ∈ C ∪ S} → Prop :=
      fun x y => U x.val y.val ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
    NoK4Minor J := by
  classical
  dsimp only
  let C := outsideComponent U S a
  let W := {x // x ∈ C ∪ S}
  let J (x y : W) := U x.val y.val ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
  change NoK4Minor J
  rcases S.eq_empty_or_nonempty with hSe | ⟨s, hs⟩
  · exact noK4Minor_of_embedding hminor (Function.Embedding.subtype _)
      (fun x y he => he.elim id (fun h => by simp [hSe] at h))
  · let rep : W := ⟨s, Finset.mem_union_right C hs⟩
    let π (x : V) : W := if h : x ∈ C ∪ S then ⟨x, h⟩ else rep
    have hπ (x : W) : π x.val = x := by
      simp only [π, dite_eq_left x.property, Subtype.eta]
    have hspecial (x : V) (hx : x ∉ C ∪ S) : π x = rep := dite_eq_right hx
    have reachRep (z : V) (hz : π z = rep) :
        InducedReachable U {x | π x = rep} z s := by
      by_cases hm : z ∈ C ∪ S
      · have he : z = s := congrArg Subtype.val (by simpa only [π, dite_eq_left hm] using hz)
        subst z
        exact .refl
      have hzS : z ∉ S := fun h => hm (Finset.mem_union_right _ h)
      have hD (x : V) (hx : x ∈ outsideComponent U S z) : π x = rep := by
        apply hspecial
        intro hm'
        rcases Finset.mem_union.mp hm' with hC | hS'
        · exact hm (Finset.mem_union_left _
            (mem_outsideComponent_of_common hU hzS hC hx))
        · exact (mem_outsideComponent.mp hx).1 hS'
      obtain ⟨y, hy, hys⟩ := outsideComponent_attaches hzS hs (hmin s hs)
      have hzD : z ∈ outsideComponent U S z := mem_outsideComponent.mpr ⟨hzS, .refl⟩
      have hp := outsideComponent_connected hU hzD hy
      apply ReflTransGen.tail _ ⟨hD y hy, hπ rep, hys⟩
      exact ReflTransGen.mono (fun _ _ h => ⟨hD _ h.1, hD _ h.2.1, h.2.2⟩) z y hp
    refine noK4Minor_of_contract hminor π (fun x => ⟨x.val, hπ x⟩) ?_ ?_
    · intro x u v hu hv
      by_cases hx : x = rep
      · rw [hx] at hu hv ⊢
        exact (reachRep u hu).trans (inducedReachable_symm hU (reachRep v hv))
      · have hu' : u ∈ C ∪ S := by
          by_contra h
          exact hx (hu.symm.trans (hspecial u h))
        have hv' : v ∈ C ∪ S := by
          by_contra h
          exact hx (hv.symm.trans (hspecial v h))
        have he : u = v := congrArg Subtype.val
          ((by simpa only [π, dite_eq_left hu'] using hu : (⟨u, hu'⟩ : W) = x).trans
            (by simpa only [π, dite_eq_left hv'] using hv : (⟨v, hv'⟩ : W) = x).symm)
        subst v
        exact .refl
    · intro x y he
      rcases he with he | ⟨hne, hx, hy⟩
      · exact ⟨x.val, y.val, hπ x, hπ y, he⟩
      · have hcases : x = rep ∨ y = rep := by
          by_contra! h
          have hxs : x.val ≠ s := fun e => h.1 (Subtype.ext e)
          have hys : y.val ≠ s := fun e => h.2 (Subtype.ext e)
          have hxy : x.val ≠ y.val := fun e => hne (Subtype.ext e)
          have hle : ({x.val, y.val, s} : Finset V).card ≤ S.card :=
            Finset.card_le_card (by simp [Finset.insert_subset_iff, hx, hy, hs])
          have hc : ({x.val, y.val, s} : Finset V).card = 3 := by
            simp [Finset.card_insert_of_notMem, hxy, hxs, hys]
          omega
        rcases hcases with rfl | rfl
        · obtain ⟨z, hz, hzy⟩ := outsideComponent_attaches hb hy (hmin y.val hy)
          have hzm : z ∉ C ∪ S := by
            intro h
            rcases Finset.mem_union.mp h with hzC | hzS
            · exact hbc (mem_outsideComponent_of_common hU hb hzC hz)
            · exact (mem_outsideComponent.mp hz).1 hzS
          exact ⟨z, y.val, hspecial z hzm, hπ y, hzy⟩
        · obtain ⟨z, hz, hzx⟩ := outsideComponent_attaches hb hx (hmin x.val hx)
          have hzm : z ∉ C ∪ S := by
            intro h
            rcases Finset.mem_union.mp h with hzC | hzS
            · exact hbc (mem_outsideComponent_of_common hU hb hzC hz)
            · exact (mem_outsideComponent.mp hz).1 hzS
          exact ⟨x.val, z, hπ x, hspecial z hzm, hU hzx⟩

end Separator

section Degree

variable {V : Type*} {U : V → V → Prop}

def collapseVertex [DecidableEq V] {a b : V} (h : a ≠ b) :
    V → {i : V // i ≠ b} := fun i => if hi : i = b then ⟨a,h⟩ else ⟨i,hi⟩

theorem collapseVertex_eq_iff [DecidableEq V] {a b x y : V} (hab : a ≠ b) :
    collapseVertex hab x = collapseVertex hab y ↔
      x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hx : x = b <;> by_cases hy : y = b <;>
    simp [collapseVertex, hx, hy, Subtype.ext_iff]
  exact ⟨fun h => Or.inr h.symm, fun h => (h.resolve_left (Ne.symm hy)).symm⟩

private def quotientAdj {W : Type*} (π : V → W) (H : V → V → Prop) :=
  fun a b => a ≠ b ∧ ∃ i j, π i = a ∧ π j = b ∧ H i j

private theorem quotientAdj_symm {W : Type*} (π : V → W)
    (hU : ∀ ⦃x y⦄, U x y → U y x) {x y : W} :
    quotientAdj π U x y → quotientAdj π U y x := by
  rintro ⟨hne, u, v, hu, hv, huv⟩
  exact ⟨hne.symm, v, u, hv, hu, hU huv⟩

private theorem noK4Minor_collapseVertex [Fintype V] [DecidableEq V]
    (hU : ∀ ⦃x y⦄, U x y → U y x) (hminor : NoK4Minor U) {a b : V}
    (hab : a ≠ b) (eab : U a b) : NoK4Minor (quotientAdj (collapseVertex hab) U) := by
  apply noK4Minor_of_contract hminor (collapseVertex hab)
  · intro x
    exact ⟨x.val, by simp [collapseVertex, x.property]⟩
  · intro x u v hu hv
    rcases (collapseVertex_eq_iff hab).1 (hu.trans hv.symm) with h | h | h
    · subst v
      exact .refl
    · exact ReflTransGen.single ⟨hu, hv, h.1 ▸ h.2 ▸ eab⟩
    · exact ReflTransGen.single ⟨hu, hv, h.1 ▸ h.2 ▸ hU eab⟩
  · exact fun _ _ h => h.2

open scoped Classical in
private noncomputable def undirectedNeighbors [Fintype V] (H : V → V → Prop) :=
  fun i => Finset.filter (H i) Finset.univ

private theorem mem_undirectedNeighbors [Fintype V] {v w : V} :
    w ∈ undirectedNeighbors U v ↔ U v w := by
  classical
  simp [undirectedNeighbors]

private theorem collapse_deg_ge [Fintype V] [DecidableEq V]
    (hloop : ∀ x, ¬ U x x) {a b : V}
    (hab : a ≠ b) (htriangle : ∀ x, U x a → U x b → False)
    (hcommon : ∀ x, U a x → U b x → False) {y : V} (hay : y ≠ a) (hby : U b y)
    (x : {z : V // z ≠ b}) :
    (undirectedNeighbors U x.val).card ≤
      (undirectedNeighbors (quotientAdj (collapseVertex hab) U) x).card := by
  let π := collapseVertex hab
  have hπx : π x.val = x := by simp [π, collapseVertex, x.property]
  have hyb : y ≠ b := fun h => hloop b (h ▸ hby)
  have one (z : V) (hz : z ≠ b) : (π z).val = z := by simp [π, collapseVertex, hz]
  by_cases hxa : x.val = a
  · let f (w : V) := if w = b then π y else π w
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      have hxw := mem_undirectedNeighbors.mp hw
      apply mem_undirectedNeighbors.mpr
      by_cases hwb : w = b
      · have hxy : x ≠ π y := fun h => hay ((one y hyb).symm.trans ((congrArg Subtype.val h).symm.trans hxa))
        exact ⟨by simpa [f, hwb] using hxy, b, y,
          by simp [collapseVertex, Subtype.ext_iff, hxa],
          (ite_eq_left hwb).symm, hby⟩
      · have hne : x ≠ π w := by
          intro h
          have he := (congrArg Subtype.val h).trans (one w hwb)
          exact hloop x.val (by simpa only [← he] using hxw)
        exact ⟨by simpa [f, hwb] using hne, x.val, w, hπx, (ite_eq_right hwb).symm, hxw⟩
    · intro w hw z hz he
      have hxw := mem_undirectedNeighbors.mp hw
      have hxz := mem_undirectedNeighbors.mp hz
      by_cases hwb : w = b <;> by_cases hzb : z = b
      · exact hwb.trans hzb.symm
      · have h : y = z :=
          (one y hyb).symm.trans ((congrArg Subtype.val (by simpa [f, hwb, hzb] using he)).trans (one z hzb))
        exact (hcommon y (by simpa [hxa, h] using hxz) hby).elim
      · have h : w = y :=
          (one w hwb).symm.trans ((congrArg Subtype.val (by simpa [f, hwb, hzb] using he)).trans (one y hyb))
        exact (hcommon y (by simpa [hxa, h] using hxw) hby).elim
      · exact (one w hwb).symm.trans ((congrArg Subtype.val (by simpa [f, hwb, hzb] using he)).trans (one z hzb))
  · apply Finset.card_le_card_of_injOn π
    · intro w hw
      have hxw := mem_undirectedNeighbors.mp hw
      apply mem_undirectedNeighbors.mpr
      refine ⟨?_, x.val, w, hπx, rfl, hxw⟩
      intro he
      have he' := (collapseVertex_eq_iff hab).1 (hπx.trans he)
      rcases he' with h | h | h
      · exact hloop x.val (h ▸ hxw)
      · exact hxa h.1
      · exact x.property h.1
    · intro w hw z hz he
      have hxw := mem_undirectedNeighbors.mp hw
      have hxz := mem_undirectedNeighbors.mp hz
      rcases (collapseVertex_eq_iff hab).1 he with h | h | h
      · exact h
      · exact (htriangle x.val (h.1 ▸ hxw) (h.2 ▸ hxz)).elim
      · exact (htriangle x.val (h.2 ▸ hxz) (h.1 ▸ hxw)).elim

private theorem exists_small_degree_outside_clique (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (U : V → V → Prop), (∀ ⦃x y⦄, U x y → U y x) → (∀ x, ¬ U x x) →
      NoK4Minor U → ∀ K : Finset V, K.card ≤ 2 →
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → U x y) → (∃ v, v ∉ K) →
      ∃ v ∉ K, (undirectedNeighbors U v).card ≤ 2 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hn U hsym hloop hm K hK hk hedge
    obtain ⟨a, ha⟩ := hedge
    by_cases hsmall : n ≤ 3
    · refine ⟨a, ha, ?_⟩
      have hcard := Finset.card_le_card (show undirectedNeighbors U a ⊆ Finset.univ.erase a by
        intro x hx
        have hax := mem_undirectedNeighbors.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hloop a (h ▸ hax), Finset.mem_univ _⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hn] at hcard
      omega
    by_cases hsep : ∃ S : Finset V, S.card ≤ 2 ∧ ¬ ConnectedOutside U S
    · let P (k : ℕ) := ∃ S : Finset V, S.card = k ∧ ¬ ConnectedOutside U S
      have hP : ∃ k, P k := by
        obtain ⟨S, _, hS⟩ := hsep
        exact ⟨S.card, S, rfl, hS⟩
      obtain ⟨S, hScard, hS⟩ := Nat.find_spec hP
      have hS2 : S.card ≤ 2 := by
        obtain ⟨T, hT2, hT⟩ := hsep
        rw [hScard]
        exact (Nat.find_min' hP ⟨T, rfl, hT⟩).trans hT2
      have hmin (x : V) (hx : x ∈ S) : ConnectedOutside U (S.erase x) := by
        by_contra hh
        have hc := Nat.find_min' hP (show P (S.erase x).card from ⟨_, rfl, hh⟩)
        rw [← hScard, Finset.card_erase_of_mem hx] at hc
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨v, w, hv, hw, hwC, hCK⟩ := choose_separator_side hsym hk hS
      let C := outsideComponent U S v
      let W := {x // x ∈ C ∪ S}
      let J (x y : W) := U x.val y.val ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
      let L : Finset W := Finset.univ.filter fun x => x.val ∈ S
      have hwW : w ∉ C ∪ S := fun h => (Finset.mem_union.mp h).elim hwC hw
      have hW : Fintype.card W < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt hwW
      have hL (x : W) : x ∈ L ↔ x.val ∈ S := by simp [L]
      have hLcard : L.card ≤ 2 :=
        (Finset.card_le_card_of_injOn Subtype.val (fun x hx => (hL x).1 hx)
          (fun _ _ _ _ h => Subtype.ext h)).trans hS2
      let vW : W := ⟨v, Finset.mem_union_left _ (mem_outsideComponent.mpr ⟨hv, .refl⟩)⟩
      obtain ⟨x, hx, hd⟩ := ih (Fintype.card W) hW rfl J
        (fun {_ _} h => h.elim (fun h' => Or.inl (hsym h'))
          (fun h' => Or.inr ⟨h'.1.symm, h'.2.2, h'.2.1⟩))
        (fun x h => h.elim (hloop x.val) (fun h' => h'.1 rfl))
        (separator_side_minor hsym hm hS2 hw hwC hmin)
        L hLcard (fun x hx y hy hxy => Or.inr ⟨hxy, (hL x).1 hx, (hL y).1 hy⟩)
        ⟨vW, fun h => hv ((hL vW).1 h)⟩
      have hxS : x.val ∉ S := fun h => hx ((hL x).2 h)
      have hxC := (Finset.mem_union.mp x.property).resolve_right hxS
      refine ⟨x.val, Finset.disjoint_left.mp hCK hxC, le_trans ?_ hd⟩
      have hkeep (y : V) (hy : U x.val y) : y ∈ C ∪ S := by
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_right _ hyS
        · exact Finset.mem_union_left _ (outsideComponent_step hxC hyS hy)
      let f (y : ↥(undirectedNeighbors U x.val)) : ↥(undirectedNeighbors J x) :=
        ⟨⟨y.val, hkeep y.val (mem_undirectedNeighbors.mp y.property)⟩,
          mem_undirectedNeighbors.mpr (Or.inl (mem_undirectedNeighbors.mp y.property))⟩
      exact Finset.card_le_card_of_injective (f := f)
        (fun y z h => Subtype.ext (congrArg (fun t => t.val.val) h))
    by_cases htriangle : ∃ a b c, U a b ∧ U a c ∧ U b c
    · obtain ⟨x, y, z, hxy, hxz, hyz⟩ := htriangle
      have hne {u v : V} (h : U u v) : u ≠ v := fun e => hloop u (e ▸ h)
      have hw : ∃ w : V, w ∉ ({x, y, z} : Finset V) := by
        by_contra! h
        have hc := Finset.card_le_card (show Finset.univ ⊆ ({x, y, z} : Finset V) from
          fun w _ => h w)
        rw [Finset.card_univ, hn] at hc
        exact hsmall (hc.trans Finset.card_le_three)
      obtain ⟨w, hw⟩ := hw
      exact (hm (triangle_minor_of_connectedOutside hsym (hne hxy) (hne hxz) (hne hyz)
        hxy hxz hyz hw (fun S hS => by
          by_contra h
          exact hsep ⟨S, hS, h⟩))).elim
    by_contra! hdegrees
    have hb : ∃ b, b ∉ K ∧ U a b := by
      by_contra! hh
      have hc := Finset.card_le_card (show undirectedNeighbors U a ⊆ K from
        fun b hb => by by_contra h; exact hh b h (mem_undirectedNeighbors.mp hb))
      exact (hdegrees a ha).not_ge (hc.trans hK)
    obtain ⟨b, hb, eab⟩ := hb
    have hab : a ≠ b := fun h => hloop a (h ▸ eab)
    have hy : ∃ y, y ≠ a ∧ U b y := by
      by_contra! hh
      have hc := Finset.card_le_card (show undirectedNeighbors U b ⊆ {a} from
        fun y hy => Finset.mem_singleton.mpr (by by_contra h; exact hh y h (mem_undirectedNeighbors.mp hy)))
      exact (hdegrees b hb).not_ge (hc.trans (by simp))
    obtain ⟨y, hay, hby⟩ := hy
    let π := collapseVertex hab
    let W := {z : V // z ≠ b}
    let J := quotientAdj π U
    have hW : Fintype.card W < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (show ¬ b ≠ b from not_not_intro rfl)
    have hπ (x : W) : π x.val = x := by simp [π, collapseVertex, x.property]
    have hQ (x : W) : x ∈ K.image π ↔ x.val ∈ K := by
      constructor
      · intro hx
        obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        have hz' : z ≠ b := fun h => hb (h ▸ hz)
        have he' : z = x.val := by
          simpa [π, collapseVertex, hz'] using congrArg Subtype.val he
        exact he' ▸ hz
      · intro hx
        exact Finset.mem_image.mpr ⟨x.val, hx, hπ x⟩
    obtain ⟨x, hx, hxdeg⟩ := ih (Fintype.card W) hW rfl J
      (fun {_ _} h => quotientAdj_symm π hsym h) (fun _ h => h.1 rfl)
      (noK4Minor_collapseVertex hsym hm hab eab) (K.image π)
      (Finset.card_image_le.trans hK)
      (fun x hx z hz hne => ⟨hne, x.val, z.val, hπ x, hπ z,
        hk _ ((hQ x).1 hx) _ ((hQ z).1 hz) (fun h => hne (Subtype.ext h))⟩)
      ⟨π a, fun h => ha ((by simpa [hQ, π, collapseVertex, hab] using h : a ∈ K))⟩
    have hc (w : V) (haw : U a w) (hbw : U b w) : False :=
      htriangle ⟨a, b, w, eab, haw, hbw⟩
    have hle := collapse_deg_ge hloop hab (fun w hwa hwb => hc w (hsym hwa) (hsym hwb))
      hc hay hby x
    exact (hdegrees x.val (fun h => hx ((hQ x).2 h))).not_ge (hle.trans hxdeg)

end Degree

/-- Every nonempty finite simple graph without a \(K_4\) minor has a vertex of degree at most two. -/
theorem noK4Minor_exists_deg_le_two {N : ℕ} (hN : 0 < N) {U : Fin N → Fin N → Prop}
    [DecidableRel U] (hsym : ∀ ⦃u v⦄, U u v → U v u) (hloop : ∀ u, ¬ U u u)
    (hminor : NoK4Minor U) :
    ∃ v : Fin N, (Finset.univ.filter (U v)).card ≤ 2 := by
  obtain ⟨v, _, hv⟩ := exists_small_degree_outside_clique N (by simp : Fintype.card (Fin N) = N)
    U hsym hloop hminor ∅ (by simp) (by simp) ⟨⟨0, hN⟩, by simp⟩
  have he : undirectedNeighbors U v = Finset.univ.filter (U v) := by
    ext w
    simp [mem_undirectedNeighbors]
  exact ⟨v, he ▸ hv⟩

def wheel (a b : Fin 5) : Prop := b ∈ (![ [1,2],[2,3],[4],[0,4],[1] ] a : List (Fin 5))
instance : DecidableRel wheel := fun a b => by unfold wheel; infer_instance

theorem G_n5_hasK4Minor : HasK4Minor (underlyingUndir wheel) := by
  let B : Fin 4 → Finset (Fin 5) := ![{0}, {1}, {2, 4}, {3}]
  let : DecidableRel (underlyingUndir wheel) := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ (wheel u v ∨ wheel v u)))
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · decide +revert
  · change ∀ i j, i ≠ j → Disjoint (B i) (B j)
    decide +revert
  · intro i u hu v hv
    fin_cases i <;> fin_cases u <;> fin_cases v <;>
      first | exact ReflTransGen.refl | contradiction |
        exact ReflTransGen.single ⟨hu, hv, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | decide

end FormalChemResearch.FancherHorowitz.FiniteGraph
