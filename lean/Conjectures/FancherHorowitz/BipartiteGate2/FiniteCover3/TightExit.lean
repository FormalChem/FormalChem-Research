import Conjectures.FancherHorowitz.BipartiteGate2.Dual

/-!
A sink of the zero-cost subgraph can be given a penalty for each exit.
At any root the penalty can be minimized without losing any score from a
nonpositive objective that vanishes on the zero-cost arcs.
-/

open Relation
namespace FancherHorowitz.BipartiteGate2.FiniteCover3
noncomputable section

variable {N : ℕ} {G H : Fin N → Fin N → Prop} {C : Finset (Fin N)} {r : Fin N}

structure Sink (H : Fin N → Fin N → Prop) (C : Finset (Fin N)) : Prop where
  ne : C.Nonempty
  closed : ∀ x ∈ C, ∀ y, H x y → y ∈ C
  conn : ∀ x ∈ C, ∀ y ∈ C, ReflTransGen H x y

theorem exists_sink (hn : ¬ ∀ i j, ReflTransGen H i j) :
    ∃ C, Sink H C ∧ ∃ y, y ∉ C := by
  classical
  push Not at hn
  obtain ⟨a,b,hab⟩ := hn
  let R (x) := Finset.univ.filter (ReflTransGen H x)
  have mem (x y) : y ∈ R x ↔ ReflTransGen H x y := by simp [R]
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image (R a) (fun x => (R x).card)
    ⟨a,(mem a a).mpr .refl⟩
  refine ⟨R u, ⟨⟨u,(mem u u).mpr .refl⟩,fun x hx y he =>
    (mem u y).mpr (((mem u x).mp hx).tail he),?_⟩,
    b,fun hb => hab (((mem a u).mp hu).trans ((mem u b).mp hb))⟩
  intro x hx y hy
  have sub : R x ⊆ R u := fun z hz =>
    (mem u z).mpr (((mem u x).mp hx).trans ((mem x z).mp hz))
  have ha := (mem a x).mpr (((mem a u).mp hu).trans ((mem u x).mp hx))
  have eq := Finset.eq_of_subset_of_card_le sub (hm x ha)
  exact (mem x y).mp (eq.symm ▸ hy)

def exitArc (C : Finset (Fin N)) : MatrixData N :=
  fun e => if e.1 ∈ C ∧ e.2 ∉ C then 1 else 0

def floorAt (C : Finset (Fin N)) (r : Fin N) : ℝ := if r ∈ C then 0 else 1

theorem leaving_arc (hc : C.Nonempty) (hr : r ∉ C)
    (h : ∀ x, ReflTransGen G x r) : ∃ x ∈ C, ∃ y ∉ C, G x y := by
  by_contra! hn
  obtain ⟨x,hx⟩ := hc
  suffices ∀ z, ReflTransGen G x z → z ∈ C from hr (this r (h x))
  intro z hp
  induction hp with
  | refl => exact hx
  | tail _ he ih => exact by_contra fun hy => hn _ ih _ hy he

theorem tree_path (T : RootedTree G r) (v) :
    ReflTransGen (fun x y => G x y ∧ y = T.parent x) v r := by
  suffices ∀ k x, (T.parent^[k]) x = r →
      ReflTransGen (fun x y => G x y ∧ y = T.parent x) x r from
    this N v (T.reaches_root v)
  intro k
  induction k with
  | zero =>
    intro x h
    rw [show x = r from h]
  | succ k ih =>
    intro x h
    by_cases hx : x = r
    · rw [hx]
    exact (ih _ (by simpa only [Function.iterate_succ_apply] using h)).head
      ⟨T.valid_edge x hx,rfl⟩

theorem exit_lower (hc : C.Nonempty) (T : RootedTree G r) :
    floorAt C r ≤ cutTreeScore T (exitArc C) := by
  have nn (x) (_ : x ∈ Finset.univ.erase r) : 0 ≤ exitArc C (x,T.parent x) := by
    unfold exitArc
    split <;> norm_num
  by_cases hr : r ∈ C
  · rw [floorAt,ite_eq_left hr]
    exact Finset.sum_nonneg nn
  obtain ⟨x,hx,_,hy,_,rfl⟩ := leaving_arc hc hr (tree_path T)
  have hm := Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hr,Finset.mem_univ x⟩
  exact (show floorAt C r = exitArc C (x,T.parent x) by
    simp [floorAt,exitArc,hr,hx,hy]).le.trans (Finset.single_le_sum nn hm)

/-- Redirect the vertices of C along internal zero arcs, retaining the last
exit on one old path to the root. The other parent choices are unchanged. -/
theorem Sink.tighten (hc : Sink H C) (hsub : ∀ x y, H x y → G x y)
    (T : RootedTree G r) :
    ∃ U : RootedTree G r, cutTreeScore U (exitArc C) = floorAt C r ∧
      ∀ x, x ≠ r → U.parent x = T.parent x ∨ H x (U.parent x) := by
  let R (a x y : Fin N) := G x y ∧ ((x ∈ C ∧ H x y) ∨ ((x ∉ C ∨ x = a) ∧ y = T.parent x))
  have last (u) (hu : u ∈ C) (z) (hp : ReflTransGen (fun x y => G x y ∧ y = T.parent x) u z) :
      ∃ a ∈ C, ReflTransGen (R a) a z ∧ (z ∈ C → a = z) := by
    induction hp with
    | refl => exact ⟨u,hu,.refl,fun _ => rfl⟩
    | @tail x y _ he ih =>
      by_cases hy : y ∈ C
      · exact ⟨y,hy,.refl,fun _ => rfl⟩
      obtain ⟨a,ha,h,heq⟩ := ih
      have hx : x ∉ C ∨ x = a := or_iff_not_imp_left.mpr fun hn => (heq (not_not.mp hn)).symm
      exact ⟨a,ha,h.tail ⟨he.1,.inr ⟨hx,he.2⟩⟩,fun h => (hy h).elim⟩
  obtain ⟨u,hu⟩ := hc.ne
  obtain ⟨a,ha,har,ha'⟩ := last u hu r (tree_path T u)
  have inside (x) (hx : x ∈ C) : ReflTransGen (R a) x r := by
    have aux (y) (hp : ReflTransGen H x y) : y ∈ C ∧ ReflTransGen (R a) x y := by
      induction hp with
      | refl => exact ⟨hx,.refl⟩
      | tail _ he ih =>
        exact ⟨hc.closed _ ih.1 _ he,ih.2.tail ⟨hsub _ _ he,.inl ⟨ih.1,he⟩⟩⟩
    exact (aux a (hc.conn x hx a ha)).2.trans har
  have reach (x) : ReflTransGen (R a) x r := by
    induction tree_path T x using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head v _ he _ ih =>
      by_cases hv : v ∈ C
      · exact inside v hv
      exact ih.head ⟨he.1,.inr ⟨.inl hv,he.2⟩⟩
  obtain ⟨V⟩ := tree_of_reaches_root reach
  let U : RootedTree G r := ⟨V.parent,V.root_fixed,fun x hx =>
    (V.valid_edge x hx).1,V.reaches_root⟩
  have rest (x) (hx : x ∈ Finset.univ.erase r) (hne : x ≠ a) :
      exitArc C (x,U.parent x) = 0 := by
    apply ite_eq_right
    rintro ⟨hxc,hout⟩
    rcases (V.valid_edge x (Finset.mem_erase.mp hx).1).2 with h|h
    · exact hout (hc.closed _ hxc _ h.2)
    exact hne (h.1.resolve_left (not_not.mpr hxc))
  refine ⟨U,le_antisymm ?_ (exit_lower hc.ne U),?_⟩
  · unfold cutTreeScore
    by_cases hr : r ∈ C
    · rw [floorAt,ite_eq_left hr]
      exact (Finset.sum_eq_zero (fun x hx =>
        rest x hx (fun he => (Finset.mem_erase.mp hx).1 (he.trans (ha' hr))))).le
    rw [Finset.sum_eq_single_of_mem a
      (Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hr,Finset.mem_univ _⟩) rest,
      floorAt,ite_eq_right hr]
    unfold exitArc
    split <;> norm_num
  · intro x hx
    rcases (V.valid_edge x hx).2 with h|h
    · exact .inr h.2
    exact .inl h.2

def Optimal (α : TreeFamily G) (w : MatrixData N) : Prop :=
  ∀ r (T : RootedTree G r), cutTreeScore T w ≤ cutTreeScore (α r) w

/-- Penalizing exits enforces both optima simultaneously. -/
theorem Sink.penalty (hc : Sink H C) (hsub : ∀ x y, H x y → G x y)
    {w : MatrixData N} (hn : ∀ e, w e ≤ 0) (hz : ∀ x y, H x y → w (x,y) = 0)
    {α : TreeFamily G} (ho : Optimal α (w - exitArc C)) :
    Optimal α w ∧ ∀ r, G_factor (exitArc C) α r = floorAt C r := by
  have compare (r) (T : RootedTree G r) :
      cutTreeScore T w - floorAt C r ≤
        cutTreeScore (α r) w - cutTreeScore (α r) (exitArc C) := by
    obtain ⟨U,hu,hp⟩ := hc.tighten hsub T
    have le : cutTreeScore T w ≤ cutTreeScore U w := by
      refine Finset.sum_le_sum fun x hx => ?_
      rcases hp x (Finset.mem_erase.mp hx).1 with he|he
      · rw [he]
      · rw [hz _ _ he]
        exact hn _
    have h := ho r U
    simp only [cutTreeScore,Pi.sub_apply,Finset.sum_sub_distrib] at h
    rw [← hu]
    exact (sub_le_sub le (le_refl (cutTreeScore U (exitArc C)))).trans h
  constructor
  · intro r T
    linarith only [compare r T,exit_lower hc.ne (α r)]
  intro r
  rw [G_factor_eq_cutTreeScore]
  exact le_antisymm (by linarith only [compare r (α r)]) (exit_lower hc.ne (α r))

end
end FancherHorowitz.BipartiteGate2.FiniteCover3
