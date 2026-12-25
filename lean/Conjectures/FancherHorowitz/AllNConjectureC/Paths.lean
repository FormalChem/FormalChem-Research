import Conjectures.FancherHorowitz.BipartiteGate2.FiniteCover3.Potential
import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive

/-! Prescribing all paths from a single source in a dominant family. -/

open Relation Finset Function
namespace FancherHorowitz.AllNConjectureC
open BipartiteGate2 BipartiteGate2.FiniteCover3 FixedWDAndSI1.AllNSI1
noncomputable section

variable {N : ℕ} {G H : Fin N → Fin N → Prop} {x y r : Fin N}

theorem parent_tree (T : RootedTree G r) : Tree r T.parent :=
  ⟨T.root_fixed, fun a => ⟨N, T.reaches_root a⟩⟩

/-- Once a path from inside a tight set leaves, it cannot come back.
A return would require either an exit with the root inside or two
distinct exits with the root outside. -/
private theorem no_return (T : RootedTree G r) (C : Finset (Fin N))
    (ht : cutTreeScore T (exitArc C) = floorAt C r)
    (hx : x ∈ C) (hp : Reach T.parent x y) (hy : y ≠ r)
    (hb : T.parent y ∈ C) : y ∈ C := by
  have leave {a b} (ha : a ∈ C) (h : Reach T.parent a b) (hn : b ∉ C) :
      ∃ z ∈ C, T.parent z ∉ C ∧ Reach T.parent a z ∧ Reach T.parent (T.parent z) b := by
    obtain ⟨n, hn'⟩ := h
    induction n generalizing a with
    | zero => exact (hn (hn' ▸ ha)).elim
    | succ n ih =>
      rw [iterate_succ_apply] at hn'
      by_cases h0 : T.parent a ∈ C
      · obtain ⟨z,hz,he,hp',hq⟩ := ih h0 hn'
        exact ⟨z,hz,he,Reach.step.trans hp',hq⟩
      exact ⟨a,ha,h0,.refl,n,hn'⟩
  by_contra hn
  obtain ⟨a,ha,hea,_,hpa⟩ := leave hx hp hn
  let f (i) := exitArc C (i,T.parent i)
  have nn (i) (_ : i ∈ univ.erase r) : 0 ≤ f i := by
    unfold f exitArc
    split <;> norm_num
  have mem (z) (hz : z ∈ C) (he : T.parent z ∉ C) : z ∈ univ.erase r := by
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact he (T.root_fixed.symm ▸ hz)
  change (∑ i ∈ univ.erase r, f i) = floorAt C r at ht
  have ha' := mem a ha hea
  have fa : f a = 1 := by simp [f, exitArc, ha, hea]
  by_cases hr : r ∈ C
  · have h := single_le_sum nn ha'
    rw [ht,fa,floorAt,ite_eq_left hr] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  obtain ⟨b,hb',heb,hpb,_⟩ := leave hb ((parent_tree T).path _) hr
  have hab : a ≠ b := by
    rintro rfl
    exact hy ((parent_tree T).only (by
      have he' := (parent_tree T).anti (Reach.step (p := T.parent) (x := y))
        (hpb.trans (Reach.step.trans hpa))
      exact he'.symm))
  have hsum := single_le_sum (f := f) (s := (univ.erase r).erase a)
    (fun i hi => nn i (mem_erase.mp hi).2) (mem_erase.mpr ⟨hab.symm, mem b hb' heb⟩)
  rw [← add_sum_erase _ _ ha', floorAt, ite_eq_right hr, fa] at ht
  rw [show f b = 1 by simp [f,exitArc,hb',heb]] at hsum
  linarith

/-- Starting from the prescribed arcs, permit one more return into the
component of x. On unwinding, penalize exits from that component. -/
private theorem objective (hc : ∀ i j, ReflTransGen G i j)
    (hs : ∀ a b, H a b → G a b) (hr : ∀ i, ReflTransGen H x i) :
    ∃ w : MatrixData N, (∀ e, w e ≤ 0) ∧
      (∀ a b, H a b → ReflTransGen H b x → w (a,b) = 0) ∧
      ∀ α : TreeFamily G, Optimal α w → ∀ r a, a ≠ r →
        Reach (α r).parent x a → H a ((α r).parent a) := by
  classical
  let missing (J : Fin N → Fin N → Prop) :=
    univ.filter (fun i => ¬ ReflTransGen J i x)
  generalize hk : (missing H).card = k
  induction k using Nat.strong_induction_on generalizing H with
  | ind k ih =>
    by_cases hall : ∀ i, ReflTransGen H i x
    · let w : MatrixData N := fun e => if H e.1 e.2 then 0 else -1
      have nn (e) : w e ≤ 0 := by unfold w; split <;> norm_num
      refine ⟨w,nn,fun _ _ he _ => ite_eq_left he,fun α ho r a ha _ => ?_⟩
      obtain ⟨U⟩ := trees_of_strongly_connected (fun i j => (hall i).trans (hr j)) r
      let T : RootedTree G r :=
        ⟨U.parent,U.root_fixed,fun i hi => hs _ _ (U.valid_edge i hi),U.reaches_root⟩
      have hzero : cutTreeScore T w = 0 := sum_eq_zero fun i hi =>
        ite_eq_left (U.valid_edge i (mem_erase.mp hi).1)
      have hn (i) (_ : i ∈ univ.erase r) : w (i,(α r).parent i) ≤ 0 := nn _
      have hsum : cutTreeScore (α r) w = 0 :=
        le_antisymm (sum_nonpos hn) (hzero ▸ ho r T)
      have h := (sum_eq_zero_iff_of_nonpos hn).mp hsum a (mem_erase.mpr ⟨ha,mem_univ _⟩)
      by_contra he
      simp [w,he] at h
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    let C := univ.filter fun a => ReflTransGen H a x
    have mem (a) : a ∈ C ↔ ReflTransGen H a x := by simp [C]
    have hx := (mem x).mpr .refl
    obtain ⟨a,ha,b,hb,hab⟩ := leaving_arc (C := Cᶜ) (r := x)
      ⟨i,mem_compl.mpr (mt (mem i).mp hi)⟩ (notMem_compl.mpr hx) (fun u => hc u x)
    have ha' := mem_compl.mp ha
    have hb' := notMem_compl.mp hb
    let J (u v) := H u v ∨ (u = a ∧ v = b)
    have lift {u v} (h : ReflTransGen H u v) : ReflTransGen J u v :=
      by
        induction h with
        | refl => exact .refl
        | tail _ he ih => exact ih.tail (.inl he)
    have sub : missing J ⊆ missing H := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,mt lift (mem_filter.mp hu).2⟩
    have hlt : (missing J).card < k := by
      rw [← hk]
      apply card_lt_card
      apply (ssubset_iff_of_subset sub).mpr
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,mt (mem a).mpr ha'⟩,fun h =>
        (mem_filter.mp h).2 ((lift ((mem _).mp hb')).head (.inr ⟨rfl,rfl⟩))⟩
    have js (u v) (he : J u v) : G u v := by
      rcases he with he|⟨rfl,rfl⟩
      · exact hs _ _ he
      exact hab
    obtain ⟨w,hn,hz,hw⟩ := ih _ hlt js (fun u => lift (hr u)) rfl
    let R (u v) := H u v ∧ u ∈ C ∧ v ∈ C
    have sink : Sink R C := by
      refine ⟨⟨x,hx⟩,fun _ _ _ he => he.2.2,?_⟩
      intro u hu v hv
      have aux {i j} (p : ReflTransGen H i j) (hj : j ∈ C) : ReflTransGen R i j := by
        induction p with
        | refl => exact .refl
        | tail _ he ih =>
          have hi := (mem _).mpr (((mem _).mp hj).head he)
          exact (ih hi).tail ⟨he,hi,hj⟩
      exact aux (((mem _).mp hu).trans (hr v)) hv
    have free (u v) (he : R u v) : w (u,v) = 0 :=
      hz _ _ (.inl he.1) (lift ((mem _).mp he.2.2))
    refine ⟨w - exitArc C,fun e => sub_nonpos.mpr ((hn e).trans ?_),?_,?_⟩
    · change 0 ≤ exitArc C e
      unfold exitArc
      split <;> norm_num
    · intro u v he hp
      have hv := (mem _).mpr hp
      simp [hz u v (.inl he) (lift hp),exitArc,hv]
    · intro α ho r u hu hp
      obtain ⟨hopt,ht⟩ := sink.penalty (fun _ _ he => hs _ _ he.1) hn free ho
      rcases hw α hopt r u hu hp with he|⟨rfl,he⟩
      · exact he
      have h := ht r
      rw [G_factor_eq_cutTreeScore] at h
      exact (ha' (no_return _ C h hx hp hu (he.symm ▸ hb'))).elim

/-- The paths from x to *all* roots can be prescribed simultaneously by
any outward spanning subgraph, with no restriction on the other arcs of G. -/
theorem prescribe_paths [DecidableRel G] (hc : ∀ i j, ReflTransGen G i j)
    (hs : ∀ a b, H a b → G a b) (hr : ∀ i, ReflTransGen H x i) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
      ∀ r a, a ≠ r → Reach (α r).parent x a → H a ((α r).parent a) := by
  obtain ⟨w,_,_,hw⟩ := objective hc hs hr
  obtain ⟨α,hu,ho⟩ := lexicographic_dominance (trees_of_strongly_connected hc) w 0 0
  exact ⟨α,isDominant_implies_unique hu,hw α fun r T => (ho r T).1⟩

end
end FancherHorowitz.AllNConjectureC
