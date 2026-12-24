import Conjectures.FancherHorowitz.BipartiteGate2.Transfer

/-! Complete the active components with a bidirected tree on representatives.
One representative per component keeps every local tree inside the component.
The two independent price shifts on each component extend the prices across
the new arcs. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {S : Finset (Fin N)} {q : MatrixData N}

/-- Independence of the whole arc set in the row-column incidence matrix. -/
def IndependentArcs (G : Fin N → Fin N → Prop) : Prop :=
  ∀ d : MatrixData N, ∃ t h : Fin N → ℝ, ∀ a b, G a b → d (a,b) = t a + h b

private abbrev Reach (q : MatrixData N) := ReflTransGen (Active q)

private theorem centers (hg : Flow G q) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hn : ¬ ∀ x y, Reach q x y) :
    ∃ a ∈ S, ∃ b ∉ S, ¬ Reach q a b := by
  by_contra! h
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb⟩ := hSc
  have hb' := Finset.mem_compl.mp hb
  have hx (x) : Reach q a x := by
    by_cases hs : x ∈ S
    · exact (h a ha b hb').trans (hg.reverse (h x hs b hb'))
    exact h a ha x hs
  exact hn fun x y => (hg.reverse (hx x)).trans (hx y)

private theorem representatives (hg : Flow G q) {a b}
    (hn : ¬ Reach q a b) :
    ∃ f : Fin N → Fin N, f a = a ∧ f b = b ∧
      (∀ x, Reach q x (f x)) ∧ (∀ x y, Reach q x y → f x = f y) := by
  classical
  let C (x) : Set (Fin N) := {y | Reach q x y}
  have ne (x) : (C x).Nonempty := ⟨x,.refl⟩
  let select (A : Set (Fin N)) (hA : A.Nonempty) :=
    if a ∈ A then a else if b ∈ A then b else hA.choose
  let f x := select (C x) (ne x)
  have ha : a ∈ C a := .refl
  have hb : b ∈ C b := .refl
  have hba : a ∉ C b := fun he => hn (hg.reverse he)
  refine ⟨f,by simp [f,select,ha],by simp [f,select,hb,hba],?_,?_⟩
  · intro x
    change select (C x) (ne x) ∈ C x
    unfold select
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · exact (ne x).choose_spec
  · intro x y hxy
    have he : C x = C y := Set.ext fun _ =>
      ⟨fun h => (hg.reverse hxy).trans h,fun h => hxy.trans h⟩
    unfold f
    congr 1

private def connector (S : Finset (Fin N)) (a b x y : Fin N) :=
  (x ∈ S ↔ y ∉ S) ∧ (x = a ∨ x = b ∨ y = a ∨ y = b)

private def join (q : MatrixData N) (S : Finset (Fin N)) (a b : Fin N) (f : Fin N → Fin N)
    (x y : Fin N) := Active q x y ∨ (f x = x ∧ f y = y ∧ connector S a b x y)

variable {a b : Fin N} {f : Fin N → Fin N}

private theorem join_connected (hg : Flow G q) (ha : a ∈ S) (hb : b ∉ S)
    (fa : f a = a) (fb : f b = b) (hf : ∀ x, Reach q x (f x))
    (hc : ∀ x y, Reach q x y → f x = f y) :
    ∀ x y, ReflTransGen (join q S a b f) x y := by
  let H := join q S a b f
  have lift (x y) := ReflTransGen.mono (p := H)
    (r := Active q) (fun _ _ h => Or.inl h) x y
  have ab : H a b := .inr ⟨fa,fb,by simp [connector,ha,hb]⟩
  have ba : H b a := .inr ⟨fb,fa,by simp [connector,ha,hb]⟩
  have toHub (u) (hu : f u = u) : ReflTransGen H u a ∧ ReflTransGen H a u := by
    by_cases hs : u ∈ S
    · have ub : H u b := .inr ⟨hu,fb,by simp [connector,hs,hb]⟩
      have bu : H b u := .inr ⟨fb,hu,by simp [connector,hs,hb]⟩
      exact ⟨(ReflTransGen.single ub).tail ba,(ReflTransGen.single ab).tail bu⟩
    · exact ⟨.single (.inr ⟨hu,fa,by simp [connector,hs,ha]⟩),
        .single (.inr ⟨fa,hu,by simp [connector,hs,ha]⟩)⟩
  have hub (x) := toHub (f x) (hc x (f x) (hf x)).symm
  exact fun x y => ((lift _ _ (hf x)).trans (hub x).1).trans
    ((hub y).2.trans (lift _ _ (hg.reverse (hf y))))

private theorem join_respects (hc : ∀ x y, Reach q x y → f x = f y)
    (β : TreeFamily (join q S a b f)) : Respects q β := by
  intro r x hxr hx
  by_contra he
  obtain ⟨fx,fy,_⟩ := ((β r).valid_edge x hxr).resolve_left he
  have eq (v) (hv : Reach q v r) (fv : f v = v) : v = x :=
    fv.symm.trans ((hc v r hv).trans ((hc x r hx).symm.trans fx))
  -- If the tree left through x it would have to return through x.
  have inv (k : ℕ) : Reach q (((β r).parent^[k]) x) r → ((β r).parent^[k]) x = x := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      set u := ((β r).parent^[k]) x
      intro hp
      by_cases hu : Reach q u r
      · rw [ih hu] at hp ⊢
        exact eq _ hp fy
      · have hn : u ≠ r := fun hur => hu (hur.symm ▸ (show Reach q r r from .refl))
        rcases (β r).valid_edge u hn with h | h
        · exact (hu (hp.head h)).elim
        exact eq _ hp h.2.1
  have hh := inv N
  rw [(β r).reaches_root] at hh
  exact hxr (hh .refl).symm

private theorem join_independent (hg : Flow G q) (hG : PureBipartite G S)
    (hi : TransportIndependent q) (ha : a ∈ S) (hb : b ∉ S)
    (hc : ∀ x y, Reach q x y → f x = f y) :
    IndependentArcs (join q S a b f) := by
  classical
  intro d
  obtain ⟨t,h,he⟩ := hi d
  let T (x) := if x ∈ S then d (x,b) - d (a,b) else d (x,a) - d (b,a)
  let H (y) := if y ∈ S then d (b,y) else d (a,y)
  have star (x y) (hp : connector S a b x y) : d (x,y) = T x + H y := by
    rcases hp with ⟨hxy,hx|hx|hy|hy⟩
    · subst x; simp [T,H,ha,hxy.mp ha]
    · subst x; simp [T,H,hb,not_not.mp (mt hxy.mpr hb)]
    · subst y; simp [T,H,ha,mt hxy.mp (not_not.mpr ha)]
    · subst y; simp [T,H,hb,hxy.mpr hb]
  let shift (x) := if (x ∈ S ↔ f x ∈ S) then T (f x) - t (f x) else h (f x) - H (f x)
  let adj (x) := if (x ∈ S ↔ f x ∈ S) then H (f x) - h (f x) else t (f x) - T (f x)
  refine ⟨fun x => t x + shift x, fun y => h y + adj y,fun x y hp => ?_⟩
  rcases hp with hp | ⟨fx,fy,hs⟩
  · have hxy := hG x y (hg.edge hp)
    have hf := hc x y (.single hp)
    rw [he x y hp]
    simp only [shift,adj,hf]
    by_cases hx : x ∈ S
    · by_cases hy : f y ∈ S <;> simp [hx,hxy.mp hx,hy] <;> ring
    · have hy := not_not.mp (mt hxy.mpr hx)
      by_cases hz : f y ∈ S <;> simp [hx,hy,hz] <;> ring
  · rw [star x y hs]
    simp [shift,adj,fx,fy]

/-- The positive subgraph can be completed on exactly the same vertices.
Every tree family of the completion respects the original support. -/
theorem independent_completion (hg : Flow G q) (hi : TransportIndependent q)
    (hG : PureBipartite G S) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ∃ H : Fin N → Fin N → Prop, PureBipartite H S ∧ (∀ x y, ReflTransGen H x y) ∧
      IndependentArcs H ∧ Flow H q ∧ ∀ β : TreeFamily H, Respects q β := by
  by_cases h : ∀ x y, Reach q x y
  · exact ⟨Active q, fun _ _ e => hG _ _ (hg.edge e), h,hi,
      ⟨hg.nonneg,fun x y hn => le_antisymm (le_of_not_gt hn) (hg.nonneg _),hg.balance⟩,
      fun β r x hx _ => (β r).valid_edge x hx⟩
  obtain ⟨a,ha,b,hb,hn⟩ := centers hg hS hSc h
  obtain ⟨f,fa,fb,hf,hc⟩ := representatives hg hn
  refine ⟨join q S a b f,?_,join_connected hg ha hb fa fb hf hc,
    join_independent hg hG hi ha hb hc,⟨hg.nonneg,?_,hg.balance⟩,join_respects hc⟩
  · intro x y he
    exact he.elim (fun hp => hG _ _ (hg.edge hp)) (fun hp => hp.2.2.1)
  · intro x y hn
    exact le_antisymm (le_of_not_gt (fun hp => hn (.inl hp))) (hg.nonneg _)

end
end FancherHorowitz.BipartiteGate2
