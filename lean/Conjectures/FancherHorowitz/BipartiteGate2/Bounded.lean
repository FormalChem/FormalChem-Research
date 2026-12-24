import Conjectures.FancherHorowitz.BipartiteGate2.Embedding

/-! Keeping the left side fixed gives a bounded-order test. Both the
reduction and the converse preserve the cardinality of the left side. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {S : Finset (Fin N)} {q : MatrixData N}

/-- All graph sizes with prescribed left cardinality. -/
def MixedAt (k : ℕ) : Prop :=
  ∀ {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G] (S : Finset (Fin N)),
    S.card = k → S.Nonempty → Sᶜ.Nonempty → PureBipartite G S →
    (∀ i j, ReflTransGen G i j) → ∀ d : MatrixData N, ∃ θ ψ, MixedBinaryCutPotential G S d θ ψ

/-- The bounded test uses independent arc sets and head costs only. -/
def BoundedHead (k n : ℕ) : Prop :=
  ∀ {K : ℕ}, K ≤ n → ∀ (H : Fin K → Fin K → Prop) [DecidableRel H] (T : Finset (Fin K)),
    T.card = k → T.Nonempty → Tᶜ.Nonempty → PureBipartite H T →
    (∀ i j, ReflTransGen H i j) → IndependentArcs H →
    ∀ h : Fin K → ℝ, ∃ θ ψ, MixedBinaryCutPotential H T (headData h) θ ψ

private theorem image_contains (hG : PureBipartite G S) (hq : Flow G q)
    {K : ℕ} {f : Fin K → Fin N} (hf : ∀ i, i ∈ S ∪ activeRight S q → i ∈ Set.range f) :
    Contains f q := by
  intro a b hp
  have ok (i j) (h : Active q i j) : i ∈ Set.range f := by
    apply hf
    by_cases hi : i ∈ S
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi,j,h⟩)
  refine ⟨ok a b hp,?_⟩
  rcases (hq.back hp).cases_head with h|⟨c,h,_⟩
  · have he := hG a b (hq.edge hp)
    subst b
    exact (not_iff_self he.symm).elim
  exact ok b c h

private theorem thin_winner [DecidableRel G] {k n : ℕ} (ht : BoundedHead k n)
    (hk : S.card = k) (hs : S.Nonempty) (hG : PureBipartite G S)
    (hConn : ∀ i j, ReflTransGen G i j) (hi : IndependentArcs G)
    (hq : Flow G q) (hm : S.card + (activeRight S q).card ≤ n) (h : Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ 0 ≤ energy S (headData h) q α := by
  classical
  by_cases hn : (activeRight S q).Nonempty
  · let V := S ∪ activeRight S q
    let f : Fin V.card → Fin N := fun i => (V.equivFin.symm i).val
    have hf : Injective f := Subtype.val_injective.comp V.equivFin.symm.injective
    have onto (x) (hx : x ∈ V) : x ∈ Set.range f :=
      ⟨V.equivFin ⟨x,hx⟩,by simp [f]⟩
    have hc := image_contains hG hq onto
    have hK : V.card ≤ n := (Finset.card_union_le _ _).trans hm
    let T := pullSide f S
    have hT : T.card = k := by
      rw [← hk]
      apply Finset.card_bij (fun i _ => f i)
      · exact fun i he => (Finset.mem_filter.mp he).2
      · exact fun _ _ _ _ he => hf he
      · intro a ha
        obtain ⟨i,hi'⟩ := onto a (Finset.mem_union_left _ ha)
        exact ⟨i,by simp [T,pullSide,hi',ha],hi'⟩
    have hTs : T.Nonempty := Finset.card_pos.mp (by rw [hT,← hk]; exact Finset.card_pos.mpr hs)
    have hTc : Tᶜ.Nonempty := by
      obtain ⟨a,ha⟩ := hn
      obtain ⟨i,hi'⟩ := onto a (Finset.mem_union_right _ ha)
      have has := Finset.mem_compl.mp (Finset.mem_filter.mp ha).1
      exact ⟨i,by simp [T,pullSide,hi',has]⟩
    have : Nonempty (Fin V.card) := ⟨hTs.choose⟩
    have hg := leftInverse_invFun hf
    have hp : PureBipartite (Active (pull f q)) T := by
      intro i j h'
      simpa [T,pullSide] using hG (f i) (f j) (hq.edge h')
    obtain ⟨H,hH,conn,ind,hflow,hr⟩ := independent_completion (pull_flow hq hf hc)
      (pull_independent hg hq hi) hp hTs hTc
    obtain ⟨β,hβ,he⟩ := (mixed_iff_flow T (headData (h ∘ f))).mp
      (ht hK H T hT hTs hTc hH conn ind (h ∘ f)) _ hflow
    exact embed_winner hConn hG hq hg hc hβ (hr β) h he
  · have hz (a b) : q (a,b) = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) (hq.nonneg _)
      have he := hG _ _ (hq.edge hp)
      by_cases ha : a ∈ S
      · have hb := he.mp ha
        rcases (hq.back hp).cases_head with h'|⟨c,h',_⟩
        · exact hb (h'.symm ▸ ha)
        exact hn ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hb,c,h'⟩⟩
      exact hn ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ha,b,hp⟩⟩
    obtain ⟨α,ha,_⟩ := lexicographic_dominance (trees_of_strongly_connected hConn) 0 0 0
    exact ⟨α,ha,by simp [energy,hz]⟩

theorem bounded_on_independent [DecidableRel G] {k : ℕ}
    (ht : BoundedHead k (4*k-3)) (hk : S.card = k) (hs : S.Nonempty)
    (hG : PureBipartite G S) (hConn : ∀ i j, ReflTransGen G i j)
    (hi : IndependentArcs G) (h : Fin N → ℝ) :
    ∃ θ ψ, MixedBinaryCutPotential G S (headData h) θ ψ := by
  apply (mixed_iff_flow _ _).mpr
  intro q hq
  obtain ⟨B,hb,hr⟩ := hi.exceptions hG hConn hs
  obtain ⟨p,hp,hc,he⟩ := thin_flow hG hq hs B hr
  have hn := Finset.card_pos.mpr hs
  obtain ⟨α,ha,hw⟩ := thin_winner ht hk hs hG hConn hi hp (by omega) h
  exact ⟨α,ha,by rwa [he α ha] at hw⟩

/-- Reduction on the same vertex set, before removing zero-throughput vertices. -/
theorem of_independent_heads (hs : S.Nonempty) (hsc : Sᶜ.Nonempty)
    (hG : PureBipartite G S) (hConn : ∀ i j, ReflTransGen G i j)
    (ht : ∀ (H : Fin N → Fin N → Prop) [DecidableRel H],
      PureBipartite H S → (∀ i j, ReflTransGen H i j) → IndependentArcs H →
        ∀ h : Fin N → ℝ, ∃ θ ψ, MixedBinaryCutPotential H S (headData h) θ ψ) :
    HeadTest G S := by
  classical
  intro q hq hi h
  obtain ⟨H,hH,conn,ind,hflow,hr⟩ := independent_completion hq hi hG hs hsc
  obtain ⟨β,hb,hb'⟩ := (mixed_iff_flow S (headData h)).mp (ht H hH conn ind h) _ hflow
  obtain ⟨α,ha,hr',he⟩ := transfer hConn hq hflow hb (hr β) S (headData h)
  rw [energy_eq_headEnergy hG hq ha hr' (t := 0) (h := h) (fun _ _ _ => by simp [headData])] at he
  exact ⟨α,ha,hr',he.symm ▸ hb'⟩

/-- Uniform reduction from all orders to at most 4k - 3 vertices. -/
theorem mixed_iff_bounded_head (k : ℕ) : MixedAt k ↔ BoundedHead k (4*k-3) := by
  constructor
  · intro Kbound K _ H _ T hk hs hsc hH conn _ h
    exact Kbound H T hk hs hsc hH conn (headData h)
  · intro ht N G _ S hk hs hsc hG conn d
    have head := of_independent_heads hs hsc hG conn
      (fun _ _ hH hc hi => bounded_on_independent ht hk hs hH hc hi)
    exact head.mixed hG d

end
end FancherHorowitz.BipartiteGate2
