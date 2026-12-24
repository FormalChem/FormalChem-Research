import Conjectures.FancherHorowitz.BipartiteGate2.Thin

/-! Removing vertices of zero throughput. The auxiliary complete graph below
is only used for extending a strictly exposing normal. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section
open FixedWDAndSI1

variable {N K : ℕ} {H : Fin K → Fin K → Prop} {G : Fin N → Fin N → Prop}
    {f : Fin K → Fin N} {g : Fin N → Fin K}

private abbrev full (N : ℕ) (_ _ : Fin N) := True

private theorem extend_tree (hg : LeftInverse g f) (r : Fin K) (T : RootedTree H r) :
    ∃ V : RootedTree (full N) (f r), ∀ x, V.parent (f x) = f (T.parent x) := by
  let p (i) := f (T.parent (g i))
  have he : Semiconj f T.parent p := fun i => by simp [p,hg i]
  have hr : p (f r) = f r := (he r).symm.trans (congrArg f T.root_fixed)
  have hu (i) : ∃ j, (p^[j]) i = f r := by
    refine ⟨K+1,?_⟩
    rw [iterate_succ_apply]
    change (p^[K]) (f (T.parent (g i))) = f r
    rw [← he.iterate_right K,T.reaches_root]
  exact ⟨⟨p,hr,fun _ _ => trivial,fun i => iterate_eq_fixed_of_exists hr (hu i)⟩,
    fun i => (he i).symm⟩

private theorem pull_tree (hg : LeftInverse g f) (r : Fin K) (V : RootedTree (full N) (f r))
    (hv : ∀ x, x ≠ r → V.parent (f x) ∈ Set.range f ∧ H x (g (V.parent (f x)))) :
    ∃ T : RootedTree H r, ∀ x, V.parent (f x) = f (T.parent x) := by
  let p (x) := g (V.parent (f x))
  have he : Semiconj f p V.parent := by
    intro x
    by_cases hx : x = r
    · simp [p,hx,V.root_fixed,hg r]
    · obtain ⟨i,hi⟩ := (hv x hx).1
      simp [p,← hi,hg i]
  have hr : p r = r := by simp [p,V.root_fixed,hg r]
  have hu (x) : ∃ j, (p^[j]) x = r :=
    ⟨N,hg.injective ((he.iterate_right N x).trans (V.reaches_root _))⟩
  exact ⟨⟨p,hr,fun x hx => (hv x hx).2,fun i => iterate_eq_fixed_of_exists hr (hu i)⟩,
    fun i => (he i).symm⟩

open scoped Classical in
private def embedData (f : Fin K → Fin N) (g : Fin N → Fin K)
    (d : MatrixData K) : MatrixData N :=
  fun e => if e.1 ∈ Set.range f then d (g e.1,g e.2) else 0

private theorem score_embed (hg : LeftInverse g f) {r : Fin K} {T : RootedTree H r}
    {V : RootedTree (full N) (f r)} (hv : ∀ x, V.parent (f x) = f (T.parent x))
    (d : MatrixData K) : cutTreeScore T d = cutTreeScore V (embedData f g d) := by
  classical
  simp only [cutTreeScore,Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have eq (x) : d (x,T.parent x) = embedData f g d (f x,V.parent (f x)) := by
    simp [embedData,hv x,hg x,hg (T.parent x)]
  rw [Fintype.sum_of_injective f hg.injective _ (fun i => embedData f g d (i,V.parent i))
    (fun i hi => by simp [embedData,hi]) eq,eq r]

private theorem extend_dominant (hg : LeftInverse g f) {β : TreeFamily H} (hb : IsDominant H β) :
    ∃ γ : TreeFamily (full N), IsDominant (full N) γ ∧
      ∀ r x, (γ (f r)).parent (f x) = f ((β r).parent x) := by
  classical
  obtain ⟨L,hL⟩ := csf_integerDominates ((all_N_dominant_iff_csf H β).mp hb)
  let w : MatrixData K := fun e => L e.1 e.2
  let valid (e : Fin N × Fin N) := e.1 ∈ Set.range f →
    e.2 ∈ Set.range f ∧ H (g e.1) (g e.2)
  let A : MatrixData N := fun e => if valid e then 0 else -1
  have conn (x y) : ReflTransGen (full N) x y := .single trivial
  obtain ⟨γ,hγ,hopt⟩ := lexicographic_dominance (trees_of_strongly_connected conn)
    A (embedData f g w) 0
  refine ⟨γ,hγ,fun r => ?_⟩
  obtain ⟨V,hv⟩ := extend_tree hg r (β r)
  have hz : cutTreeScore V A = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply ite_eq_left
    rintro ⟨x,rfl⟩
    have hx : x ≠ r := fun he => (Finset.mem_erase.mp hi).1 (congrArg f he)
    simp [hv x,hg x,hg ((β r).parent x),(β r).valid_edge x hx]
  have le (i) (_ : i ∈ Finset.univ.erase (f r)) : A (i,(γ (f r)).parent i) ≤ 0 := by
    unfold A; split <;> norm_num
  have ht := le_antisymm (hopt (f r) V).1 ((Finset.sum_nonpos le).trans_eq hz.symm)
  have hgood := (Finset.sum_eq_zero_iff_of_nonpos le).mp (ht.symm.trans hz)
  have ok (x) (hx : x ≠ r) :
      (γ (f r)).parent (f x) ∈ Set.range f ∧ H x (g ((γ (f r)).parent (f x))) := by
    have h := hgood (f x) (Finset.mem_erase.mpr ⟨hg.injective.ne hx,Finset.mem_univ _⟩)
    have hval : valid (f x,(γ (f r)).parent (f x)) := by
      by_contra hn
      simp [A,hn] at h
    simpa only [hg x] using hval ⟨x,rfl⟩
  obtain ⟨T,ht'⟩ := pull_tree hg r _ ok
  have he : T = β r := by
    by_contra hn
    have h := (hopt (f r) V).2.1 ht
    rw [← score_embed hg hv,← score_embed hg ht'] at h
    have hlt : cutTreeScore T w < cutTreeScore (β r) w := by
      simp only [cutTreeScore,w]
      exact_mod_cast Int.lt_of_add_one_le (hL r T hn)
    exact hlt.not_ge h
  subst T
  exact ht'

def pull (f : Fin K → Fin N) (q : MatrixData N) : MatrixData K :=
  fun e => q (f e.1,f e.2)

def Contains (f : Fin K → Fin N) (q : MatrixData N) : Prop :=
  ∀ a b, 0 < q (a,b) → a ∈ Set.range f ∧ b ∈ Set.range f

variable {q : MatrixData N}

theorem pull_flow (hq : Flow G q) (hf : Injective f) (hc : Contains f q) :
    Flow (Active (pull f q)) (pull f q) := by
  refine ⟨fun i => hq.nonneg _,fun a b hn =>
    le_antisymm (le_of_not_gt hn) (hq.nonneg _),fun a => ?_⟩
  have row (x) (hx : x ∉ Set.range f) : q (f a,x) = 0 :=
    le_antisymm (le_of_not_gt fun h => hx (hc _ _ h).2) (hq.nonneg _)
  have col (x) (hx : x ∉ Set.range f) : q (x,f a) = 0 :=
    le_antisymm (le_of_not_gt fun h => hx (hc _ _ h).1) (hq.nonneg _)
  simp only [pull]
  rw [Fintype.sum_of_injective f hf _ (fun x => q (f a,x)) row (fun _ => rfl),
    Fintype.sum_of_injective f hf _ (fun x => q (x,f a)) col (fun _ => rfl),hq.balance]

theorem pull_independent (hg : LeftInverse g f) (hq : Flow G q)
    (hi : IndependentArcs G) : TransportIndependent (pull f q) := by
  intro d
  obtain ⟨t,h,he⟩ := hi (fun e => d (g e.1,g e.2))
  exact ⟨t ∘ f,h ∘ f,fun a b hp => by
    simpa only [hg a,hg b,comp_apply] using he (f a) (f b) (hq.edge hp)⟩

def pullSide (f : Fin K → Fin N) (S : Finset (Fin N)) :=
  Finset.univ.filter fun i => f i ∈ S

theorem embed_winner [DecidableRel G] (hConn : ∀ i j, ReflTransGen G i j)
    {S : Finset (Fin N)} (hG : PureBipartite G S) (hq : Flow G q)
    (hg : LeftInverse g f) (hc : Contains f q)
    {β : TreeFamily H} (hb : IsDominant H β) (hr : Respects (pull f q) β)
    (h : Fin N → ℝ) (he : 0 ≤ energy (pullSide f S) (headData (h ∘ f)) (pull f q) β) :
    ∃ α : TreeFamily G, IsDominant G α ∧ 0 ≤ energy S (headData h) q α := by
  classical
  obtain ⟨γ,hγ,ht⟩ := extend_dominant hg hb
  have hfull : Flow (full N) q := ⟨hq.nonneg,fun _ _ hn => (hn trivial).elim,hq.balance⟩
  have hmap : Active q ≤ onFun (Active (pull f q)) g := by
    intro x y hp
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hc x y hp
    change Active (pull f q) (g (f a)) (g (f b))
    rw [hg a,hg b]
    exact hp
  have hγr : Respects q γ := by
    intro r x hn path
    have hx : x ∈ Set.range f := by
      rcases path.cases_head with e|⟨y,e,_⟩
      · exact (hn e).elim
      exact (hc _ _ e).1
    have hr' : r ∈ Set.range f := by
      rcases path.cases_tail with e|⟨y,_,e⟩
      · exact (hn e.symm).elim
      exact (hc _ _ e).2
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hr'
    have p : ReflTransGen (Active (pull f q)) (g (f a)) (g (f b)) :=
      ReflTransGen.lift g hmap _ _ path
    rw [hg a,hg b] at p
    rw [ht b a]
    exact hr b a (fun e => hn (congrArg f e)) p
  let d := embedData f g (headData (h ∘ f))
  have hval (r) : G_factor (headData (h ∘ f)) β r = G_factor d γ (f r) := by
    rw [G_factor_eq_cutTreeScore,G_factor_eq_cutTreeScore]
    exact score_embed hg (ht r) _
  have hev : energy (pullSide f S) (headData (h ∘ f)) (pull f q) β =
      energy S d q γ := by
    apply Fintype.sum_of_injective (Prod.map f f) (hg.injective.prodMap hg.injective)
    · rintro ⟨x,y⟩ hn
      have hz : q (x,y) = 0 := by
        refine le_antisymm (le_of_not_gt fun hp => ?_) (hq.nonneg _)
        obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hc _ _ hp
        exact hn ⟨(a,b),rfl⟩
      rw [hz,zero_mul]
    · rintro ⟨a,b⟩
      simp [pull,cost,pullSide,cutIndicator,hval,d,embedData,headData,hg b]
  obtain ⟨α,ha,hs,eq⟩ := transfer hConn hq hfull hγ hγr S d
  have hd (a b) (hp : 0 < q (a,b)) : d (a,b) = (0 : Fin N → ℝ) a + h b := by
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := hc _ _ hp
    simp [d,embedData,headData,hg y]
  rw [energy_eq_headEnergy hG hq ha hs hd] at eq
  refine ⟨α,ha,?_⟩
  rw [energy_eq_headEnergy hG hq ha hs (t := 0) (h := h) (fun _ _ _ => by simp [headData]),
    eq,← hev]
  exact he

end
end FancherHorowitz.BipartiteGate2
