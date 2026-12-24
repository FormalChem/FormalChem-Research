import Conjectures.FancherHorowitz.BipartiteGate2.Relay

/-! Eliminate redundant right vertices of in- and out-degree one by
varying their throughputs while fixing the balance on the left. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {S : Finset (Fin N)} {q : MatrixData N}

def Relay (G : Fin N → Fin N → Prop) (c : Fin N) : Prop :=
  (∃! i, G i c) ∧ (∃! j, G c j)

def ArcMask (G : Fin N → Fin N → Prop) [DecidableRel G] : MatrixData N :=
  fun e => if G e.1 e.2 then 1 else 0

theorem IndependentArcs.exceptions [DecidableRel G] (hi : IndependentArcs G)
    (hG : PureBipartite G S) (hConn : ∀ i j, ReflTransGen G i j)
    (hs : S.Nonempty) :
    ∃ B : Finset (Fin N), B.card ≤ 2 * (S.card - 1) ∧ ∀ c, c ∉ S → c ∉ B → Relay G c := by
  have h : TransportIndependent (ArcMask G) := by
    intro d
    obtain ⟨t,u,ht⟩ := hi d
    exact ⟨t,u,fun a b hp => ht a b (by by_contra hn; simp [ArcMask,hn] at hp)⟩
  obtain ⟨p,hp⟩ := h.extra_bound S hs
  obtain ⟨r,hr⟩ := h.flip.extra_bound S hs
  let O := (extraArcs S (ArcMask G) p).image Prod.fst
  let I := (extraArcs S (fun e => ArcMask G e.swap) r).image Prod.fst
  have ho : O.card < S.card := lt_of_le_of_lt Finset.card_image_le hp
  have hi' : I.card < S.card := lt_of_le_of_lt Finset.card_image_le hr
  refine ⟨O ∪ I,(Finset.card_union_le O I).trans (by omega),?_⟩
  intro c hc hn
  obtain ⟨v,hv⟩ := hs
  have hvn : v ≠ c := fun he => hc (he ▸ hv)
  constructor
  · have fu (i) (he : G i c) : i = r c := by
      by_contra hne
      have his := (hG _ _ he).mpr hc
      exact hn (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(c,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ArcMask,he],his,hne⟩,rfl⟩))
    rcases (hConn v c).cases_tail with h|⟨i,_,he⟩
    · exact (hvn h.symm).elim
    exact ⟨i,he,fun j hj => (fu j hj).trans (fu i he).symm⟩
  · have fu (i) (he : G c i) : i = p c := by
      by_contra hne
      have his := not_not.mp (mt (hG _ _ he).mpr hc)
      exact hn (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(c,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ArcMask,he],his,hne⟩,rfl⟩))
    rcases (hConn c v).cases_head with h|⟨i,he,_⟩
    · exact (hvn h.symm).elim
    exact ⟨i,he,fun j hj => (fu j hj).trans (fu i he).symm⟩

def activeRight (S : Finset (Fin N)) (q : MatrixData N) :=
  Sᶜ.filter fun c => ∃ i, 0 < q (c,i)

private def scaleRight (S : Finset (Fin N)) (q : MatrixData N) (f : Fin N → ℝ) : MatrixData N :=
  fun e => f (if e.1 ∈ S then e.2 else e.1) * q e

private theorem scale_in (hg : PureBipartite G S) (hq : Flow G q)
    (f : Fin N → ℝ) {c} (hc : c ∉ S) (i) :
    scaleRight S q f (i,c) = f c * q (i,c) := by
  by_cases h : G i c
  · simp [scaleRight,(hg _ _ h).mpr hc]
  · simp [scaleRight,hq.supported _ _ h]

private theorem scale_bal (hg : PureBipartite G S) (hq : Flow G q)
    (f : Fin N → ℝ) {c} (hc : c ∉ S) :
    ∑ i, scaleRight S q f (c,i) = ∑ i, scaleRight S q f (i,c) := by
  simp_rw [scale_in hg hq f hc]
  simp [scaleRight,hc,← Finset.mul_sum,hq.balance c]

private theorem relay_zero (hg : PureBipartite G S) (hq : Flow G q)
    {α : TreeFamily G} (ha : IsDominant G α) (d : MatrixData N)
    {c} (hc : c ∉ S) (hr : Relay G c) :
    (∑ i, q (i,c) * cost S d α (i,c)) + (∑ i, q (c,i) * cost S d α (c,i)) = 0 := by
  obtain ⟨⟨a,hac,hi⟩,⟨b,hcb,ho⟩⟩ := hr
  have has := (hg a c hac).mpr hc
  have hbs := not_not.mp (mt (hg c b hcb).mpr hc)
  have h1 (i) (_ : i ∈ Finset.univ) (hn : i ≠ a) : q (i,c) = 0 :=
    hq.supported _ _ (fun he => hn (hi i he))
  have h2 (i) (_ : i ∈ Finset.univ) (hn : i ≠ b) : q (c,i) = 0 :=
    hq.supported _ _ (fun he => hn (ho i he))
  have he := hq.balance c
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ b) h2,
    Finset.sum_eq_single_of_mem _ (Finset.mem_univ a) h1] at he
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
      (fun i m h => by rw [h1 i m h,zero_mul]),
    Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
      (fun i m h => by rw [h2 i m h,zero_mul]),he]
  have ht := relay_eq hac hcb (fun h => hc (h ▸ has)) (fun h => hc (h ▸ hbs)) hi ho ha d
  simp [cost,cutIndicator,has,hbs,hc,ht]
  ring

private theorem scale_zero (hg : PureBipartite G S) (hq : Flow G q)
    {α : TreeFamily G} (ha : IsDominant G α) (d : MatrixData N)
    (f : Fin N → ℝ) (hf : ∀ c, f c ≠ 0 → c ∉ S ∧ Relay G c) :
    energy S d (scaleRight S q f) α = 0 := by
  let x (i j : Fin N) := q (i,j) * cost S d α (i,j)
  have he (i j) : scaleRight S q f (i,j) * cost S d α (i,j) =
      f i * x i j + f j * x i j := by
    by_cases h : G i j
    · by_cases hi : i ∈ S
      · have hfi : f i = 0 := by by_contra hn; exact (hf i hn).1 hi
        simp [scaleRight,hi,hfi,x,mul_assoc]
      · have hj := not_not.mp (mt (hg i j h).mpr hi)
        have hfj : f j = 0 := by by_contra hn; exact (hf j hn).1 hj
        simp [scaleRight,hi,hfj,x,mul_assoc]
    · simp [scaleRight,x,hq.supported _ _ h]
  simp only [energy,Fintype.sum_prod_type,he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j * x i j)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hn : f c = 0
  · simp [hn]
  rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,add_comm]
  exact mul_eq_zero_of_right _ (relay_zero hg hq ha d (hf c hn).1 (hf c hn).2)

private def divergence (p : MatrixData N) (i : Fin N) := (∑ j, p (i,j)) - ∑ j, p (j,i)

private theorem relay_direction (hg : PureBipartite G S) (hq : Flow G q)
    (hs : S.Nonempty) (P : Finset (Fin N)) (hp : S.card ≤ P.card) :
    ∃ f : Fin N → ℝ, (∀ c, c ∉ P → f c = 0) ∧ (∀ c, f c ≤ 1) ∧
      (∃ c ∈ P, f c = 1) ∧ ∀ i, divergence (scaleRight S q f) i = 0 := by
  classical
  obtain ⟨o,ho⟩ := hs
  let U := S.erase o
  let ext (y : ↥P → ℝ) (x : Fin N) := if hx : x ∈ P then y ⟨x,hx⟩ else 0
  have add (y z : ↥P → ℝ) (x) : ext (y+z) x = ext y x + ext z x := by
    by_cases h : x ∈ P <;> simp [ext,h]
  have sm (r : ℝ) (y : ↥P → ℝ) (x) : ext (r • y) x = r * ext y x := by
    by_cases h : x ∈ P <;> simp [ext,h]
  let D : (↥P → ℝ) →ₗ[ℝ] (↥U → ℝ) :=
    { toFun := fun y i => divergence (scaleRight S q (ext y)) i.val
      map_add' := by
        intro y z
        ext i
        simp only [Pi.add_apply,divergence,scaleRight,add,add_mul,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro r y
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, divergence,
          scaleRight,sm,mul_assoc,← Finset.mul_sum,mul_sub] }
  have hn : ¬Injective D := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi,Fintype.card_coe] at hle
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem ho)) (hp.trans hle)
  obtain ⟨y,hy,v,hv⟩ : ∃ y, D y = 0 ∧ ∃ v, 0 < y v := by
    unfold Injective at hn
    push Not at hn
    obtain ⟨u,v,h,hne⟩ := hn
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := not_forall.mp fun h => hne (funext h)
    rcases hi.lt_or_gt with hlt|hlt
    · exact ⟨v-u,by rw [map_sub,h,sub_self],i,sub_pos.mpr hlt⟩
    · exact ⟨u-v,by rw [map_sub,h,sub_self],i,sub_pos.mpr hlt⟩
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ y ⟨v,Finset.mem_univ _⟩
  have hk := hv.trans_le (hmax v (Finset.mem_univ _))
  let z := (y k)⁻¹ • y
  have hz : D z = 0 := by simp [z,hy]
  let f := ext z
  have off (c) (hc : c ∉ P) : f c = 0 := by simp [f,ext,hc]
  refine ⟨f,off,?_,⟨k.val,k.property,?_⟩,?_⟩
  · intro c
    by_cases hc : c ∈ P
    · simp only [f,ext,dite_eq_left hc,z,Pi.smul_apply,smul_eq_mul]
      rw [inv_mul_le_iff₀ hk,mul_one]
      exact hmax _ (Finset.mem_univ _)
    · rw [off c hc]; norm_num
  · simp [f,ext,z,k.property,hk.ne']
  · let p := scaleRight S q f
    have out (i : Fin N) (_ : i ∈ Finset.univ) (hi : i ≠ o) : divergence p i = 0 := by
      by_cases his : i ∈ S
      · exact congrFun hz (⟨i,Finset.mem_erase.mpr ⟨hi,his⟩⟩ : ↥U)
      · exact sub_eq_zero.mpr (scale_bal hg hq f his)
    intro i
    by_cases hi : i = o
    · subst i
      rw [← Finset.sum_eq_single_of_mem o (Finset.mem_univ _) out]
      simp only [divergence,Finset.sum_sub_distrib,sub_eq_zero]
      exact Finset.sum_comm
    exact out i (Finset.mem_univ _) hi

/-- Keep all branching vertices. The remaining right vertices carry
redundant transit flow, with at most |S| - 1 independent balance conditions.
Eliminating this redundancy preserves every dominant family's energy exactly. -/
theorem thin_flow (hg : PureBipartite G S) (hq : Flow G q)
    (hs : S.Nonempty) (B : Finset (Fin N)) (hb : ∀ c, c ∉ S → c ∉ B → Relay G c) :
    ∃ p, Flow G p ∧ (activeRight S p).card ≤ B.card + (S.card - 1) ∧
      ∀ (α : TreeFamily G), IsDominant G α → ∀ d, energy S d p α = energy S d q α := by
  classical
  generalize hk : (activeRight S q).card = k
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    let P := activeRight S q \ B
    by_cases h : S.card ≤ P.card
    · obtain ⟨f,hoff,hle,⟨c,hc,he⟩,hbal⟩ := relay_direction hg hq hs P h
      let z := scaleRight S q f
      let p := q - z
      have eq (e : Fin N × Fin N) :
          p e = (1 - f (if e.1 ∈ S then e.2 else e.1)) * q e := by
        simp only [p,z,scaleRight,Pi.sub_apply,sub_mul,one_mul]
      have hp : Flow G p := by
        refine ⟨fun e => by rw [eq]; exact mul_nonneg (sub_nonneg.mpr (hle _)) (hq.nonneg _),
          fun i j hn => by rw [eq,hq.supported i j hn,mul_zero],?_⟩
        intro i
        have heq := sub_eq_zero.mp (hbal i)
        simp only [p,z,Pi.sub_apply,Finset.sum_sub_distrib,hq.balance i,heq]
      have hlt : (activeRight S p).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        have sub : activeRight S p ⊆ activeRight S q := by
          intro i hmem
          obtain ⟨his,j,hj⟩ := Finset.mem_filter.mp hmem
          refine Finset.mem_filter.mpr ⟨his,j,lt_of_le_of_ne (hq.nonneg _) ?_⟩
          intro hz
          rw [eq,← hz,mul_zero] at hj
          exact lt_irrefl _ hj
        apply (Finset.ssubset_iff_of_subset sub).mpr
        have hca := (Finset.mem_sdiff.mp hc).1
        have hcs := Finset.mem_compl.mp (Finset.mem_filter.mp hca).1
        refine ⟨c,hca,fun hm => ?_⟩
        obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hm).2
        rw [eq] at hj
        simp [hcs,he] at hj
      obtain ⟨r,hr,hrc,hre⟩ := ih _ hlt hp rfl
      refine ⟨r,hr,hrc,fun α ha d => (hre α ha d).trans ?_⟩
      have hf (x) (hx : f x ≠ 0) : x ∉ S ∧ Relay G x := by
        have hx' : x ∈ P := by by_contra hn; exact hx (hoff x hn)
        obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx'
        have hxs := Finset.mem_compl.mp (Finset.mem_filter.mp hm).1
        exact ⟨hxs,hb x hxs hn⟩
      have hz : energy S d z α = 0 := scale_zero hg hq ha d f hf
      simp only [energy,p,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at hz ⊢
      rw [hz,sub_zero]
    · have hle : (activeRight S q).card ≤ P.card + B.card :=
        Finset.card_le_card_sdiff_add_card
      exact ⟨q,hq,by omega,fun _ _ _ => rfl⟩

end
end FancherHorowitz.BipartiteGate2
