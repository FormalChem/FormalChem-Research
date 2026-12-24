import Conjectures.FancherHorowitz.BipartiteGate2.Dual

/-! Eliminate dependence in the two transportation problems by moving along
a common direction for all families. No positivity on unused arcs is needed. -/

open Function
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- Every cost on the support is a sum of a row price and a column price.
This is the incidence independence condition for a transportation basis. -/
def TransportIndependent (q : MatrixData N) : Prop :=
  ∀ d : MatrixData N, ∃ t h : Fin N → ℝ, ∀ a b, 0 < q (a,b) → d (a,b) = t a + h b

private def additiveCosts (q : MatrixData N) : Submodule ℝ (MatrixData N) where
  carrier := {d | ∃ t h : Fin N → ℝ, ∀ a b, 0 < q (a,b) → d (a,b) = t a + h b}
  zero_mem' := ⟨0,0,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨t,h,hx⟩ ⟨u,k,hy⟩
    exact ⟨t+u,h+k,fun a b hp => by simp only [Pi.add_apply, hx _ _ hp, hy _ _ hp]; ring⟩
  smul_mem' := by
    rintro r x ⟨t,h,hx⟩
    exact ⟨r • t,r • h,fun a b hp => by simp only [Pi.smul_apply, smul_eq_mul, hx _ _ hp, mul_add]⟩

private theorem descent {q : MatrixData N} (hn : ¬ TransportIndependent q)
    (w : MatrixData N) :
    ∃ z : MatrixData N, (∀ e, ¬0 < q e → z e = 0) ∧
      (∀ a, ∑ b, z (a,b) = 0) ∧ (∀ b, ∑ a, z (a,b) = 0) ∧
      (∃ e, 0 < z e) ∧ 0 ≤ ∑ e, z e * w e := by
  have hlt : additiveCosts q < ⊤ := lt_top_iff_ne_top.mpr fun he =>
    hn (fun d => show d ∈ additiveCosts q from he.symm ▸ Submodule.mem_top)
  obtain ⟨f,hf,hker⟩ := (additiveCosts q).exists_le_ker_of_lt_top hlt
  obtain ⟨g,hg,hgker,hw⟩ :
      ∃ g : MatrixData N →ₗ[ℝ] ℝ, g ≠ 0 ∧ additiveCosts q ≤ g.ker ∧ 0 ≤ g w := by
    rcases le_total 0 (f w) with h|h
    · exact ⟨f,hf,hker,h⟩
    · exact ⟨-f,neg_ne_zero.mpr hf,fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.neg_apply, LinearMap.mem_ker.mp (hker hx), neg_zero],
        by simpa using h⟩
  let z : MatrixData N := fun e => g (Pi.single e 1)
  have rep (x : MatrixData N) : g x = ∑ e, z e * x e :=
    functional_repr (LinearMap.toContinuousLinearMap g) x
  have zero (x : MatrixData N) (hx : x ∈ additiveCosts q) : g x = 0 :=
    LinearMap.mem_ker.mp (hgker hx)
  have rows (a : Fin N) : ∑ b, z (a,b) = 0 := by
    let t : Fin N → ℝ := Pi.single a 1
    have h := zero (fun e => t e.1) ⟨t,0,by simp⟩
    rw [rep, Fintype.sum_prod_type] at h
    simpa [t,Pi.single_apply,mul_ite,← Finset.sum_mul] using h
  have cols (b : Fin N) : ∑ a, z (a,b) = 0 := by
    let t : Fin N → ℝ := Pi.single b 1
    have h := zero (fun e => t e.2) ⟨0,t,by simp⟩
    rw [rep, Fintype.sum_prod_type] at h
    simpa [t,Pi.single_apply,mul_ite] using h
  refine ⟨z,fun e he => zero _ ⟨0,0,?_⟩,rows,cols,?_,by rwa [← rep]⟩
  · intro a b h
    have hne : (a,b) ≠ e := by rintro rfl; exact he h
    simp [hne]
  · by_contra! h
    have hz : ∑ e, z e = 0 := by rw [Fintype.sum_prod_type]; simp [rows]
    have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hz
    apply hg
    apply LinearMap.ext
    intro x
    rw [rep]
    simp [fun i => he i (Finset.mem_univ i)]

private def support (q : MatrixData N) := Finset.univ.filter fun e => 0 < q e

/-- Simultaneous sparsification. Each root keeps its marginal, and the
signed edge cost can only decrease, regardless of the tree family. -/
theorem Flow.sparsify {q : MatrixData N} (hq : Flow G q) (w : MatrixData N) :
    ∃ p, Flow G p ∧ TransportIndependent p ∧
      (∀ a, ∑ b, p (a,b) = ∑ b, q (a,b)) ∧
      (∑ e, p e * w e) ≤ ∑ e, q e * w e := by
  classical
  generalize hk : (support q).card = k
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    by_cases hi : TransportIndependent q
    · exact ⟨q,hq,hi,fun _ => rfl,le_rfl⟩
    obtain ⟨z,hz,hr,hc,⟨e,he⟩,hw⟩ := descent hi w
    obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image (support z) (fun i => q i / z i)
      ⟨e, by simp [support,he]⟩
    have hup : 0 < z u := (Finset.mem_filter.mp hu).2
    have huq : 0 < q u := by by_contra h; exact hup.ne' (hz u h)
    let step := q u / z u
    have hl : 0 ≤ step := (div_pos huq hup).le
    let p : MatrixData N := fun i => q i - step * z i
    have hp0 (i) (h : ¬ 0 < q i) : p i = 0 := by
      simp [p,hz i h,le_antisymm (le_of_not_gt h) (hq.nonneg i)]
    have hrow (a) : ∑ b, p (a,b) = ∑ b, q (a,b) := by
      simp only [p,Finset.sum_sub_distrib,← Finset.mul_sum,hr,mul_zero,sub_zero]
    have hp : Flow G p := by
      refine ⟨fun i => sub_nonneg.mpr ?_,fun a b hn => hp0 _ (by simp [hq.supported a b hn]),?_⟩
      · rcases lt_or_ge 0 (z i) with h|h
        · exact (le_div_iff₀ h).mp (hmin i (by simp [support,h]))
        · exact (mul_nonpos_of_nonneg_of_nonpos hl h).trans (hq.nonneg i)
      · intro a
        rw [hrow,hq.balance]
        simp only [p,Finset.sum_sub_distrib,← Finset.mul_sum,hc,mul_zero,sub_zero]
    have hlt : (support p).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      have hsub : support p ⊆ support q := by
        intro i
        simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
        exact fun h => by by_contra hn; exact h.ne' (hp0 i hn)
      apply (Finset.ssubset_iff_of_subset hsub).mpr
      exact ⟨u,by simp [support,huq],by simp [support,p,step,div_mul_cancel₀ _ hup.ne']⟩
    obtain ⟨r,hf,hi',hm,hle⟩ := ih _ hlt hp rfl
    refine ⟨r,hf,hi',fun a => (hm a).trans (hrow a),hle.trans ?_⟩
    simp only [p,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    exact sub_le_self _ (mul_nonneg hl hw)

def signedData (S : Finset (Fin N)) (d : MatrixData N) : MatrixData N :=
  fun e => (cutIndicator S e.1 - cutIndicator S e.2) * d e

def sign (S : Finset (Fin N)) (a : Fin N) : ℝ := if a ∈ S then 1 else -1

theorem sign_eq {S : Finset (Fin N)} (hG : PureBipartite G S)
    {a b : Fin N} (h : G a b) : cutIndicator S a - cutIndicator S b = sign S a := by
  by_cases ha : a ∈ S
  · simp [cutIndicator,sign,ha,(hG a b h).mp ha]
  · have hb := not_not.mp (mt (hG a b h).mpr ha)
    simp [cutIndicator,sign,ha,hb]

theorem energy_split {S : Finset (Fin N)} (hG : PureBipartite G S)
    {q : MatrixData N} (hq : Flow G q) (d : MatrixData N) (α : TreeFamily G) :
    energy S d q α = (∑ a, (∑ b, q (a,b)) * (sign S a * G_factor d α a)) +
      ∑ e, q e * signedData S d e := by
  simp only [energy, cost, signedData, Fintype.sum_prod_type, mul_add,Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : G a b
  · simp only [sign_eq hG h]
  · simp [hq.supported a b h]

theorem mixed_iff_independent [DecidableRel G] {S : Finset (Fin N)} (hG : PureBipartite G S)
    (d : MatrixData N) :
    (∃ θ ψ, MixedBinaryCutPotential G S d θ ψ) ↔
      ∀ q, Flow G q → TransportIndependent q →
        ∃ α : TreeFamily G, IsDominant G α ∧ 0 ≤ energy S d q α := by
  rw [mixed_iff_flow]
  refine ⟨fun h q hq _ => h q hq,fun h q hq => ?_⟩
  obtain ⟨p,hp,hi,hm,hle⟩ := hq.sparsify (signedData S d)
  obtain ⟨α,ha,he⟩ := h p hp hi
  rw [energy_split hG hp] at he
  exact ⟨α,ha,by
    rw [energy_split hG hq]
    simp only [hm] at he
    exact he.trans (add_le_add le_rfl hle)⟩

/-- Pick one destination per source. The other positive arcs entering S
are all charged against a single copy of S modulo constant prices. -/
def extraArcs (S : Finset (Fin N)) (q : MatrixData N) (b : Fin N → Fin N) :=
  Finset.univ.filter fun e : Fin N × Fin N => 0 < q e ∧ e.2 ∈ S ∧ e.2 ≠ b e.1

theorem TransportIndependent.extra_bound {q : MatrixData N} (hi : TransportIndependent q)
    (S : Finset (Fin N)) (hS : S.Nonempty) :
    ∃ b : Fin N → Fin N, (extraArcs S q b).card < S.card := by
  classical
  obtain ⟨o,ho⟩ := hS
  have hex (a : Fin N) : ∃ b ∈ S, (∃ j ∈ S, 0 < q (a,j)) → 0 < q (a,b) := by
    by_cases h : ∃ j ∈ S, 0 < q (a,j)
    · obtain ⟨b,hb,hp⟩ := h
      exact ⟨b,hb,fun _ => hp⟩
    exact ⟨o,ho,fun h' => (h h').elim⟩
  choose b hb hp using hex
  let E := extraArcs S q b
  have mem (e : ↥E) : 0 < q e.val ∧ e.val.2 ∈ S ∧ e.val.2 ≠ b e.val.1 :=
    (Finset.mem_filter.mp e.property).2
  let D : (↥S → ℝ) →ₗ[ℝ] ((↥E → ℝ) × ℝ) :=
    { toFun := fun h => (fun e => h ⟨e.val.2,(mem e).2.1⟩ - h ⟨b e.val.1,hb _⟩,h ⟨o,ho⟩)
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp [mul_sub] }
  have hsur : Surjective D := by
    rintro ⟨y,r⟩
    let d : MatrixData N := fun e => if he : e ∈ E then y ⟨e,he⟩ else 0
    obtain ⟨t,h,ht⟩ := hi d
    refine ⟨fun v => h v.val - h o + r,Prod.ext (funext fun e => ?_) ?_⟩
    · have h1 := ht e.val.1 e.val.2 (mem e).1
      have h2 := ht e.val.1 (b e.val.1) (hp _ ⟨e.val.2,(mem e).2.1,(mem e).1⟩)
      have hm : (e.val.1,b e.val.1) ∉ E := by simp [E,extraArcs]
      have he : d (e.val.1,e.val.2) = y e := dite_eq_left e.property
      rw [he] at h1
      simp only [d,dite_eq_right hm] at h2
      change h e.val.2 - h o + r - (h (b e.val.1) - h o + r) = y e
      linarith
    · change h o - h o + r = r
      ring
  have h := LinearMap.finrank_le_finrank_of_surjective hsur
  simp only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_coe] at h
  exact ⟨b,h⟩

theorem TransportIndependent.flip {q : MatrixData N} (hi : TransportIndependent q) :
    TransportIndependent (fun e => q e.swap) := by
  intro d
  obtain ⟨t,h,hh⟩ := hi (fun e => d e.swap)
  exact ⟨h,t,fun a b hp => (hh b a hp).trans (add_comm _ _)⟩

/-- With three left vertices there are at most two exceptional arcs in
each direction, even when the right side has arbitrarily many vertices. -/
def TwoExceptions (S : Finset (Fin N)) (q : MatrixData N) : Prop :=
  ∃ b c : Fin N → Fin N, (extraArcs S q b).card ≤ 2 ∧
    (extraArcs S (fun e => q e.swap) c).card ≤ 2

theorem TransportIndependent.two_exceptions {q : MatrixData N} (hi : TransportIndependent q)
    {S : Finset (Fin N)} (hS : S.card = 3) : TwoExceptions S q := by
  have hn := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := hi.extra_bound S hn
  obtain ⟨c,hc⟩ := hi.flip.extra_bound S hn
  exact ⟨b,c,by omega,by omega⟩

end
end FancherHorowitz.BipartiteGate2
