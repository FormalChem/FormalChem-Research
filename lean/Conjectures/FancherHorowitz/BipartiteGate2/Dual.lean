import Conjectures.FancherHorowitz.BipartiteCutAllN
import Conjectures.FancherHorowitz.FixedWDAndSI1.AllNSI1

/-! A separating functional on edge costs is a nonnegative circulation.
The separation uses the closed cone of costs with nonnegative cycle sums. -/

open Function Relation
namespace FancherHorowitz
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

def MixedBinaryCutPotential (G : Fin N → Fin N → Prop) [DecidableRel G]
    (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ)
    (θ : TreeFamily G → ℝ) (ψ : Fin N → ℝ) : Prop :=
  UniqueWeights G θ ∧ ∀ a b, G a b → ψ a - ψ b ≤
    (cutIndicator S a - cutIndicator S b) * ((∑ α, θ α * G_factor d α a) + d (a,b))

namespace BipartiteGate2

abbrev MatrixData (N : ℕ) := Fin N × Fin N → ℝ

structure Flow (G : Fin N → Fin N → Prop) (q : MatrixData N) : Prop where
  nonneg : ∀ e, 0 ≤ q e
  supported : ∀ a b, ¬G a b → q (a,b) = 0
  balance : ∀ a, ∑ b, q (a,b) = ∑ b, q (b,a)

def cost (S : Finset (Fin N)) (d : MatrixData N) (α : TreeFamily G) : MatrixData N :=
  fun e => (cutIndicator S e.1 - cutIndicator S e.2) * (G_factor d α e.1 + d e)

def energy (S : Finset (Fin N)) (d q : MatrixData N) (α : TreeFamily G) :=
  ∑ e, q e * cost S d α e

theorem Flow.telescopes {q : MatrixData N} (hq : Flow G q) (ψ : Fin N → ℝ) :
    ∑ e, q e * (ψ e.1 - ψ e.2) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hq.balance]

theorem Flow.bound {q c : MatrixData N} (hq : Flow G q) {ψ : Fin N → ℝ}
    (h : ∀ a b, G a b → ψ a - ψ b ≤ c (a,b)) :
    0 ≤ ∑ e, q e * c e := by
  rw [← hq.telescopes ψ]
  apply Finset.sum_le_sum
  rintro ⟨a,b⟩ _
  by_cases he : G a b
  · exact mul_le_mul_of_nonneg_left (h a b he) (hq.nonneg _)
  · simp [hq.supported a b he]

def cycleSum (C : SimpleDirectedCycle G) (c : MatrixData N) :=
  ∑ x : ↥C.vertices, c (x.val, (C.next x).val)

theorem cycleSum_nonneg {c : MatrixData N} {ψ : Fin N → ℝ}
    (h : ∀ a b, G a b → ψ a - ψ b ≤ c (a,b)) (C : SimpleDirectedCycle G) :
    0 ≤ cycleSum C c := by
  have ht : ∑ x : ↥C.vertices, (ψ x - ψ (C.next x)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp C.next (fun x => ψ x.val), sub_self]
  rw [← ht]
  exact Finset.sum_le_sum fun x _ => h _ _ (C.edge x)

theorem potential_iff {c : MatrixData N} :
    (∃ ψ : Fin N → ℝ, ∀ a b, G a b → ψ a - ψ b ≤ c (a,b)) ↔
      ∀ C : SimpleDirectedCycle G, 0 ≤ cycleSum C c :=
  ⟨fun ⟨_,h⟩ => cycleSum_nonneg h, exists_potential_of_cycle_nonneg G c⟩

private def cone (G : Fin N → Fin N → Prop) : Set (MatrixData N) :=
  {c | ∀ C : SimpleDirectedCycle G, 0 ≤ cycleSum C c}

private theorem cone_closed : IsClosed (cone G) := by
  have he : cone G = ⋂ C : SimpleDirectedCycle G, {c | 0 ≤ cycleSum C c} := by
    ext c
    simp [cone]
  rw [he]
  apply isClosed_iInter
  intro C
  apply isClosed_le continuous_const
  unfold cycleSum
  exact continuous_finsetSum _ fun _ _ => continuous_apply _

private theorem cone_convex : Convex ℝ (cone G) := by
  intro c hc c' hc' s t hs ht _ C
  simp only [cycleSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact add_nonneg (mul_nonneg hs (hc C)) (mul_nonneg ht (hc' C))

theorem functional_repr {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  calc
    f x = f (∑ i, x i • Pi.single i (1 : ℝ)) := by
      congr 1
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem functional_flow (f : MatrixData N →L[ℝ] ℝ)
    (hp : ∀ c ∈ cone G, 0 ≤ f c) :
    Flow G (fun e => f (Pi.single e 1)) := by
  let q := fun e => f (Pi.single e 1)
  have hp' (c : MatrixData N) (ψ : Fin N → ℝ)
      (h : ∀ a b, G a b → ψ a - ψ b ≤ c (a,b)) : 0 ≤ f c :=
    hp c (cycleSum_nonneg h)
  have hz (c : MatrixData N) (ψ : Fin N → ℝ)
      (h : ∀ a b, G a b → c (a,b) = ψ a - ψ b) : f c = 0 := by
    have h₁ := hp' c ψ (fun a b he => (h a b he).ge)
    have h₂ := hp' (-c) (-ψ) (by
      intro a b he
      simp only [Pi.neg_apply, h a b he]
      linarith)
    rw [map_neg] at h₂
    linarith
  refine ⟨fun e => hp' _ 0 ?_, fun a b hn => hz _ 0 ?_, ?_⟩
  · intro a b _
    simp [Pi.single_apply]
    split <;> norm_num
  · intro i j he
    have hne : (i,j) ≠ (a,b) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hn he
    simp [hne]
  · intro a
    let p : Fin N → ℝ := Pi.single a 1
    have ht := hz (fun e => p e.1 - p e.2) p (fun _ _ _ => rfl)
    rw [functional_repr, Fintype.sum_prod_type] at ht
    change ∑ i, ∑ j, q (i,j) * (p i - p j) = 0 at ht
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at ht
    conv_rhs at ht => rw [Finset.sum_comm]
    simp only [← Finset.sum_mul] at ht
    simpa [p, Pi.single_apply, mul_ite] using ht

private theorem separated {ι : Type} [Finite ι] (c : ι → MatrixData N)
    (h : ¬ ∃ x ∈ convexHull ℝ (Set.range c), x ∈ cone G) :
    ∃ q, Flow G q ∧ ∀ i, (∑ e, q e * c i e) < 0 := by
  have hd : Disjoint (convexHull ℝ (Set.range c)) (cone G) :=
    Set.disjoint_left.mpr fun x hx hc => h ⟨x,hx,hc⟩
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) ((Set.finite_range c).isCompact_convexHull ℝ) cone_convex cone_closed hd
  have hv0 : v < 0 := by
    simpa using hv 0 (fun C => by simp [cycleSum])
  have hp (x) (hx : x ∈ cone G) : 0 ≤ f x := by
    by_contra! hf
    let t := v / f x
    have ht : 0 ≤ t := div_nonneg_of_nonpos hv0.le hf.le
    have hmem : t • x ∈ cone G := by
      intro C
      simp only [cycleSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_nonneg ht (hx C)
    have he := hv _ hmem
    rw [map_smul, smul_eq_mul, show t * f x = v from div_mul_cancel₀ _ hf.ne] at he
    exact lt_irrefl _ he
  refine ⟨_, functional_flow f hp, fun i => ?_⟩
  rw [← functional_repr]
  exact (hu (c i) (subset_convexHull ℝ _ ⟨i,rfl⟩)).trans (huv.trans hv0)

variable [DecidableRel G] (S : Finset (Fin N)) (d : MatrixData N)

private theorem mix_cost {θ : TreeFamily G → ℝ} (hθ : UniqueWeights G θ)
    (e : Fin N × Fin N) :
    (∑ α, θ α * cost S d α e) =
    (cutIndicator S e.1 - cutIndicator S e.2) * ((∑ α, θ α * G_factor d α e.1) + d e) := by
  calc
    _ = (cutIndicator S e.1 - cutIndicator S e.2) *
        ((∑ α, θ α * G_factor d α e.1) + (∑ α, θ α) * d e) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by unfold cost; ring
    _ = _ := by rw [hθ.2.2, one_mul]

private theorem mix_of_mem (x : MatrixData N)
    (hx : x ∈ convexHull ℝ (Set.range fun α : {α // IsDominant G α} => cost S d α.val))
    (hc : x ∈ cone G) : ∃ θ ψ, MixedBinaryCutPotential G S d θ ψ := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s,w,hw,h1,he⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1] at he
  let θ (α : TreeFamily G) := if h : IsDominant G α then
    if ⟨α,h⟩ ∈ s then w ⟨α,h⟩ else 0 else 0
  have hs (f : TreeFamily G → ℝ) :
      (∑ α, θ α * f α) = ∑ α ∈ s, w α * f α.val := by
    calc
      _ = ∑ α ∈ Finset.univ.filter (IsDominant G), θ α * f α := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun α _ => by by_cases h : IsDominant G α <;> simp [θ,h]
      _ = ∑ α : {α // IsDominant G α}, θ α * f α.val := Finset.sum_subtype _ (by simp) _
      _ = _ := by
        have hf : Finset.univ.filter (fun α => α ∈ s) = s := by ext; simp
        rw [← hf, Finset.sum_filter]
        exact Finset.sum_congr rfl fun α _ => by simp [θ,α.property,ite_mul]
  have hθ : UniqueWeights G θ := by
    refine ⟨fun α => ?_, fun α hn => ?_, ?_⟩
    · unfold θ
      split_ifs with h h'
      · exact hw _ h'
      all_goals exact le_rfl
    · have hh : ¬ IsDominant G α := fun h => hn (isDominant_implies_unique h)
      simp [θ,hh]
    · simpa using (hs fun _ => 1).trans (by simpa using h1)
  obtain ⟨ψ,hψ⟩ := potential_iff.mpr hc
  refine ⟨θ,ψ,hθ,fun a b hab => (hψ a b hab).trans (le_of_eq ?_)⟩
  rw [← mix_cost S d hθ (a,b), hs]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun he (a,b)).symm

/-- The adversary can use any nonnegative balanced flow, including boundary points. -/
theorem mixed_iff_flow :
    (∃ θ ψ, MixedBinaryCutPotential G S d θ ψ) ↔
      ∀ q, Flow G q → ∃ α : TreeFamily G, IsDominant G α ∧ 0 ≤ energy S d q α := by
  constructor
  · rintro ⟨θ,ψ,hθ,hψ⟩ q hq
    have ht := hq.bound (c := fun e => ∑ α, θ α * cost S d α e)
      (ψ := ψ) (fun a b hab => by rw [mix_cost S d hθ]; exact hψ a b hab)
    have hm : 0 ≤ ∑ α, θ α * energy S d q α := by
      apply ht.trans
      simp only [energy, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact le_of_eq (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun e _ => by ring)
    by_contra! hn
    obtain ⟨α,hα⟩ : ∃ α, 0 < θ α := by
      by_contra! h
      have hle : (∑ α, θ α) ≤ 0 := Finset.sum_nonpos fun α _ => h α
      rw [hθ.2.2] at hle
      norm_num at hle
    have hd (β : TreeFamily G) (hb : 0 < θ β) : IsDominant G β :=
      (FixedWDAndSI1.all_N_si1 G β).mp (by
        by_contra h
        exact hb.ne' (hθ.2.1 β h))
    apply (not_lt_of_ge hm)
    apply Finset.sum_neg' _ ⟨α,Finset.mem_univ _,mul_neg_of_pos_of_neg hα (hn α (hd α hα))⟩
    intro β _
    rcases (hθ.1 β).eq_or_lt with he | hp
    · simp [← he]
    exact (mul_neg_of_pos_of_neg hp (hn β (hd β hp))).le
  · intro h
    by_contra hn
    obtain ⟨q,hq,hneg⟩ := separated (G := G)
      (fun α : {α // IsDominant G α} => cost S d α.val)
      (fun ⟨x,hx,hc⟩ => hn (mix_of_mem S d x hx hc))
    obtain ⟨α,hα,he⟩ := h q hq
    exact (not_lt_of_ge he) (hneg ⟨α,hα⟩)

end BipartiteGate2

theorem mixedBinaryCut_eq8 [DecidableRel G] (hConn : ∀ a b, ReflTransGen G a b)
    {S : Finset (Fin N)} {d : Fin N × Fin N → ℝ}
    {θ : TreeFamily G → ℝ} {ψ : Fin N → ℝ}
    (h : MixedBinaryCutPotential G S d θ ψ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b) :
    ∃ α : TreeFamily G, IsDominant G α ∧
      let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
      (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
        covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨α,hu,hb⟩ := (globalW_potential_implies_adjObs_bound G (cutIndicator S) d θ h.1 ψ h.2
    W (fun a b he => (hW a b he).le)).2
  exact ⟨α, (FixedWDAndSI1.all_N_si1 G α).mp hu,
    (eq8_div_iff_zeroSum_bound G W (treeSum_pos_of_connected G W hConn hW) d _
      (sum_adjObs_eq_zero G W (cutIndicator S)) α).mpr hb⟩

end
end FancherHorowitz
