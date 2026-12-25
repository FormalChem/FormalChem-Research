import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive

/-! Local constraints on every subset of an independent flow support.
A divergence equation and a tail observable equation can both be removed
even when the set of tails is smaller than the set of endpoints. -/

open Finset Relation
namespace FancherHorowitz.AllNConjectureC
open FixedWDAndSI1
noncomputable section

variable {N : ℕ} {v : Fin N → ℝ} {q : Fin N → Fin N → ℝ}

private def extend (s : Finset (Fin N × Fin N)) (p : ↥s → ℝ) (i j : Fin N) :=
  if h : (i,j) ∈ s then p ⟨(i,j),h⟩ else 0

private def divAt (z : Fin N → Fin N → ℝ) (i : Fin N) :=
  (∑ j, z i j) - ∑ j, z j i

private def constraints (s : Finset (Fin N × Fin N)) (v : Fin N → ℝ)
    (A B : Finset (Fin N)) : (↥s → ℝ) →ₗ[ℝ] (↥A → ℝ) × (↥B → ℝ) where
  toFun p := (fun i => divAt (extend s p) i, fun i => flowObservable v (extend s p) i)
  map_add' p r := by
    have add (i j) : extend s (p + r) i j = extend s p i j + extend s r i j := by
      unfold extend; split <;> simp
    ext i <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, divAt, flowObservable,
      add,add_mul,sum_add_distrib]
    ring
  map_smul' c p := by
    have sm (i j) : extend s (c • p) i j = c * extend s p i j := by
      unfold extend; split <;> simp
    ext i <;> simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul,divAt,flowObservable,sm,mul_assoc,← mul_sum,← mul_sub]

private theorem complete (r : Fin N) (f : Fin N → ℝ) (hs : ∑ i, f i = 0)
    (hn : ∀ i, i ≠ r → f i = 0) : ∀ i, f i = 0 := by
  intro i
  by_cases hi : i = r
  · rw [← add_sum_erase _ _ (mem_univ r),sum_eq_zero (fun j hj =>
      hn j (mem_erase.mp hj).1),add_zero] at hs
    exact hi.symm ▸ hs
  exact hn i hi

/-- If the arcs in s have tails in B and both endpoints in A then
their number is at most |A| + |B| - 2. Both sets may be proper. -/
theorem local_support_bound (hi : IndependentFlowSupport v q)
    (s : Finset (Fin N × Fin N)) (hs : s ⊆ flowSupport q)
    (A B : Finset (Fin N)) (ha : A.Nonempty) (hb : B.Nonempty)
    (he : ∀ e ∈ s, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ∈ B) :
    s.card + 2 ≤ A.card + B.card := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let L := constraints s v (A.erase a) (B.erase b)
  have inj : Function.Injective L := by
    intro x y h
    have hk : L (x-y) = 0 := by rw [map_sub,h,sub_self]
    let z := extend s (x-y)
    have off (u w) (hn : (u,w) ∉ s) : z u w = 0 := by simp [z,extend,hn]
    have div : ∀ i, divAt z i = 0 := by
      apply complete a
      · simp only [divAt,sum_sub_distrib,sub_eq_zero]
        exact sum_comm
      intro i hi
      by_cases hm : i ∈ A
      · exact congrFun (congrArg Prod.fst hk) ⟨i,mem_erase.mpr ⟨hi,hm⟩⟩
      rw [divAt,sum_eq_zero (fun j _ => off i j fun hj => hm (he _ hj).1),
        sum_eq_zero (fun j _ => off j i fun hj => hm (he _ hj).2.1),sub_self]
    have bal (i) : (∑ j, z i j) = ∑ j, z j i := sub_eq_zero.mp (div i)
    have obs : ∀ i, flowObservable v z i = 0 := by
      apply complete b
      · simp only [flowObservable,mul_sub,sum_sub_distrib,sub_eq_zero]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [← sum_mul,← sum_mul,bal i]
      intro i hi
      by_cases hm : i ∈ B
      · exact congrFun (congrArg Prod.snd hk) ⟨i,mem_erase.mpr ⟨hi,hm⟩⟩
      exact sum_eq_zero fun j _ => by rw [off i j (fun hj => hm (he _ hj).2.2),zero_mul]
    have hz := hi z (fun i j ht => off i j (mt (@hs (i,j)) ht)) bal obs
    apply sub_eq_zero.mp
    funext e
    simpa [z,extend,e.property] using congrFun (congrFun hz e.val.1) e.val.2
  have hdim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,card_erase_of_mem ha,
    card_erase_of_mem hb] at hdim
  have ha' := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
  have hb' := card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
  omega

def LocallySparse (q : Fin N → Fin N → ℝ) : Prop :=
  ∀ B : Finset (Fin N), B.Nonempty →
    let s := (flowSupport q).filter (fun e => e.1 ∈ B)
    s.card + 2 ≤ (B ∪ s.image Prod.snd).card + B.card

theorem locally_sparse_of_independent (hi : IndependentFlowSupport v q) : LocallySparse q := by
  intro B hb s
  exact local_support_bound hi s (filter_subset _ _) _ B (hb.mono subset_union_left) hb
    fun e he => ⟨mem_union_left _ (mem_filter.mp he).2,
      mem_union_right _ (mem_image_of_mem _ he),(mem_filter.mp he).2⟩

theorem no_positive_loop (hi : IndependentFlowSupport v q) (a) : ¬ 0 < q a a := by
  intro h
  have hsub : {(a,a)} ⊆ flowSupport q := singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hle := local_support_bound hi _ hsub {a} {a} (singleton_nonempty _) (singleton_nonempty _)
    (by simp)
  simp at hle

/-- A local sparsity reduction, including hosts with loops. Only the positive
support, which is necessarily loopless, needs to have a K4 minor. -/
theorem exists_locally_sparse_strong_counterexample
    {G : Fin N → Fin N → Prop} [DecidableRel G] (hN : 2 ≤ N)
    (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin N → Fin N → ℝ) (hW : ∀ i j, G i j → 0 < W i j)
    (d : Fin N × Fin N → ℝ) (hf : ¬ ConjectureC G W d) :
    ∃ p : Fin N → Fin N → ℝ, Circulation G p ∧ LocallySparse p ∧
      (flowSupport p).card ≤ 2 * N - 2 ∧ (∀ a, ¬ 0 < p a a) ∧
      (∀ i j, ReflTransGen (fun a b => 0 < p a b) i j) ∧
      HasK4Minor (underlyingUndir (fun i j => 0 < p i j)) ∧
      (∃ u, IndependentFlowSupport u p ∧ ∀ α : TreeFamily G, IsUniquelyConstructable G α →
        circulationEnergy p u d α < 0) ∧ ¬ ConjectureC (fun a b => 0 < p a b) p d := by
  obtain ⟨p,hp,hn,hs,⟨u,hi,hl⟩,hneg⟩ :=
    exists_sparse_strong_counterexample hN hc W hW d hf
  have hloop := no_positive_loop hi
  refine ⟨p,hp,locally_sparse_of_independent hi,hn,hloop,hs,?_,⟨u,hi,hl⟩,hneg⟩
  by_contra hm
  exact hneg ((conjectures_noK4Minor (G := fun i j => 0 < p i j)
    hloop hs hm p (fun _ _ he => he)).2.2 d)

end
end FancherHorowitz.AllNConjectureC
