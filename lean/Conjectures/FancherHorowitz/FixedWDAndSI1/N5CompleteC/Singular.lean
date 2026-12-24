import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Census

/-! Only rows indexed by tails can contribute an observable. On a
divergence-free subspace the sum of these rows vanishes. This gives
small, potential-independent rank certificates inside the support. -/

open Finset
namespace FancherHorowitz.FixedWDAndSI1.N5
noncomputable section

private def extend (s : Finset Edge) (x : ↥s → ℝ) (a b : V) :=
  if h : (a,b) ∈ s then x ⟨(a,b),h⟩ else 0

private def divRow (z : V → V → ℝ) (a : V) := (∑ b, z a b) - ∑ b, z b a


private def rowsOn (s : Finset Edge) (A B : Finset V) (v : V → ℝ) :
    (↥s → ℝ) →ₗ[ℝ] ((↥A → ℝ) × (↥B → ℝ)) where
  toFun x := (fun i => divRow (extend s x) i, fun i => flowObservable v (extend s x) i)
  map_add' x y := by
    have he (i j) : extend s (x + y) i j = extend s x i j + extend s y i j := by
      unfold extend
      split <;> simp
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, divRow,
      flowObservable, he, add_mul, sum_add_distrib]
    ring
  map_smul' c x := by
    have he (i j) : extend s (c • x) i j = c * extend s x i j := by
      unfold extend
      split <;> simp
    ext i <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, divRow, flowObservable, he, mul_assoc, ← mul_sum, ← mul_sub]

private theorem vanishes (f : V → ℝ) (r : V) (h : ∑ a, f a = 0)
    (he : ∀ i, i ≠ r → f i = 0) (i) : f i = 0 := by
  by_cases hi : i = r
  · rw [sum_eq_single r (fun a _ ha => he a ha) (by simp)] at h
    exact hi ▸ h
  exact he i hi

theorem rank_obstruction (s : Finset Edge) (A B : Finset V) (r : V)
    (hs : ∀ e ∈ s, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ∈ B)
    (hc : (A.erase r).card + (B.erase r).card < s.card)
    (v : V → ℝ) (p : V → V → ℝ) (hp : ∀ e ∈ s, 0 < p e.1 e.2) :
    ¬ IndependentFlowSupport v p := by
  intro hi
  let L := rowsOn s (A.erase r) (B.erase r) v
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    let z := extend s x
    have outside (a b) (h : (a,b) ∉ s) : z a b = 0 := by simp [z, extend, h]
    have hb (a) : divRow z a = 0 := by
      refine vanishes _ r ?_ (fun i hir => ?_) a
      · simp only [divRow, sum_sub_distrib, sub_eq_zero]
        exact sum_comm
      by_cases h : i ∈ A
      · exact congrFun (congrArg Prod.fst hx) ⟨i,mem_erase.mpr ⟨hir,h⟩⟩
      unfold divRow
      rw [sum_eq_zero (fun j _ => outside i j (fun hj => h (hs _ hj).1)),
        sum_eq_zero (fun j _ => outside j i (fun hj => h (hs _ hj).2.1)), sub_self]
    have hu (a) : flowObservable v z a = 0 := by
      refine vanishes _ r ?_ (fun i hir => ?_) a
      · simp only [flowObservable, mul_sub, sum_sub_distrib, sub_eq_zero]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, sub_eq_zero.mp (hb i)]
      by_cases h : i ∈ B
      · exact congrFun (congrArg Prod.snd hx) ⟨i,mem_erase.mpr ⟨hir,h⟩⟩
      exact sum_eq_zero fun j _ => by rw [outside i j (fun hj => h (hs _ hj).2.2), zero_mul]
    have hz := hi z (fun i j hij => outside i j (fun hj =>
      hij (mem_filter.mpr ⟨mem_univ _,hp _ hj⟩))) (fun a => sub_eq_zero.mp (hb a)) hu
    funext e
    simpa [z, extend, e.property] using congrFun (congrFun hz e.val.1) e.val.2
  have hle := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_coe] at hle
  exact hc.not_ge hle

end
end FancherHorowitz.FixedWDAndSI1.N5
