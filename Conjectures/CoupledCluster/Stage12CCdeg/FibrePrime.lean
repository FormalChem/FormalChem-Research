import Conjectures.CoupledCluster.Stage11CCSD.Complete

/-! A level set of a symmetric bilinear form of rank at least three is irreducible.
The argument includes the cone and allows a nontrivial radical. -/

noncomputable section
open MvPolynomial Module

namespace W4_CoupledCluster.Stage12CCdeg

variable {K ι V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem affine_form (p : MvPolynomial ι K) (hp : p.totalDegree ≤ 1) :
    ∃ f : (ι → K) →ₗ[K] K, ∀ x, eval x p = f x + eval 0 p := by
  classical
  have hm (m : ι →₀ ℕ) (h : m ∈ p.support) :
      ∃ f : (ι → K) →ₗ[K] K, ∀ x,
        (∏ i ∈ m.support, x i ^ m i) = f x + ∏ i ∈ m.support, (0:K) ^ m i := by
    have hd : Finsupp.degree m ≤ 1 := (le_totalDegree h).trans hp
    by_cases h0 : m = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    obtain ⟨d,he⟩ := exists_add_of_le hle
    rw [he, map_add, Finsupp.degree_single] at hd
    have hz := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [he,hz,add_zero]
    exact ⟨LinearMap.proj i,by simp⟩
  choose! f hf using hm
  refine ⟨∑ m ∈ p.support, p.coeff m • f m, ?_⟩
  intro x
  rw [eval_eq, eval_eq, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m h
  rw [hf m h x, mul_add]
  rfl

variable [Module.Finite K V] [Fintype ι]

def quadLevel (H : V →ₗ[K] Dual K V) (b : Basis ι K V) (c : K) : MvPolynomial ι K :=
  (∑ i, ∑ j, C (H (b i) (b j)) * (X i * X j)) - C c

omit [Module.Finite K V] in
theorem quadLevel_eval (H : V →ₗ[K] Dual K V) (b : Basis ι K V) (c : K) (x : ι → K) :
    eval x (quadLevel H b c) = H (b.equivFun.symm x) (b.equivFun.symm x) - c := by
  simp only [quadLevel, map_sub, eval_C, map_sum, map_mul, eval_X,
    Basis.equivFun_symm_apply, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

variable [CharZero K]

private theorem no_affine_product (H : V →ₗ[K] Dual K V) (symm : ∀ u v, H u v = H v u)
    (hr : 3 ≤ finrank K H.range) (f g : Dual K V) (a b c : K)
    (he : ∀ x, H x x - c = (f x + a) * (g x + b)) : False := by
  have hker : (f.prod g).ker ≤ H.ker := by
    intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    have hf : f x = 0 := congrArg Prod.fst hx'
    have hg : g x = 0 := congrArg Prod.snd hx'
    apply LinearMap.mem_ker.mpr
    ext y
    have e := he (x+y)
    simp only [map_add, LinearMap.add_apply, hf, hg, zero_add, symm y x] at e
    have h0 := he 0
    simp only [map_zero, zero_add] at h0
    have ex := he x
    rw [hf,hg,zero_add,zero_add] at ex
    change H x y = 0
    linear_combination (e - he y - ex + h0) / 2
  have h₁ := Submodule.finrank_mono hker
  have h₂ := H.finrank_range_add_finrank_ker
  have h₃ := (f.prod g).finrank_range_add_finrank_ker
  have h₄ := (f.prod g).range.finrank_le
  rw [finrank_prod, finrank_self] at h₄
  omega

theorem quadLevel_irreducible (H : V →ₗ[K] Dual K V) (symm : ∀ u v, H u v = H v u)
    (hr : 3 ≤ finrank K H.range) (b : Basis ι K V) (c : K) :
    Irreducible (quadLevel H b c) := by
  let q := quadLevel H b c
  have hnc (k : K) (he : q = C k) : False := by
    apply no_affine_product H symm hr 0 0 k 1 c
    intro x
    have h := quadLevel_eval H b c (b.equivFun x)
    rw [b.equivFun.symm_apply_apply, show quadLevel H b c = C k from he, eval_C] at h
    simp [h]
  have hn : q ≠ 0 := fun h => hnc 0 (by rw [h,map_zero])
  have hd : q.totalDegree ≤ 2 := by
    refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ =>
      totalDegree_finsetSum_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_mul _ _).trans (by simp)
  constructor
  · intro h
    exact hnc _ (totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp h).2)
  intro p r he
  have hpr : p ≠ 0 ∧ r ≠ 0 := mul_ne_zero_iff.mp (he ▸ hn)
  have unit (p : MvPolynomial ι K) (hp : p ≠ 0) (hd : p.totalDegree = 0) : IsUnit p := by
    have he := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [he] at hp ⊢
    exact (isUnit_iff_ne_zero.mpr (show p.coeff 0 ≠ 0 from fun h => hp (by rw [h,map_zero]))).map C
  by_cases hp : p.totalDegree = 0
  · exact Or.inl (unit _ hpr.1 hp)
  by_cases hr' : r.totalDegree = 0
  · exact Or.inr (unit _ hpr.2 hr')
  rw [show q = p * r from he, totalDegree_mul_of_isDomain hpr.1 hpr.2] at hd
  obtain ⟨f,hf⟩ := affine_form p (by omega)
  obtain ⟨g,hg⟩ := affine_form r (by omega)
  exfalso
  apply no_affine_product H symm hr (f.comp b.equivFun.toLinearMap) (g.comp b.equivFun.toLinearMap)
    (eval 0 p) (eval 0 r) c
  intro x
  have e := quadLevel_eval H b c (b.equivFun x)
  rw [b.equivFun.symm_apply_apply,he,map_mul,hf,hg] at e
  exact e.symm

end W4_CoupledCluster.Stage12CCdeg
