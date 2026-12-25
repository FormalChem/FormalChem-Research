module

public import FormalChemResearch.CoupledCluster.SD.WitnessMatrix

@[expose] public section


noncomputable section
open MvPolynomial Matrix

namespace FormalChemResearch.CCSD.Four

abbrev Pt (K : Type) := (i : Var 4 4) → K
abbrev Delta (K : Type) [Field K] := Derivation K (Poly K 4 4) (MvPolynomial (Var 4 4) K)

variable {K : Type} [Field K]

def jacobian (x : Pt K) : Matrix (EqIndex 4 4) (Var 4 4) K :=
  Matrix.of fun i j => eval x (pderiv j (ccsdEquations K 4 4 i))

def df (x : Pt K) (δ : Delta K) (p : Poly K 4 4) := (eval x) (δ p)

theorem df_add (x : Pt K) (δ : Delta K) (p q : Poly K 4 4) :
    df x δ (p + q) = df x δ p + df x δ q := by simp [df]
theorem df_sub (x : Pt K) (δ : Delta K) (p q : Poly K 4 4) :
    df x δ (p - q) = df x δ p - df x δ q := by simp [df]
theorem df_C_mul (x : Pt K) (δ : Delta K) (c : K) (p : Poly K 4 4) :
    df x δ (C c * p) = c * df x δ p := by
  have hc : δ (C c) = 0 := δ.map_algebraMap c
  simp [df, Derivation.leibniz, hc]

theorem df_wedge {k p q : ℕ} (x : Pt K) (δ : Delta K) (hk : k = p+q)
    (U : Exc 4 4 p → Poly K 4 4) (V : Exc 4 4 q → Poly K 4 4) (z : Exc 4 4 k) :
    df x δ (wedge hk U V z) =
      wedge hk (df x δ ∘ U) (eval x ∘ V) z + wedge hk (eval x ∘ U) (df x δ ∘ V) z := by
  unfold df wedge
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split
  · have hc (n : ℕ) : δ ((-1 : Poly K 4 4)^n) = 0 := by
      simpa only [map_pow,map_neg,map_one] using (show δ (C ((-1:K)^n)) = 0 from δ.map_algebraMap _)
    simp only [Derivation.leibniz,hc,smul_eq_mul,map_add,map_mul,map_zero,map_pow,map_neg,
      map_one,Function.comp_apply]
    ring
  · simp

theorem exists_vector {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → K) (δ : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) :
    ∃ v : ι → K, ∀ p, eval x (δ p) = ∑ i, eval x (pderiv i p) * v i := by
  classical
  have ev (r : ι → Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) (p : MvPolynomial ι K) :
      (∑ i, r i) p = ∑ i, r i p := by
    change FunLike.coeAddMonoidHom (Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) (MvPolynomial ι K) (MvPolynomial ι K) (∑ i, r i) p = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have he : δ = ∑ i : ι, δ (X i) • pderiv i := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [ev]
    simp [pderiv_X, Pi.single_apply]
  refine ⟨fun i => eval x (δ (X i)), fun p => ?_⟩
  conv_lhs => rw [he,ev,map_sum]
  simp [mul_comm]

theorem quad_unique (z : Exc 4 4 4) : z = top4 :=
  Prod.ext (Subtype.ext (Finset.eq_univ_of_card _ (by rw [z.1.property,Fintype.card_fin])))
    (Subtype.ext (Finset.eq_univ_of_card _ (by rw [z.2.property,Fintype.card_fin])))

theorem by_degree (P : (k : ℕ) → Exc 4 4 k → Prop)
    (h₃ : ∀ z, P 3 z) (h₄ : P 4 top4) (i : EqIndex 4 4) : P i.1 i.2 := by
  obtain ⟨⟨k,hk⟩,z⟩ := i
  rw [Finset.mem_Icc] at hk
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · exact h₃ z
  · rw [quad_unique z]; exact h₄

theorem mem44 (x : Pt K) (h₃ : ∀ z, eval x (exterior K 4 4 3 z) = 0)
    (h₄ : eval x (exterior K 4 4 4 top4) = 0) : x ∈ ccsdZeroLocus K 4 4 := by
  rw [mem_ccsdZeroLocus]
  intro i
  have h := by_degree (fun k z => eval x (exterior K 4 4 k z) = 0) h₃ h₄ i
  rw [ccsdEquations,map_mul,h,mul_zero]

theorem jacobian_full (x : Pt K)
    (h₃ : ∀ y : T → K, ∃ δ : Delta K, ∀ z, df x δ (exterior K 4 4 3 z) = y z)
    (h₄ : ∃ δ : Delta K, (∀ z, df x δ (exterior K 4 4 3 z) = 0) ∧
      df x δ (exterior K 4 4 4 top4) ≠ 0) : (jacobian x).rank = 17 := by
  have hs (y : T → K) (q : K) : ∃ δ : Delta K,
      (∀ z, df x δ (exterior K 4 4 3 z) = y z) ∧ df x δ (exterior K 4 4 4 top4) = q := by
    obtain ⟨δ,hδ⟩ := h₃ y
    obtain ⟨u,hu,hq⟩ := h₄
    let c := (q - df x δ (exterior K 4 4 4 top4)) / df x u (exterior K 4 4 4 top4)
    have hd (p : Poly K 4 4) : df x (δ + (C c : Poly K 4 4) • u) p = df x δ p + c * df x u p := by
      simp [df]
    refine ⟨δ + (C c : Poly K 4 4) • u, fun z => ?_, ?_⟩
    · rw [hd,hδ,hu,mul_zero,add_zero]
    · rw [hd,show c = _ from rfl,div_mul_cancel₀ _ hq,add_sub_cancel]
  suffices Function.Surjective (jacobian x).mulVec by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp this,card_eqIndex]; decide
  intro g
  let y (z : T) := ((-1:K)^phase z)⁻¹ * g ⟨⟨3,by decide⟩,z⟩
  let q := ((-1:K)^phase top4)⁻¹ * g ⟨⟨4,by decide⟩,top4⟩
  obtain ⟨δ,hδ,hq⟩ := hs y q
  obtain ⟨v,hv⟩ := exists_vector x δ
  refine ⟨v,?_⟩
  funext i
  change (∑ j, eval x (pderiv j (ccsdEquations K 4 4 i)) * v j) = _
  rw [← hv]
  change df x δ (ccsdEquations K 4 4 i) = _
  rw [ccsdEquations,df_C_mul]
  obtain ⟨⟨k,hk⟩,z⟩ := i
  rw [Finset.mem_Icc] at hk
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · change (-1:K)^phase z * df x δ (exterior K 4 4 3 z) = _
    rw [hδ,show y z = _ from rfl,mul_inv_cancel_left₀ (by simp)]
  · rw [quad_unique z]
    change (-1:K)^phase top4 * df x δ (exterior K 4 4 4 top4) = _
    rw [hq,show q = _ from rfl,mul_inv_cancel_left₀ (by simp)]

end FormalChemResearch.CCSD.Four
