module

public import FormalChemResearch.CoupledCluster.Boundary.Geometry

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial Matrix
open CCSD (krullDim)

theorem mem_ccdZeroLocus_iff {d v : ℕ} (x : Point (d.choose 2 * v.choose 2)) :
    x ∈ ccdZeroLocus d v ↔ ∀ q, eval (x ∘ excIndexEquiv d v) (ccdQuad ℂ d v q) = 0 := by
  rw [ccdZeroLocus, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, ccdPoly, aeval_eq_eval, eval_rename]

abbrev Row := QuadExc 5 6
abbrev Col := DoubleExc 5 6
def atPoint (t : Col → ℂ) : Point 150 := t ∘ (excIndexEquiv 5 6).symm
def relations (t : Col → ℂ) : Matrix (Fin 5) Row ℂ :=
  Matrix.of fun i q => eval t (syzCoeff ℂ 6 i (RelEmbedding.refl _) q)

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
theorem local_lower {k : ℕ} (hk : k ≤ 5) (t : Col → ℂ)
    (ht : ∀ q : QuadExc 5 6, MvPolynomial.eval t (ccdQuad ℂ 5 6 q) = 0)
    (rows : Fin k → Fin 5) (d : Fin k → QuadExc 5 6)
    (hd : ((relations t).submatrix rows d).det ≠ 0) :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      atPoint t ∈ zeroLocus ℂ P ∧ 75 + k ≤ krullDim (zeroLocus ℂ P) := by
  classical
  have hinj_d : Function.Injective d := by
    intro a b hab
    by_contra hne
    exact hd (Matrix.det_zero_of_column_eq hne (fun _ => by simp [hab]))
  have hcard_compl : Fintype.card {q : QuadExc 5 6 // q ∉ Set.range d} = 75 - k := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range d))
    rw [Fintype.card_sum, card_quadExc] at h1
    change Fintype.card {q // q ∈ Set.range d} + Fintype.card {q // q ∉ Set.range d} = 75 at h1
    have h2 : Fintype.card {q // q ∈ Set.range d} = k :=
      (Fintype.card_congr (Equiv.ofInjective d hinj_d)).symm.trans (Fintype.card_fin k)
    omega
  let eCompl : Fin (75 - k) ≃ {q : QuadExc 5 6 // q ∉ Set.range d} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let kept : Fin (75 - k) → QuadExc 5 6 := fun i => (eCompl i).val
  have hbij : Function.Bijective (Sum.elim kept d) := by
    let e1 : Fin (75 - k) ⊕ Fin k ≃ {q // q ∉ Set.range d} ⊕ {q // q ∈ Set.range d} :=
      Equiv.sumCongr eCompl (Equiv.ofInjective d hinj_d)
    let e2 := e1.trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range d)))
    convert e2.bijective using 1
    funext x
    cases x <;> rfl
  let ePart : Fin (75 - k) ⊕ Fin k ≃ QuadExc 5 6 := Equiv.ofBijective (Sum.elim kept d) hbij
  let D_poly : Matrix (Fin k) (Fin k) (Poly (Nat.choose 5 2 * Nat.choose 6 2)) :=
    Matrix.of fun i j => MvPolynomial.rename (excIndexEquiv 5 6)
      (syzCoeff ℂ 6 (rows i) (RelEmbedding.refl _) (d j))
  let g : Poly (Nat.choose 5 2 * Nat.choose 6 2) := D_poly.det
  let x₀ : Point (Nat.choose 5 2 * Nat.choose 6 2) := atPoint t
  have hx₀_comp : x₀ ∘ excIndexEquiv 5 6 = t := by
    funext e
    exact congrArg t ((excIndexEquiv 5 6).symm_apply_apply e)
  have hEvalSyz (x : Point (Nat.choose 5 2 * Nat.choose 6 2)) (i j : Fin k) :
      aeval x (D_poly i j) =
        eval (x ∘ excIndexEquiv 5 6) (syzCoeff ℂ 6 (rows i) (RelEmbedding.refl _) (d j)) := by
    simp [D_poly, aeval_eq_eval, eval_rename]
  have hg₀ : aeval x₀ g ≠ 0 := by
    rw [show g = D_poly.det from rfl, (aeval x₀).map_det]
    have he : (aeval x₀).mapMatrix D_poly = (relations t).submatrix rows d := by
      ext i j
      change aeval x₀ (D_poly i j) = _
      erw [hEvalSyz, hx₀_comp]
      rfl
    rwa [he]
  have hx₀ : ∀ i : Fin (75 - k), aeval x₀ (ccdPoly 5 6 (kept i)) = 0 := by
    intro i
    rw [aeval_eq_eval, ccdPoly, eval_rename, hx₀_comp, ht]
  have hsub : ∀ x : Point (Nat.choose 5 2 * Nat.choose 6 2),
      (∀ i : Fin (75 - k), aeval x (ccdPoly 5 6 (kept i)) = 0) →
      aeval x g ≠ 0 → x ∈ ccdZeroLocus 5 6 := by
    intro x hxk hxg
    rw [mem_ccdZeroLocus_iff]
    let M_x : Matrix (Fin k) (Fin k) ℂ := (aeval x).mapMatrix D_poly
    have hdet_x : M_x.det ≠ 0 := by
      rwa [show M_x.det = aeval x g from ((aeval x).map_det D_poly).symm]
    let v_om : Fin k → ℂ := fun j => MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (ccdQuad ℂ 5 6 (d j))
    have hmul : M_x *ᵥ v_om = 0 := by
      funext i
      have hsyz := congrArg (MvPolynomial.eval (x ∘ excIndexEquiv 5 6))
        (d5_exterior_contraction_syzygy ℂ 6 (rows i) (RelEmbedding.refl _))
      rw [← ePart.sum_comp, Fintype.sum_sum_type, map_add, map_sum, map_sum, map_zero] at hsyz
      have hleft : ∑ a : Fin (75 - k), MvPolynomial.eval (x ∘ excIndexEquiv 5 6)
          (syzCoeff ℂ 6 (rows i) (RelEmbedding.refl _) (ePart (Sum.inl a)) *
            ccdQuad ℂ 5 6 (ePart (Sum.inl a))) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        rw [map_mul]
        have ha : MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (ccdQuad ℂ 5 6 (kept a)) = 0 := by
          simpa [ccdPoly, aeval_eq_eval, eval_rename] using hxk a
        change _ * MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (ccdQuad ℂ 5 6 (kept a)) = 0
        rw [ha, mul_zero]
      rw [hleft, zero_add] at hsyz
      change ∑ j : Fin k, M_x i j * v_om j = 0
      rw [← hsyz]
      apply Finset.sum_congr rfl
      intro j _
      change aeval x (D_poly i j) * v_om j = _
      erw [hEvalSyz, map_mul]
      rfl
    have hv0 : v_om = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hdet_x (hmul.trans (Matrix.mulVec_zero _).symm)
    intro q
    obtain ⟨u, rfl⟩ := ePart.surjective q
    cases u with
    | inl i => simpa [ePart, ccdPoly, aeval_eq_eval, eval_rename] using hxk i
    | inr j => exact congrFun hv0 j
  have hres := exists_component_dim_ge_of_rabinowitsch (ccdZeroLocus 5 6) x₀
    (fun i => ccdPoly 5 6 (kept i)) g hx₀ hg₀ hsub
  obtain ⟨P, hP, hxP, hdim⟩ := hres
  refine ⟨P, hP, hxP, ?_⟩
  have harith : 75 + k ≤ Nat.choose 5 2 * Nat.choose 6 2 - (75 - k) := by
    change 75 + k ≤ 150 - (75 - k)
    omega
  exact harith.trans hdim

def jac (x : Point 150) : Matrix Row (Fin 150) ℂ :=
  Matrix.of fun q j => aeval x (pderiv j (ccdPoly 5 6 q))

theorem local_upper (x : Point 150) (P : Ideal (Poly 150)) [P.IsPrime]
    (hp : vanishingIdeal ℂ (ccdZeroLocus 5 6) ≤ P) (hx : x ∈ zeroLocus ℂ P) :
    krullDim (zeroLocus ℂ P) + (jac x).rank ≤ 150 := by
  have ht := krullDim_le_zariski_tangent_dim P x hx
  have hs : zariskiTangent P x ≤ (jac x).mulVecLin.ker := by
    intro w hw
    rw [LinearMap.mem_ker]
    funext q
    have hm : ccdPoly 5 6 q ∈ P := by
      apply hp
      intro y hy
      exact hy _ (Ideal.subset_span ⟨q,rfl⟩)
    have h := hw _ hm
    change ∑ j : Fin 150, jac x q j * w j = 0
    simpa only [linearPartAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, jac, Matrix.of_apply] using h
  have hle := ht.trans (Submodule.finrank_mono hs)
  have he := (jac x).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at he
  rw [add_comm]
  exact (Nat.add_le_add_left hle _).trans he.le

end FormalChemResearch.CoupledCluster.Ordered
