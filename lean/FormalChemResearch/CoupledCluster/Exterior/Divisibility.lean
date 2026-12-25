module

public import FormalChemResearch.CoupledCluster.Exterior.Reflections

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Reflection
open Cartan Chart Certificates Reduction Orbit Invariants FormalChemResearch.CoupledCluster.Exterior.Quotient
noncomputable section
/-! ## Section 2: Direct Jacobian-divisibility + Cramer + Euler proof of R^G = ℂ[q_0..q_6] -/

def actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) : Ordered.Poly 7 →ₐ[ℂ] Ordered.Poly 7 :=
  aeval fun i => ∑ j, C (A i j) * X j

theorem actPoly_eval (A : Matrix (Fin 7) (Fin 7) ℂ) (c : Fin 7 → ℂ) (f : Ordered.Poly 7) :
    aeval c (actPoly A f) = aeval (A *ᵥ c) f := by
  rw [actPoly, eval_comp]
  rw [show polyMap (fun i => ∑ j, C (A i j) * X j) c = A *ᵥ c from by
    funext i
    simp [polyMap, Matrix.mulVec, dotProduct]]

theorem actPoly_mul (A B : Matrix (Fin 7) (Fin 7) ℂ) (f : Ordered.Poly 7) :
    actPoly (A * B) f = actPoly B (actPoly A f) := by
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, actPoly_eval, Matrix.mulVec_mulVec]

theorem actPoly_one (f : Ordered.Poly 7) : actPoly 1 f = f := by
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, actPoly_eval, Matrix.one_mulVec]

def IsGInvariant (f : Ordered.Poly 7) : Prop :=
  ∀ k : Fin 63, actPoly (reflMat k) f = f

theorem weight_one_eq_sum (s : Fin 7 →₀ ℕ) :
    Finsupp.weight 1 s = s.sum fun _ k => k := by
  simp [Finsupp.weight_apply]

theorem homogeneousComponent_of_isHomogeneous {f : Ordered.Poly 7} {m n : ℕ}
    (hf : f.IsHomogeneous m) :
    homogeneousComponent n f = if n = m then f else 0 := by
  ext d
  rw [coeff_homogeneousComponent]
  have hdw : d.degree = Finsupp.weight 1 d := by
    rw [Finsupp.degree, weight_one_eq_sum]
    rfl
  by_cases hnm : n = m
  · subst hnm
    simp only [ite_true]
    by_cases hcoeff : f.coeff d = 0
    · simp [hcoeff]
    · have hdeg : d.degree = n := hdw.trans (hf hcoeff)
      simp [hdeg]
  · simp only [hnm, ite_false]
    change (if d.degree = n then f.coeff d else 0) = 0
    by_cases hdeg : d.degree = n
    · rw [ite_eq_left hdeg]
      by_contra hne
      have hm : d.degree = m := hdw.trans (hf hne)
      exact hnm (hdeg.symm.trans hm)
    · rw [ite_eq_right hdeg]

theorem actPoly_isHomogeneous (A : Matrix (Fin 7) (Fin 7) ℂ) {f : Ordered.Poly 7} {d : ℕ}
    (hf : f.IsHomogeneous d) : (actPoly A f).IsHomogeneous d := by
  have hlin (i : Fin 7) : (∑ j : Fin 7, C (A i j) * X j : Ordered.Poly 7).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    simpa only [zero_add] using (isHomogeneous_C (Fin 7) (A i j)).mul (isHomogeneous_X ℂ j)
  rw [actPoly, aeval_eq_eval₂Hom]
  have hsum : f = ∑ s ∈ f.support, monomial s (f.coeff s) := f.as_sum
  rw [hsum, map_sum]
  apply IsHomogeneous.sum
  intro s hs
  rw [eval₂Hom_monomial]
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have h1 := hf (mem_support_iff.mp hs)
    rw [weight_one_eq_sum] at h1
    exact h1
  have hprod : (∏ i ∈ s.support, (∑ j : Fin 7, C (A i j) * X j : Ordered.Poly 7) ^ s i).IsHomogeneous
      (∑ i ∈ s.support, s i) :=
    IsHomogeneous.prod s.support
      (fun i => (∑ j : Fin 7, C (A i j) * X j : Ordered.Poly 7) ^ s i) (fun i => s i)
      (fun i _ => by simpa only [one_mul] using (hlin i).pow (s i))
  rw [hdeg] at hprod
  change IsHomogeneous (C (f.coeff s) * s.prod fun i k => (∑ j, C (A i j) * X j) ^ k) d
  simpa only [Finsupp.prod, zero_add] using (isHomogeneous_C (Fin 7) (f.coeff s)).mul hprod

theorem homogeneousComponent_actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) (d : ℕ) (f : Ordered.Poly 7) :
    homogeneousComponent d (actPoly A f) = actPoly A (homogeneousComponent d f) := by
  have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f :=
    (sum_homogeneousComponent f).symm
  conv_lhs => rw [hsum, map_sum, map_sum]
  by_cases hd : d < f.totalDegree + 1
  · rw [Finset.sum_eq_single d]
    · simpa using homogeneousComponent_of_isHomogeneous (n := d)
        (actPoly_isHomogeneous A (homogeneousComponent_isHomogeneous d f))
    · intro i _ hid
      simpa [Ne.symm hid] using homogeneousComponent_of_isHomogeneous (n := d)
        (actPoly_isHomogeneous A (homogeneousComponent_isHomogeneous i f))
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hd))
  · have hz : homogeneousComponent d f = 0 := homogeneousComponent_eq_zero d f (by omega)
    rw [hz, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hid : d ≠ i := by have := Finset.mem_range.mp hi; omega
    simpa [hid] using homogeneousComponent_of_isHomogeneous (n := d)
      (actPoly_isHomogeneous A (homogeneousComponent_isHomogeneous i f))

theorem isGInvariant_homogeneousComponent (f : Ordered.Poly 7) (hf : IsGInvariant f) (d : ℕ) :
    IsGInvariant (homogeneousComponent d f) := by
  intro k
  rw [← homogeneousComponent_actPoly, hf k]

theorem pderiv_actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) (j : Fin 7) (f : Ordered.Poly 7) :
    pderiv j (actPoly A f) = ∑ m, actPoly A (pderiv m f) * C (A m j) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [actPoly]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : pderiv j (actPoly A (X i)) = C (A i j) := by
      simp [actPoly, pderiv_X, Pi.single_apply]
    rw [map_mul, pderiv_mul, hp, hX]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ m, actPoly A (pderiv m p) * C (A m j)) * actPoly A (X i) =
        ∑ m, actPoly A (pderiv m p) * actPoly A (X i) * C (A m j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h2 : actPoly A p * C (A i j) =
        ∑ m, actPoly A p * actPoly A (pderiv m (X i)) * C (A m j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm
        rw [pderiv_X_of_ne hm.symm, map_zero, mul_zero, zero_mul]
      · simp
    rw [h1, h2, add_comm]

def jacMat (h : Fin 7 → Ordered.Poly 7) : Matrix (Fin 7) (Fin 7) (Ordered.Poly 7) :=
  Matrix.of fun i j => pderiv j (h i)

theorem jacMat_actPoly (A : Matrix (Fin 7) (Fin 7) ℂ) (h : Fin 7 → Ordered.Poly 7) :
    (jacMat (fun i => actPoly A (h i))).det = actPoly A (jacMat h).det * C A.det := by
  have hM : jacMat (fun i => actPoly A (h i)) =
      (jacMat h).map (actPoly A) * A.map C := by
    ext i j
    simp only [jacMat, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, pderiv_actPoly]
  rw [hM, Matrix.det_mul]
  congr 1
  · exact ((actPoly A).map_det (jacMat h)).symm
  · exact (C.map_det A).symm

theorem jacMat_det_anti_invariant (h : Fin 7 → Ordered.Poly 7) (hh : ∀ i, IsGInvariant (h i))
    (k : Fin 63) : actPoly (reflMat k) (jacMat h).det = -(jacMat h).det := by
  have hfix : (fun i => actPoly (reflMat k) (h i)) = h := by
    funext i
    exact hh i k
  have he := jacMat_actPoly (reflMat k) h
  rw [hfix, reflMat_det] at he
  generalize (jacMat h).det = d at he ⊢
  rw [map_neg, map_one, mul_neg, mul_one] at he
  exact neg_eq_iff_eq_neg.mp he.symm

def rootForm (k : Fin 63) : Ordered.Poly 7 :=
  ∑ j : Fin 7, C (root63 k j : ℂ) * X j

theorem rootForm_eval (k : Fin 63) (c : Fin 7 → ℂ) :
    aeval c (rootForm k) = dotProduct (fun j => (root63 k j : ℂ)) c := by
  simp [rootForm, dotProduct]

theorem rootForm_isHomogeneous (k : Fin 63) : (rootForm k).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C (Fin 7) (root63 k j : ℂ)).mul (isHomogeneous_X ℂ j)

theorem X_dvd_of_aeval_zero (j₀ : Fin 7) (G : Ordered.Poly 7)
    (hG : aeval (fun j => if j = j₀ then (0 : Ordered.Poly 7) else X j) G = 0) :
    X j₀ ∣ G := by
  let e₀ : Ordered.Poly 7 →ₐ[ℂ] Ordered.Poly 7 := aeval fun j => if j = j₀ then 0 else X j
  have hterm (d : Fin 7 →₀ ℕ) (c : ℂ) :
      e₀ (monomial d c) = if d j₀ = 0 then monomial d c else 0 := by
    rw [aeval_monomial]
    by_cases hd : d j₀ = 0
    · rw [ite_eq_left hd]
      have hprod : (d.prod fun j k => (if j = j₀ then (0 : Ordered.Poly 7) else X j) ^ k) =
          monomial d 1 := by
        rw [monomial_eq, map_one, one_mul]
        apply Finsupp.prod_congr
        intro j hj
        have hne : j ≠ j₀ := by
          intro he; subst he; exact Finsupp.mem_support_iff.mp hj hd
        rw [ite_eq_right hne]
      rw [hprod]
      change C c * monomial d 1 = monomial d c
      rw [C_mul_monomial, mul_one]
    · rw [ite_eq_right hd]
      have hmem : j₀ ∈ d.support := Finsupp.mem_support_iff.mpr hd
      have h0 : (d.prod fun j k => (if j = j₀ then (0 : Ordered.Poly 7) else X j) ^ k) = 0 := by
        apply Finset.prod_eq_zero hmem
        simp [zero_pow hd]
      rw [h0, mul_zero]
  have hcoeff (d : Fin 7 →₀ ℕ) (hd : d j₀ = 0) : G.coeff d = 0 := by
    have he := congrArg (fun p : Ordered.Poly 7 => p.coeff d) hG
    conv_lhs at he => rw [G.as_sum, map_sum]
    change (∑ s ∈ G.support, e₀ (monomial s (G.coeff s))).coeff d = 0 at he
    simp_rw [hterm, coeff_sum] at he
    rw [Finset.sum_eq_single d] at he
    · by_cases hmem : d ∈ G.support
      · simpa [hd, coeff_monomial] using he
      · exact notMem_support_iff.mp hmem
    · intro s _ hsd
      split_ifs with hs
      · rw [coeff_monomial, ite_eq_right hsd]
      · simp
    · intro hnot
      rw [notMem_support_iff.mp hnot]
      simp
  refine ⟨∑ d ∈ G.support, monomial (d - Finsupp.single j₀ 1) (G.coeff d), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [G.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hpos : 1 ≤ d j₀ := by
    by_contra hlt
    have h0 : d j₀ = 0 := by omega
    exact mem_support_iff.mp hd (hcoeff d h0)
  rw [X, monomial_mul_monomial, one_mul]
  have hadd : Finsupp.single j₀ 1 + (d - Finsupp.single j₀ 1) = d := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp; omega
    · simp [hj]
  rw [hadd]

theorem exists_rootForm_equiv (k : Fin 63) :
    ∃ (j₀ : Fin 7) (ψ : Ordered.Poly 7 ≃ₐ[ℂ] Ordered.Poly 7), ψ (X j₀) = rootForm k ∧
      ∀ y : Fin 7 → ℂ, aeval y (ψ.symm (rootForm k)) = y j₀ := by
  obtain ⟨j₀, hj₀⟩ := root63_nonzero k
  let a : ℂ := (root63 k j₀ : ℂ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr hj₀
  let ψHom : Ordered.Poly 7 →ₐ[ℂ] Ordered.Poly 7 := aeval fun j => if j = j₀ then rootForm k else X j
  let φHom : Ordered.Poly 7 →ₐ[ℂ] Ordered.Poly 7 := aeval fun j =>
    if j = j₀ then C a⁻¹ * (X j₀ - ∑ i ∈ Finset.univ.erase j₀, C (root63 k i : ℂ) * X i)
    else X j
  have hsplit : rootForm k = C a * X j₀ + ∑ i ∈ Finset.univ.erase j₀, C (root63 k i : ℂ) * X i := by
    rw [rootForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hψC (c : ℂ) : ψHom (C c) = C c := aeval_C _ c
  have hφC (c : ℂ) : φHom (C c) = C c := aeval_C _ c
  have hψφ : ψHom.comp φHom = AlgHom.id ℂ (Ordered.Poly 7) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φHom, aeval_X]
    by_cases hj : j = j₀
    · subst hj
      simp only [ite_true, map_mul, map_sub, map_sum, hψC]
      have herase : ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * ψHom (X i) =
          ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * X i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [ψHom, hne]
      rw [herase, show ψHom (X j) = rootForm k by simp [ψHom], hsplit, add_sub_cancel_right,
        ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
    · simp [ψHom, hj]
  have hφψ : φHom.comp ψHom = AlgHom.id ℂ (Ordered.Poly 7) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψHom, aeval_X]
    by_cases hj : j = j₀
    · subst hj
      simp only [ite_true, hsplit, map_add, map_mul, map_sum, hφC]
      have herase : ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * φHom (X i) =
          ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * X i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [φHom, hne]
      rw [herase, show φHom (X j) = C a⁻¹ * (X j - ∑ i ∈ Finset.univ.erase j, C (root63 k i : ℂ) * X i)
        by simp [φHom], ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
    · simp [φHom, hj]
  let ψ := AlgEquiv.ofAlgHom ψHom φHom hψφ hφψ
  have hψX : ψ (X j₀) = rootForm k := by simp [ψ, ψHom]
  refine ⟨j₀, ψ, hψX, fun y => ?_⟩
  have h1 : ψ.symm (rootForm k) = X j₀ := by
    apply ψ.injective
    rw [AlgEquiv.apply_symm_apply, hψX]
  rw [h1, aeval_X]

theorem rootForm_dvd_of_anti_invariant (k : Fin 63) (F : Ordered.Poly 7)
    (hF : actPoly (reflMat k) F = -F) : rootForm k ∣ F := by
  obtain ⟨j₀, ψ, hψX, hψinv⟩ := exists_rootForm_equiv k
  let G := ψ.symm F
  have hG : aeval (fun j => if j = j₀ then (0 : Ordered.Poly 7) else X j) G = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [← aeval_eq_eval, eval_comp, map_zero]
    let y' : Fin 7 → ℂ := polyMap (fun j => if j = j₀ then (0 : Ordered.Poly 7) else X j) y
    have hy' : y' j₀ = 0 := by simp [y', polyMap]
    let c : Fin 7 → ℂ := fun j => aeval y' (ψ.symm (X j))
    have hc_eval (p : Ordered.Poly 7) : aeval y' (ψ.symm p) = aeval c p := by
      have hcomp : (aeval (R := ℂ) y').comp ψ.symm.toAlgHom = aeval c := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [c]
      exact AlgHom.congr_fun hcomp p
    have hL : dotProduct (fun j => (root63 k j : ℂ)) c = 0 := by
      rw [← rootForm_eval, ← hc_eval, hψinv, hy']
    have hfix : reflMat k *ᵥ c = c := by
      rw [reflMat_mulVec, hL, mul_zero, zero_smul, sub_zero]
    have hFc : aeval c F = 0 := by
      have h1 : aeval c F = -aeval c F := by
        calc aeval c F = aeval (reflMat k *ᵥ c) F := by rw [hfix]
          _ = aeval c (actPoly (reflMat k) F) := (actPoly_eval _ _ _).symm
          _ = aeval c (-F) := by rw [hF]
          _ = -aeval c F := map_neg _ _
      exact (mul_eq_zero.mp (show (2 : ℂ) * aeval c F = 0 by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h1)).resolve_left (by norm_num)
    exact (hc_eval F).trans hFc
  obtain ⟨Q, hQ⟩ := X_dvd_of_aeval_zero j₀ G hG
  refine ⟨ψ Q, ?_⟩
  have h1 := congrArg ψ hQ
  rw [map_mul, hψX, AlgEquiv.apply_symm_apply] at h1
  exact h1

theorem prime_X_poly7 (j₀ : Fin 7) : Prime (X j₀ : Ordered.Poly 7) := by
  let e₀ : Ordered.Poly 7 →ₐ[ℂ] Ordered.Poly 7 := aeval fun j => if j = j₀ then 0 else X j
  have hdvd (f : Ordered.Poly 7) : X j₀ ∣ f ↔ e₀ f = 0 := by
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul, show e₀ (X j₀) = 0 by simp [e₀], zero_mul]
    · exact X_dvd_of_aeval_zero j₀ f
  refine ⟨X_ne_zero j₀, ?_, fun a b hab => ?_⟩
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have h0 := congrArg e₀ hg
    rw [map_mul, show e₀ (X j₀) = 0 by simp [e₀], zero_mul, map_one] at h0
    exact zero_ne_one h0
  · rw [hdvd, map_mul, mul_eq_zero] at hab
    exact hab.imp (hdvd a).mpr (hdvd b).mpr

theorem rootForm_prime (k : Fin 63) : Prime (rootForm k) := by
  obtain ⟨j₀, ψ, hψX, _⟩ := exists_rootForm_equiv k
  have hp := prime_X_poly7 j₀
  rw [← hψX]
  refine ⟨by rw [ne_eq, map_eq_zero_iff ψ ψ.injective]; exact hp.ne_zero, ?_, fun a b hab => ?_⟩
  · intro hu
    apply hp.not_isUnit
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine isUnit_iff_exists_inv.mpr ⟨ψ.symm v, ?_⟩
    have h1 := congrArg ψ.symm hv
    rw [map_mul, AlgEquiv.symm_apply_apply, map_one] at h1
    exact h1
  · obtain ⟨c, hc⟩ := hab
    have h1 : X j₀ ∣ ψ.symm a * ψ.symm b := ⟨ψ.symm c, by
      have h2 := congrArg ψ.symm hc
      rw [map_mul, map_mul, AlgEquiv.symm_apply_apply] at h2
      exact h2⟩
    rcases hp.dvd_or_dvd h1 with ⟨d, hd⟩ | ⟨d, hd⟩
    · left; refine ⟨ψ d, ?_⟩
      have := congrArg ψ hd
      simpa [map_mul, AlgEquiv.apply_symm_apply] using this
    · right; refine ⟨ψ d, ?_⟩
      have := congrArg ψ hd
      simpa [map_mul, AlgEquiv.apply_symm_apply] using this

theorem homogeneousComponent_mul_of_isHomogeneous {p q : Ordered.Poly 7} {d₁ : ℕ}
    (hp : p.IsHomogeneous d₁) (k : ℕ) :
    homogeneousComponent (d₁ + k) (p * q) = p * homogeneousComponent k q := by
  have hq : q = ∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q :=
    (sum_homogeneousComponent q).symm
  conv_lhs => rw [hq, Finset.mul_sum, map_sum]
  by_cases hk : k < q.totalDegree + 1
  · rw [Finset.sum_eq_single k]
    · simpa using homogeneousComponent_of_isHomogeneous (n := d₁ + k)
        (hp.mul (homogeneousComponent_isHomogeneous k q))
    · intro i _ hik
      have hne : k ≠ i := Ne.symm hik
      simpa [hne] using homogeneousComponent_of_isHomogeneous (n := d₁ + k)
        (hp.mul (homogeneousComponent_isHomogeneous i q))
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
  · have hzk : homogeneousComponent k q = 0 := homogeneousComponent_eq_zero k q (by omega)
    rw [hzk, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
    simpa [hne] using homogeneousComponent_of_isHomogeneous (n := d₁ + k)
      (hp.mul (homogeneousComponent_isHomogeneous i q))

theorem isHomogeneous_of_mul_isHomogeneous {p q : Ordered.Poly 7} {d₁ d₂ : ℕ}
    (hp : p.IsHomogeneous d₁) (hp0 : p ≠ 0) (hpq : (p * q).IsHomogeneous d₂) :
    (d₂ < d₁ → q = 0) ∧ (d₁ ≤ d₂ → q.IsHomogeneous (d₂ - d₁)) := by
  have hkill : ∀ k : ℕ, d₁ + k ≠ d₂ → homogeneousComponent k q = 0 := by
    intro k hk
    have h1 := homogeneousComponent_mul_of_isHomogeneous (q := q) hp k
    have h2 : homogeneousComponent (d₁ + k) (p * q) = 0 := by
      simpa [hk] using homogeneousComponent_of_isHomogeneous (n := d₁ + k) hpq
    rw [h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hp0
  constructor
  · intro hlt
    rw [← sum_homogeneousComponent q]
    apply Finset.sum_eq_zero
    intro k _
    exact hkill k (by omega)
  · intro hle
    have hq : q = homogeneousComponent (d₂ - d₁) q := by
      conv_lhs => rw [← sum_homogeneousComponent q]
      by_cases hmem : d₂ - d₁ < q.totalDegree + 1
      · rw [Finset.sum_eq_single (d₂ - d₁)]
        · intro k _ hk; exact hkill k (by omega)
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hmem))
      · rw [homogeneousComponent_eq_zero (d₂ - d₁) q (by omega)]
        apply Finset.sum_eq_zero
        intro k hk
        have := Finset.mem_range.mp hk
        exact hkill k (by omega)
    rw [hq]
    exact homogeneousComponent_isHomogeneous (d₂ - d₁) q

theorem eq_C_of_isHomogeneous_zero {p : Ordered.Poly 7} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  ext d
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_contra hne
    have hdeg := hp hne
    rw [weight_one_eq_sum] at hdeg
    have h0 : ∀ i, d i = 0 := by
      intro i
      by_contra hi
      have hpos : 0 < d.sum fun _ k => k :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
      omega
    exact hd (Finsupp.ext h0)

theorem rootForm_not_associated {k₁ k₂ : Fin 63} (h : k₁ ≠ k₂) :
    ¬ Associated (rootForm k₁) (rootForm k₂) := by
  rintro ⟨u, hu⟩
  have h1 := (isHomogeneous_of_mul_isHomogeneous (rootForm_isHomogeneous k₁)
    (rootForm_prime k₁).ne_zero (hu ▸ rootForm_isHomogeneous k₂)).2 le_rfl
  simp only [Nat.sub_self] at h1
  have huC : (u : Ordered.Poly 7) = C ((u : Ordered.Poly 7).coeff 0) := eq_C_of_isHomogeneous_zero h1
  let c : ℂ := (u : Ordered.Poly 7).coeff 0
  have hcoord (j : Fin 7) : (root63 k₁ j : ℂ) * c = (root63 k₂ j : ℂ) := by
    have he := congrArg (fun p : Ordered.Poly 7 => p.coeff (Finsupp.single j 1)) hu
    rw [huC, rootForm, rootForm, Finset.sum_mul] at he
    have hcoeff (k : Fin 63) : (∑ i : Fin 7, C (root63 k i : ℂ) * X i).coeff (Finsupp.single j 1) =
        (root63 k j : ℂ) := by
      rw [coeff_sum, Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X]
        simp
      · intro i _ hij
        rw [coeff_C_mul, coeff_X, ite_eq_right (by
          intro heq
          have := congrArg (fun f : Fin 7 →₀ ℕ => f i) heq
          simp [hij] at this), mul_zero]
      · simp
    have hmul : (∑ i : Fin 7, C (root63 k₁ i : ℂ) * X i * C c).coeff (Finsupp.single j 1) =
        (root63 k₁ j : ℂ) * c := by
      rw [coeff_sum, Finset.sum_eq_single j]
      · rw [mul_comm _ (C c), ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X]
        simp [mul_comm]
      · intro i _ hij
        rw [mul_comm _ (C c), ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X, ite_eq_right (by
          intro heq
          have := congrArg (fun f : Fin 7 →₀ ℕ => f i) heq
          simp [hij] at this), mul_zero]
      · simp
    rwa [hmul, hcoeff] at he
  obtain ⟨i, j, hij⟩ := root63_nonprop k₁ k₂ h
  apply hij
  apply Int.cast_injective (α := ℂ)
  push_cast
  calc (root63 k₁ i : ℂ) * (root63 k₂ j : ℂ)
      = (root63 k₁ i : ℂ) * ((root63 k₁ j : ℂ) * c) := by rw [hcoord j]
    _ = (root63 k₁ j : ℂ) * ((root63 k₁ i : ℂ) * c) := by ring
    _ = (root63 k₁ j : ℂ) * (root63 k₂ i : ℂ) := by rw [hcoord i]


end
end FormalChemResearch.CoupledCluster.Exterior.Reflection
