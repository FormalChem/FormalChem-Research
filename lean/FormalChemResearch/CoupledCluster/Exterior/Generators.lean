module

public import FormalChemResearch.CoupledCluster.Exterior.Divisibility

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
theorem prod_rootForm_dvd_of_forall_dvd (F : Ordered.Poly 7)
    (hF : ∀ k : Fin 63, rootForm k ∣ F) :
    (∏ k : Fin 63, rootForm k) ∣ F := by
  suffices ∀ s : Finset (Fin 63), (∏ k ∈ s, rootForm k) ∣ F from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks]
    obtain ⟨H, hH⟩ := ih
    have hk : rootForm k ∣ (∏ i ∈ s, rootForm i) * H := hH ▸ hF k
    rcases (rootForm_prime k).dvd_or_dvd hk with hprod | hdiv
    · rw [(rootForm_prime k).dvd_finsetProd_iff] at hprod
      obtain ⟨i, hi, hki⟩ := hprod
      have hne : k ≠ i := fun he => hks (he ▸ hi)
      have hassoc : Associated (rootForm k) (rootForm i) := by
        obtain ⟨d, hd⟩ := hki
        have hirr := (rootForm_prime i).irreducible
        rcases hirr.isUnit_or_isUnit hd with hu | hu
        · exact False.elim ((rootForm_prime k).not_isUnit hu)
        · exact ⟨hu.unit, hd.symm⟩
      exact False.elim (rootForm_not_associated hne hassoc)
    · obtain ⟨G, rfl⟩ := hdiv
      exact ⟨G, by rw [hH]; ring⟩

def qPoly (i : Fin 7) : Ordered.Poly 7 :=
  aeval (cartanEmbed (X : Fin 7 → Ordered.Poly 7)) (z412CasimirPoly i)

def formPoly (r : Fin 28) : Ordered.Poly 7 :=
  ∑ j : Fin 7, C (cartanCoefficients r j : ℂ) * X j

theorem formPoly_eval (c : Fin 7 → ℂ) (r : Fin 28) :
    aeval c (formPoly r) = cartanForms c r := by
  simp [formPoly, cartanForms, Matrix.mulVec, dotProduct, aeval_eq_eval]

theorem formPoly_isHomogeneous (r : Fin 28) : (formPoly r).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C (Fin 7) (cartanCoefficients r j : ℂ)).mul
    (isHomogeneous_X ℂ j)

theorem qPoly_eval (c : Fin 7 → ℂ) (i : Fin 7) :
    aeval c (qPoly i) = aeval (cartanEmbed c) (z412CasimirPoly i) := by
  have hc : polyMap (cartanEmbed (X : Fin 7 → Ordered.Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  rw [qPoly, eval_comp, hc]

theorem qPoly_eq_sum_pow (i : Fin 7) :
    qPoly i = ∑ r : Fin 28, (formPoly r) ^ (2 * z412CasimirDegrees i) := by
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, qPoly_eval, z412CasimirPoly_cartan, map_sum, map_pow, formPoly_eval]

theorem qPoly_isHomogeneous (i : Fin 7) :
    (qPoly i).IsHomogeneous (2 * z412CasimirDegrees i) := by
  rw [qPoly_eq_sum_pow]
  apply IsHomogeneous.sum
  intro r _
  simpa only [one_mul] using (formPoly_isHomogeneous r).pow (2 * z412CasimirDegrees i)

theorem actPoly_formPoly_sq (k : Fin 63) :
    ∃ σ : Equiv.Perm (Fin 28), ∀ r : Fin 28,
      actPoly (reflMat k) ((formPoly r) ^ 2) = (formPoly (σ r)) ^ 2 := by
  obtain ⟨σ, sgn, hσ⟩ := reflMat_perm_cartan k
  refine ⟨σ, fun r => ?_⟩
  apply MvPolynomial.funext
  intro c
  simp only [← aeval_eq_eval, actPoly_eval, map_pow, formPoly_eval]
  have hf : cartanForms (reflMat k *ᵥ c) r =
      (if sgn r then (-1 : ℂ) else 1) * cartanForms c (σ r) := by
    change dotProduct (fun j => (cartanCoefficients r j : ℂ)) (reflMat k *ᵥ c) = _
    have h1 : dotProduct (fun j => (cartanCoefficients r j : ℂ)) (reflMat k *ᵥ c) =
        dotProduct (reflMat k *ᵥ (fun j => (cartanCoefficients r j : ℂ))) c := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, reflMat_transpose]
    rw [h1, hσ r, smul_dotProduct, smul_eq_mul]
    rfl
  rw [hf, mul_pow]
  cases sgn r <;> simp

theorem qPoly_isGInvariant (i : Fin 7) : IsGInvariant (qPoly i) := by
  intro k
  obtain ⟨σ, hσ⟩ := actPoly_formPoly_sq k
  rw [qPoly_eq_sum_pow, map_sum]
  have hterm (r : Fin 28) :
      actPoly (reflMat k) (formPoly r ^ (2 * z412CasimirDegrees i)) =
        formPoly (σ r) ^ (2 * z412CasimirDegrees i) := by
    rw [pow_mul, map_pow, hσ r, ← pow_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

theorem pderiv_isHomogeneous {f : Ordered.Poly 7} {d : ℕ} (hf : f.IsHomogeneous d) (j : Fin 7) :
    (pderiv j f).IsHomogeneous (d - 1) := by
  intro s hs
  rw [coeff_pderiv] at hs
  have hne : f.coeff (s + Finsupp.single j 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact hs rfl
  have hdeg := hf hne
  rw [weight_one_eq_sum] at hdeg ⊢
  have hadd : ((s + Finsupp.single j 1).sum fun _ k => k) = (s.sum fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  omega

theorem jacMat_det_isHomogeneous (h : Fin 7 → Ordered.Poly 7) (deg : Fin 7 → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (deg i)) :
    (jacMat h).det.IsHomogeneous (∑ i : Fin 7, (deg i - 1)) := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have hprod : (∏ i : Fin 7, jacMat h (σ i) i).IsHomogeneous (∑ i : Fin 7, (deg (σ i) - 1)) := by
    apply IsHomogeneous.prod
    intro i _
    exact pderiv_isHomogeneous (hh (σ i)) i
  have hsum : ∑ i : Fin 7, (deg (σ i) - 1) = ∑ i : Fin 7, (deg i - 1) :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hsum] at hprod
  intro d hd
  apply hprod
  intro hz
  apply hd
  rw [coeff_smul, hz, smul_zero]

theorem casimir_jac_deg_sum :
    ∑ i : Fin 7, (2 * z412CasimirDegrees i - 1) = 63 := by
  decide +kernel

theorem jacMat_qPoly_det_isHomogeneous :
    (jacMat qPoly).det.IsHomogeneous 63 := by
  rw [← casimir_jac_deg_sum]
  exact jacMat_det_isHomogeneous qPoly (fun i => 2 * z412CasimirDegrees i) qPoly_isHomogeneous

theorem jacMat_qPoly_det_ne_zero : (jacMat qPoly).det ≠ 0 := by
  have hr : (z412CasimirCartanJacobian cartanWitness).rank = 7 :=
    z412CasimirPoly_cartan_jacobian_rank
  have hu : IsUnit (z412CasimirCartanJacobian cartanWitness) := by
    rw [← linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, ← rank_eq_finrank_span_row, Fintype.card_fin]
    exact hr.symm
  have hmap : (jacMat qPoly).map (aeval cartanWitness) = z412CasimirCartanJacobian cartanWitness := by
    ext i j; rfl
  intro h0
  apply ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [← hmap]
  exact ((aeval cartanWitness).map_det (jacMat qPoly)).symm.trans (by rw [h0, map_zero])

theorem prod_rootForm_isHomogeneous :
    (∏ k : Fin 63, rootForm k).IsHomogeneous 63 := by
  simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin 63)) rootForm (fun _ => 1)
    (fun k _ => rootForm_isHomogeneous k)

theorem jacMat_qPoly_det_eq_mul_prod :
    ∃ c : ℂ, c ≠ 0 ∧ (jacMat qPoly).det = C c * ∏ k : Fin 63, rootForm k := by
  obtain ⟨U, hU⟩ := prod_rootForm_dvd_of_forall_dvd (jacMat qPoly).det (fun k =>
    rootForm_dvd_of_anti_invariant k _ (jacMat_det_anti_invariant qPoly qPoly_isGInvariant k))
  have hP0 : (∏ k : Fin 63, rootForm k) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hU; exact jacMat_qPoly_det_ne_zero hU
  have hU0 : U.IsHomogeneous 0 := by
    have := (isHomogeneous_of_mul_isHomogeneous prod_rootForm_isHomogeneous hP0
      (hU ▸ jacMat_qPoly_det_isHomogeneous)).2 le_rfl
    simpa using this
  have hUC : U = C (U.coeff 0) := eq_C_of_isHomogeneous_zero hU0
  refine ⟨U.coeff 0, ?_, ?_⟩
  · intro hc0
    rw [hUC, hc0, map_zero, mul_zero] at hU
    exact jacMat_qPoly_det_ne_zero hU
  · rw [hU, mul_comm, ← hUC]

theorem euler_identity {F : Ordered.Poly 7} {d : ℕ} (hF : F.IsHomogeneous d) :
    ∑ j : Fin 7, X j * pderiv j F = C (d : ℂ) * F := by
  ext s
  rw [coeff_sum, coeff_C_mul]
  have hterm (j : Fin 7) : (X j * pderiv j F).coeff s = (s j : ℂ) * F.coeff s := by
    rw [X, coeff_monomial_mul']
    by_cases hpos : 0 < s j
    · have hle : Finsupp.single j 1 ≤ s := by
        intro i
        by_cases hi : i = j
        · subst hi; simp; omega
        · simp [hi]
      rw [ite_eq_left hle, one_mul, coeff_pderiv]
      have hadd : s - Finsupp.single j 1 + Finsupp.single j 1 = s := by
        ext i
        by_cases hi : i = j
        · subst hi; simp; omega
        · simp [hi]
      have hval : (((s - Finsupp.single j 1 : Fin 7 →₀ ℕ) j : ℕ) : ℂ) + 1 = (s j : ℂ) := by
        have h1 : (s - Finsupp.single j 1 : Fin 7 →₀ ℕ) j + 1 = s j := by simp; omega
        exact_mod_cast h1
      rw [hadd, hval, mul_comm]
    · have hs0 : s j = 0 := by omega
      have hnle : ¬ Finsupp.single j 1 ≤ s := by
        intro hle
        have := hle j
        simp [hs0] at this
      rw [ite_eq_right hnle, hs0, Nat.cast_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hcoeff : F.coeff s = 0
  · simp [hcoeff]
  · have hdeg := hF hcoeff
    rw [weight_one_eq_sum] at hdeg
    have hsum : ∑ j : Fin 7, (s j : ℂ) = (d : ℂ) := by
      rw [← Nat.cast_sum, ← hdeg]
      congr 1
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [hsum]

theorem isGInvariant_mem_adjoin_qPoly (h : Ordered.Poly 7) (hh : IsGInvariant h) :
    h ∈ Algebra.adjoin ℂ (Set.range qPoly) := by
  have hhom : ∀ m : ℕ, ∀ f : Ordered.Poly 7, f.IsHomogeneous m → IsGInvariant f →
      f ∈ Algebra.adjoin ℂ (Set.range qPoly) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro f hf hfinv
      by_cases hm : m = 0
      · subst hm
        rw [eq_C_of_isHomogeneous_zero hf]
        exact Subalgebra.algebraMap_mem _ _
      · obtain ⟨lam, hlam, hJeq⟩ := jacMat_qPoly_det_eq_mul_prod
        let J := (jacMat qPoly).det
        have hJ_dvd (i : Fin 7) :
            ∃ g : Ordered.Poly 7, (jacMat (Function.update qPoly i f)).det = J * g := by
          have hinv : ∀ r : Fin 7, IsGInvariant (Function.update qPoly i f r) := by
            intro r
            by_cases hr : r = i
            · subst hr; simpa using hfinv
            · simpa [hr] using qPoly_isGInvariant r
          obtain ⟨q, hq⟩ := prod_rootForm_dvd_of_forall_dvd _ (fun k =>
            rootForm_dvd_of_anti_invariant k _ (jacMat_det_anti_invariant _ hinv k))
          refine ⟨C lam⁻¹ * q, ?_⟩
          rw [hq]
          change (∏ k : Fin 63, rootForm k) * q = (jacMat qPoly).det * (C lam⁻¹ * q)
          rw [hJeq]
          have hinvlam : C lam * C lam⁻¹ = (1 : Ordered.Poly 7) := by
            rw [← C_mul, mul_inv_cancel₀ hlam, C_1]
          calc (∏ k : Fin 63, rootForm k) * q
              = (C lam * C lam⁻¹) * (∏ k : Fin 63, rootForm k) * q := by rw [hinvlam, one_mul]
            _ = C lam * (∏ k : Fin 63, rootForm k) * (C lam⁻¹ * q) := by ring
        choose g hg using hJ_dvd
        have hg_inv (i : Fin 7) : IsGInvariant (g i) := by
          intro k
          have hinv : ∀ r : Fin 7, IsGInvariant (Function.update qPoly i f r) := by
            intro r
            by_cases hr : r = i
            · subst hr; simpa using hfinv
            · simpa [hr] using qPoly_isGInvariant r
          have h1 := jacMat_det_anti_invariant (Function.update qPoly i f) hinv k
          have h2 := jacMat_det_anti_invariant qPoly qPoly_isGInvariant k
          rw [hg i, map_mul] at h1
          change actPoly (reflMat k) J * actPoly (reflMat k) (g i) = -(J * g i) at h1
          change actPoly (reflMat k) J = -J at h2
          rw [h2, neg_mul, neg_inj] at h1
          exact mul_left_cancel₀ jacMat_qPoly_det_ne_zero h1
        have hg_mem (i : Fin 7) : g i ∈ Algebra.adjoin ℂ (Set.range qPoly) := by
          let deg_i : Fin 7 → ℕ := Function.update (fun r => 2 * z412CasimirDegrees r) i m
          have hdeg_hom : ∀ r : Fin 7, (Function.update qPoly i f r).IsHomogeneous (deg_i r) := by
            intro r
            by_cases hr : r = i
            · subst hr; simpa [deg_i] using hf
            · simpa [deg_i, hr] using qPoly_isHomogeneous r
          have hdet_hom := jacMat_det_isHomogeneous (Function.update qPoly i f) deg_i hdeg_hom
          rw [hg i] at hdet_hom
          have hsum_deg : ∑ r : Fin 7, (deg_i r - 1) + (2 * z412CasimirDegrees i - 1) =
              63 + (m - 1) := by
            have h1 : ∑ r : Fin 7, (deg_i r - 1) =
                (m - 1) + ∑ r ∈ Finset.univ.erase i, (2 * z412CasimirDegrees r - 1) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              congr 1
              · simp [deg_i]
              · apply Finset.sum_congr rfl
                intro r hr
                simp [deg_i, Finset.ne_of_mem_erase hr]
            have h2 : (2 * z412CasimirDegrees i - 1) +
                ∑ r ∈ Finset.univ.erase i, (2 * z412CasimirDegrees r - 1) = 63 := by
              rw [Finset.add_sum_erase Finset.univ (fun r => 2 * z412CasimirDegrees r - 1)
                (Finset.mem_univ i), casimir_jac_deg_sum]
            omega
          have hdi_ge2 : 2 ≤ 2 * z412CasimirDegrees i := by fin_cases i <;> decide
          have hsplit := isHomogeneous_of_mul_isHomogeneous jacMat_qPoly_det_isHomogeneous
            jacMat_qPoly_det_ne_zero hdet_hom
          by_cases hlt : ∑ r : Fin 7, (deg_i r - 1) < 63
          · rw [hsplit.1 hlt]; exact Subalgebra.zero_mem _
          · have hle : 63 ≤ ∑ r : Fin 7, (deg_i r - 1) := by omega
            have hsub_lt : (∑ r : Fin 7, (deg_i r - 1)) - 63 < m := by omega
            exact ih _ hsub_lt (g i) (hsplit.2 hle) (hg_inv i)
        -- Cramer's rule on N = (jacMat qPoly)ᵀ
        let N := (jacMat qPoly)ᵀ
        let v : Fin 7 → Ordered.Poly 7 := fun j => pderiv j f
        have hcramer (i : Fin 7) : N.cramer v i = J * g i := by
          rw [Matrix.cramer_apply, ← Matrix.det_transpose]
          have hupd : (N.updateCol i v)ᵀ = jacMat (Function.update qPoly i f) := by
            ext r j
            by_cases hr : r = i
            · subst hr; simp [N, v, jacMat]
            · simp [N, jacMat, hr]
          rw [hupd, hg i]
        have hmulVec : N *ᵥ g = v := by
          have h1 := Matrix.mulVec_cramer N v
          have hNdet : N.det = J := Matrix.det_transpose (jacMat qPoly)
          have h2 : N.cramer v = J • g := funext hcramer
          rw [h2, hNdet, Matrix.mulVec_smul] at h1
          funext j
          exact mul_left_cancel₀ jacMat_qPoly_det_ne_zero (congrFun h1 j)
        -- Euler's identity
        have heuler : C (m : ℂ) * f =
            ∑ i : Fin 7, C ((2 * z412CasimirDegrees i : ℕ) : ℂ) * g i * qPoly i := by
          calc C (m : ℂ) * f
              = ∑ j : Fin 7, X j * pderiv j f := (euler_identity hf).symm
            _ = ∑ j : Fin 7, X j * (∑ i : Fin 7, pderiv j (qPoly i) * g i) := by
                apply Finset.sum_congr rfl
                intro j _
                congr 1
                have hj := congrFun hmulVec j
                simpa [N, v, Matrix.mulVec, dotProduct, jacMat] using hj.symm
            _ = ∑ i : Fin 7, g i * (∑ j : Fin 7, X j * pderiv j (qPoly i)) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro i _
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : Fin 7, C ((2 * z412CasimirDegrees i : ℕ) : ℂ) * g i * qPoly i := by
                apply Finset.sum_congr rfl
                intro i _
                rw [euler_identity (qPoly_isHomogeneous i)]
                ring
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hf_eq : f = C (m : ℂ)⁻¹ *
            ∑ i : Fin 7, C ((2 * z412CasimirDegrees i : ℕ) : ℂ) * g i * qPoly i := by
          rw [← heuler, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hmC, C_1, one_mul]
        rw [hf_eq]
        apply Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        apply Subalgebra.sum_mem
        intro i _
        apply Subalgebra.mul_mem
        · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hg_mem i)
        · exact Algebra.subset_adjoin ⟨i, rfl⟩
  rw [← sum_homogeneousComponent h]
  apply Subalgebra.sum_mem
  intro m _
  exact hhom m _ (homogeneousComponent_isHomogeneous m h) (isGInvariant_homogeneousComponent h hh m)

theorem isIntegral_adjoin_qPoly :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range qPoly)) (Ordered.Poly 7) := by
  let A := Algebra.adjoin ℂ (Set.range qPoly)
  let : Fintype reflGroup := @Fintype.ofFinite _ reflGroup_finite
  constructor
  intro f
  let P : Polynomial (Ordered.Poly 7) :=
    ∏ g : reflGroup, (Polynomial.X - Polynomial.C (actPoly g.1.1 f))
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_sub_C _
  have hPinv (k : Fin 63) : P.map (actPoly (reflMat k)).toRingHom = P := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    let gk : reflGroup := ⟨reflUnit k, Subgroup.subset_closure ⟨k, rfl⟩⟩
    let e : reflGroup ≃ reflGroup := Equiv.mulRight gk
    refine Fintype.prod_equiv e _ _ fun g => ?_
    have hmul : actPoly (reflMat k) (actPoly g.1.1 f) = actPoly (e g).1.1 f :=
      (actPoly_mul g.1.1 (reflMat k) f).symm
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hmul]
  have hPcoeff (n : ℕ) : P.coeff n ∈ A := by
    apply isGInvariant_mem_adjoin_qPoly
    intro k
    have h := congrArg (fun Q => Q.coeff n) (hPinv k)
    simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h
  let PA : Polynomial A := ∑ n ∈ P.support, Polynomial.monomial n ⟨P.coeff n, hPcoeff n⟩
  have hPA_map : PA.map A.val.toRingHom = P := by
    simp only [PA, Polynomial.map_sum, Polynomial.map_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Subalgebra.coe_val]
    exact P.as_sum_support.symm
  have hPA_monic : PA.Monic := by
    rw [Polynomial.Monic]
    apply Subtype.ext
    change (PA.leadingCoeff : Ordered.Poly 7) = 1
    have hdeg : PA.natDegree = P.natDegree := by
      rw [← hPA_map]
      exact (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective PA).symm
    have hlc : (PA.leadingCoeff : Ordered.Poly 7) = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg, ← hPA_map, Polynomial.coeff_map]
      rfl
    rw [hlc]
    exact hPmonic
  refine ⟨PA, hPA_monic, ?_⟩
  have heval : Polynomial.eval₂ (algebraMap A (Ordered.Poly 7)) f PA = Polynomial.eval f P := by
    rw [← hPA_map, Polynomial.eval_map]
    rfl
  rw [heval]
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : reflGroup)) (by
    change f - actPoly (1 : Matrix (Fin 7) (Fin 7) ℂ) f = 0
    rw [actPoly_one, sub_self])

theorem polyMap_qPoly_surjective : Function.Surjective (polyMap qPoly) := by
  intro y
  let A := Algebra.adjoin ℂ (Set.range qPoly)
  let : Algebra.IsIntegral A (Ordered.Poly 7) := isIntegral_adjoin_qPoly
  have hinj : Function.Injective (aeval (R := ℂ) qPoly : Ordered.Poly 7 →ₐ[ℂ] Ordered.Poly 7) :=
    algebraicIndependent_iff_injective_aeval.mp z412CasimirPoly_cartan_algebraicIndependent
  let e : Ordered.Poly 7 ≃ₐ[ℂ] A :=
    AlgEquiv.ofBijective
      ((aeval (R := ℂ) qPoly).codRestrict A fun p => by
        change aeval qPoly p ∈ Algebra.adjoin ℂ (Set.range qPoly)
        rw [← aeval_range]
        exact ⟨p, rfl⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
        change b ∈ Algebra.adjoin ℂ (Set.range qPoly) at hb
        rw [← aeval_range] at hb
        obtain ⟨a, ha⟩ := hb
        exact ⟨a, Subtype.ext ha⟩⟩
  let My : Ideal (Ordered.Poly 7) := vanishingIdeal ℂ {y}
  have : My.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨y, rfl⟩
  let mA : Ideal A := Ideal.map e.toRingHom My
  have : mA.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  obtain ⟨P, _, hPprime, hPover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral mA (⊥ : Ideal (Ordered.Poly 7))
    (by rw [Ideal.under_bot]; exact bot_le)
  let : P.LiesOver mA := ⟨hPover.symm⟩
  have : P.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := A) P (by
    rw [hPover]; infer_instance)
  obtain ⟨c, hc⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp ‹P.IsMaximal›
  refine ⟨c, funext fun i => ?_⟩
  have hXi : X i - C (y i) ∈ My := by
    rw [mem_vanishingIdeal_singleton_iff]
    simp
  have hmemA : qPoly i - C (y i) ∈ A :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  have hqi : (⟨qPoly i - C (y i), hmemA⟩ : A) ∈ mA := by
    have heX : e (X i - C (y i)) = ⟨qPoly i - C (y i), hmemA⟩ := by
      apply Subtype.ext
      change aeval qPoly (X i - C (y i)) = qPoly i - C (y i)
      simp
    rw [← heX]
    exact Ideal.mem_map_of_mem _ hXi
  have hPmem : qPoly i - C (y i) ∈ P := by
    rw [← hPover] at hqi
    exact hqi
  rw [hc, mem_vanishingIdeal_singleton_iff, map_sub, aeval_C, Algebra.algebraMap_self_apply,
    sub_eq_zero] at hPmem
  exact hPmem




end
end FormalChemResearch.CoupledCluster.Exterior.Reflection
