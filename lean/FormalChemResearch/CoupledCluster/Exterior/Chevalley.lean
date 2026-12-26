module

public import FormalChemResearch.CoupledCluster.Exterior.Density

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

theorem aeval_Phi_injective : Function.Injective (aeval (R := ℂ) Phi) := by
  obtain ⟨D, hD⟩ := exists_coordinate_derivations (F := ℂ) (K := K71) (σ := Fin 71)
  obtain ⟨D_L, hDL⟩ := exists_L71_derivations
  let J_L : Matrix (Fin 70) (Fin 70) L71 := Matrix.of fun r j => D_L (col70 j) (PhiL r)
  have hJ_ev : J_L.map ev0 = densityMatrixZ.map (Int.cast : ℤ → ℂ) := by
    ext r j
    simp only [J_L, Matrix.map_apply, Matrix.of_apply, ev0_DL_eq_evDual_snd D_L hDL]
    by_cases hj : j.val < 63
    · have hj_eq : j = Fin.castAdd 7 ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj_eq]
      exact congrFun (evDual_PhiL_snd_left ⟨j.val, hj⟩) r
    · have hlt7 : j.val - 63 < 7 := by have := j.isLt; omega
      have hj_eq : j = Fin.natAdd 63 ⟨j.val - 63, hlt7⟩ := by
        ext; simp only [Fin.val_natAdd]; omega
      rw [hj_eq]
      exact congrFun (evDual_PhiL_snd_right ⟨j.val - 63, hlt7⟩) r
  have hJ_det_L : J_L.det ≠ 0 := by
    intro h0
    apply densityMatrixZ_det_ne_zero
    rw [← hJ_ev]
    exact (ev0.map_det J_L).symm.trans (by rw [h0, map_zero])
  have hJ_det_K : (J_L.map ι71).det ≠ 0 := by
    have hmapdet : (J_L.map ι71).det = ι71 J_L.det := (ι71.map_det J_L).symm
    rw [hmapdet]
    exact (map_ne_zero_iff ι71 ι71_injective).mpr hJ_det_L
  have hsub : (jacobian D Phi).submatrix id col70 = J_L.map ι71 := by
    ext r j
    simp only [jacobian, Matrix.submatrix_apply, Matrix.of_apply, id_eq, J_L, Matrix.map_apply,
      Phi]
    exact (ι71_DL_eq_D_ι71 D_L hDL D hD (col70 j) (PhiL r)).symm
  have hrank : (jacobian D Phi).rank = 70 := by
    apply le_antisymm (by simpa using (jacobian D Phi).rank_le_card_height)
    have hle := Matrix.rank_submatrix_le (jacobian D Phi) id col70
    rw [hsub, Matrix.rank_of_det_ne_zero hJ_det_K, Fintype.card_fin] at hle
    exact hle
  have htr : Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range Phi)) = (70 : Cardinal) := by
    rw [← rational_jacobian_rank D hD Phi, hrank]
    simp
  let P : Ideal (Ordered.Poly 70) := RingHom.ker (aeval (R := ℂ) Phi)
  have : P.IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientKerEquivRange (aeval (R := ℂ) Phi)
  obtain ⟨s, hs_dim, hs_trdeg⟩ := CCSD.fg_domain_krullDim_and_trdeg ℂ (Ordered.Poly 70 ⧸ P)
  have hs70 : s = 70 := by
    have h1 : (s : Cardinal) = 70 := by
      rw [← hs_trdeg, e.trdeg_eq, aeval_range]
      exact htr
    exact_mod_cast h1
  rw [hs70] at hs_dim
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hPne
  have hbot_lt : (⊥ : Ideal (Ordered.Poly 70)) < P := bot_lt_iff_ne_bot.mpr hPne
  have hle69 : ringKrullDim (Ordered.Poly 70 ⧸ P) ≤ (69 : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient]
    refine iSup_le fun l => ?_
    let l' : LTSeries (PrimeSpectrum (Ordered.Poly 70)) :=
      RelSeries.cons (l.map (fun x => x.1) (fun _ _ h => h)) ⟨⊥, Ideal.isPrime_bot⟩
        (lt_of_lt_of_le hbot_lt l.head.2)
    have hlen : (l'.length : WithBot ℕ∞) ≤ ringKrullDim (Ordered.Poly 70) :=
      le_iSup (fun s : LTSeries (PrimeSpectrum (Ordered.Poly 70)) => (s.length : WithBot ℕ∞)) l'
    have hdim70 : ringKrullDim (Ordered.Poly 70) = ((70 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    rw [hdim70] at hlen
    have hl' : l'.length = l.length + 1 := by simp [l']; rfl
    rw [hl'] at hlen
    have hnat : l.length + 1 ≤ 70 := by exact_mod_cast hlen
    exact_mod_cast (show l.length ≤ 69 by omega)
  rw [hs_dim] at hle69
  have h70 : (70 : ℕ) ≤ 69 := by exact_mod_cast hle69
  omega

theorem z412_sl8_cartan_dense (F : Ordered.Poly 70)
    (hF : ∀ (g : Mat8 ℂ) (c : Fin 7 → ℂ), g.det = 1 →
      aeval (sl8Wedge4Action g (cartanEmbed c)) F = 0) :
    F = 0 :=
  aeval_Phi_injective ((aeval_Phi_eq_zero_of_vanish F hF).trans (map_zero _).symm)

/-! ## Section 4: Global characteristic-polynomial identity & flagship theorems -/

theorem charpoly_map_ring {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).charpoly = M.charpoly.map f := by
  have h1 : (M.map f).charmatrix = M.charmatrix.map (Polynomial.mapRingHom f) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [Matrix.charpoly, Matrix.charpoly, h1]
  exact ((Polynomial.mapRingHom f).map_det M.charmatrix).symm

theorem charpoly_coeff_aeval_eq {σ : Type} {n : ℕ} (α : σ → ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) (N : Matrix (Fin n) (Fin n) ℂ)
    (hMN : M.map (aeval α).toRingHom = N) (m : ℕ) :
    aeval α (M.charpoly.coeff m) = N.charpoly.coeff m := by
  have hcp := charpoly_map_ring (aeval α).toRingHom M
  rw [hMN] at hcp
  have hcoeff := congrArg (fun P => P.coeff m) hcp
  rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcoeff
  exact hcoeff.symm

theorem charCoeff_eval (α : Z412Alpha) (m : ℕ) :
    aeval α (((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m) =
      ((wedgeMatrix48 α * contractMatrix48 α).charpoly).coeff m := by
  have hw : (wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70)).map (aeval α).toRingHom = wedgeMatrix48 α := by
    rw [map_wedge_ring]
    congr 1; funext q; exact aeval_X α q
  have hc : (contractMatrix48 (X : Fin 70 → Ordered.Poly 70)).map (aeval α).toRingHom =
      contractMatrix48 α := by
    unfold contractMatrix48
    rw [map_wedge_ring]
    congr 1; funext q
    simp only [Function.comp_apply, dual4, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, epsilon]
    split <;> simp
  have hmul : (wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).map
      (aeval α).toRingHom = wedgeMatrix48 α * contractMatrix48 α := by
    rw [Matrix.map_mul, hw, hc]
  exact charpoly_coeff_aeval_eq α _ _ hmul m

theorem charpoly_conj_eq {n : ℕ} (A B U : Matrix (Fin n) (Fin n) ℂ)
    (hu : IsUnit U.det) (h : U * A = B * U) : A.charpoly = B.charpoly := by
  have hA : A = U⁻¹ * (B * U) := by
    rw [← h, Matrix.nonsing_inv_mul_cancel_left U A hu]
  rw [hA, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hu, Matrix.mul_one]

theorem charCoeff_sl8_invariant (g : Mat8 ℂ) (hg : g.det = 1) (α : Z412Alpha) (m : ℕ) :
    aeval (sl8Wedge4Action g α)
        (((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m) =
      aeval α
        (((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m) := by
  have hinv : wedge2 g⁻¹ * wedge2 g = 1 := by
    rw [← wedge2_mul, Matrix.nonsing_inv_mul g (by rw [hg]; exact isUnit_one), wedge2_one]
  have hu : IsUnit (wedge2 g)ᵀ.det :=
    Matrix.isUnit_det_transpose _ (Matrix.isUnit_det_of_left_inverse hinv)
  rw [charCoeff_eval, charCoeff_eval, contract_action g hg]
  have hcp := charpoly_conj_eq
    (wedgeMatrix48 (sl8Wedge4Action g α) * (wedge2 g * contractMatrix48 α * (wedge2 g)ᵀ))
    (wedgeMatrix48 α * contractMatrix48 α) (wedge2 g)ᵀ hu (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wedge_action, hg, one_smul])
  rw [hcp]

theorem charpoly_cartan (c : Fin 7 → ℂ) :
    (wedgeMatrix48 (cartanEmbed c) * contractMatrix48 (cartanEmbed c)).charpoly =
      ∏ r : Fin 28, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)) := by
  rw [contractMatrix48, dual4_cartanEmbed]
  let U := cartanChange.map (Int.cast : ℤ → ℂ)
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (cartanChange_det_ne_zero ℂ)
  have hsq : U⁻¹ * (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) =
      diagonal (fun r => cartanForms c r ^ 2) * U⁻¹ := by
    have h1 := cartan_wedge_diagonalization c
    have h2 : (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) * U =
        U * diagonal (fun r => cartanForms c r ^ 2) := by
      calc (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) * U
          = wedgeMatrix48 (cartanEmbed c) * (wedgeMatrix48 (cartanEmbed c) * U) := by
              rw [Matrix.mul_assoc]
        _ = wedgeMatrix48 (cartanEmbed c) * (U * diagonal (cartanForms c)) := by rw [h1]
        _ = (wedgeMatrix48 (cartanEmbed c) * U) * diagonal (cartanForms c) := by
              rw [Matrix.mul_assoc]
        _ = U * (diagonal (cartanForms c) * diagonal (cartanForms c)) := by
              rw [h1, Matrix.mul_assoc]
        _ = U * diagonal (fun r => cartanForms c r ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; funext r; exact (sq (cartanForms c r)).symm
    calc U⁻¹ * (wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c))
        = U⁻¹ * ((wedgeMatrix48 (cartanEmbed c) * wedgeMatrix48 (cartanEmbed c)) * U) * U⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hu, Matrix.mul_one]
      _ = U⁻¹ * (U * diagonal (fun r => cartanForms c r ^ 2)) * U⁻¹ := by rw [h2]
      _ = diagonal (fun r => cartanForms c r ^ 2) * U⁻¹ := by
            rw [Matrix.nonsing_inv_mul_cancel_left U _ hu]
  have hu_inv : IsUnit U⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hu.ringInverse
  rw [charpoly_conj_eq _ _ U⁻¹ hu_inv hsq]
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hdiag : Matrix.scalar (Fin 28) Polynomial.X -
      Polynomial.C.mapMatrix (diagonal fun r => cartanForms c r ^ 2) =
      diagonal fun r => Polynomial.X - Polynomial.C (cartanForms c r ^ 2) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hdiag, Matrix.det_diagonal]

theorem charCoeff_cartan_eq (m : ℕ) :
    aeval (cartanEmbed (X : Fin 7 → Ordered.Poly 7))
        (((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m) =
      (∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).coeff m := by
  apply MvPolynomial.funext
  intro c
  have hc : polyMap (cartanEmbed (X : Fin 7 → Ordered.Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  simp only [← aeval_eq_eval]
  rw [eval_comp, hc, charCoeff_eval, charpoly_cartan]
  have hmap : ((∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).map
      (aeval c).toRingHom) = ∏ r : Fin 28, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, formPoly_eval]
  have hcoeff := congrArg (fun P => P.coeff m) hmap
  rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcoeff
  exact hcoeff.symm

theorem charCoeff_cartan_isGInvariant (m : ℕ) :
    IsGInvariant (aeval (cartanEmbed (X : Fin 7 → Ordered.Poly 7))
      (((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m)) := by
  intro k
  rw [charCoeff_cartan_eq]
  obtain ⟨σ, hσ⟩ := actPoly_formPoly_sq k
  have hP : (∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).map
      (actPoly (reflMat k)).toRingHom =
      ∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact Fintype.prod_equiv σ _ _ fun r => by rw [hσ r]
  have h := congrArg (fun Q => Q.coeff m) hP
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h

theorem charCoeff_eq_aeval_casimir (m : ℕ) (hm : m < 28) :
    ∃ Q : Ordered.Poly 7, aeval (0 : Fin 7 → ℂ) Q = 0 ∧
      ((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m =
        aeval z412CasimirPoly Q := by
  have hmem : aeval (cartanEmbed (X : Fin 7 → Ordered.Poly 7))
      (((wedgeMatrix48 (X : Fin 70 → Ordered.Poly 70) * contractMatrix48 X).charpoly).coeff m) ∈
      Algebra.adjoin ℂ (Set.range qPoly) :=
    isGInvariant_mem_adjoin_qPoly _ (charCoeff_cartan_isGInvariant m)
  rw [← aeval_range] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ
  have hQ0 : aeval (0 : Fin 7 → ℂ) Q = 0 := by
    have hq0 : polyMap qPoly 0 = 0 := by
      funext i
      rw [polyMap, Function.comp_apply, qPoly_eval, show cartanEmbed (0 : Fin 7 → ℂ) = 0 from by
        funext q; simp [cartanEmbed], z412CasimirPoly_eval_zero]
      rfl
    have h1 := congrArg (aeval (0 : Fin 7 → ℂ)) hQ
    rw [eval_comp, hq0, charCoeff_cartan_eq] at h1
    have hprod0 : (∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).map
        (aeval (0 : Fin 7 → ℂ)).toRingHom = Polynomial.X ^ 28 := by
      have hform0 (r : Fin 28) : cartanForms (0 : Fin 7 → ℂ) r = 0 := by simp [cartanForms]
      simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, formPoly_eval, hform0,
        zero_pow (by decide : 2 ≠ 0), map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 : aeval (0 : Fin 7 → ℂ)
        ((∏ r : Fin 28, (Polynomial.X - Polynomial.C (formPoly r ^ 2))).coeff m) = 0 := by
      have hc := congrArg (fun P => P.coeff m) hprod0
      rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coeff_X_pow, ite_eq_right hm.ne] at hc
      exact hc
    exact h1.trans h2
  refine ⟨Q, hQ0, sub_eq_zero.mp (z412_sl8_cartan_dense _ fun g c hg => ?_)⟩
  rw [map_sub, charCoeff_sl8_invariant g hg, eval_comp]
  have hinv : polyMap z412CasimirPoly (sl8Wedge4Action g (cartanEmbed c)) = polyMap qPoly c := by
    funext i
    rw [polyMap, Function.comp_apply, z412CasimirPoly_sl8_invariant g hg, ← qPoly_eval]
    rfl
  rw [hinv, ← eval_comp, hQ, eval_comp]
  have hc : polyMap (cartanEmbed (X : Fin 7 → Ordered.Poly 7)) c = cartanEmbed c := by
    funext q
    simp [polyMap, cartanEmbed, Finset.sum_apply, smul_eq_mul]
  rw [hc, sub_self]

theorem charpoly_coeff_eq_zero_of_rank_le (A : Matrix (Fin 28) (Fin 28) ℂ)
    (k : ℕ) (hr : A.rank ≤ k) (m : ℕ) (hm : m < 28 - k) :
    A.charpoly.coeff m = 0 := by
  have he := LinearMap.finrank_eigenspace_le A.mulVecLin 0
  rw [Module.End.eigenspace_zero, Matrix.charpoly_mulVecLin] at he
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  unfold Matrix.rank at hr
  have h := A.charpoly.pow_rootMultiplicity_dvd 0
  rw [map_zero, sub_zero, Polynomial.X_pow_dvd_iff] at h
  exact h m (by omega)

/-! ### Flagship unconditional theorems -/

theorem z412_chevalley_image_subset (k : Fin 29) :
    polyMap z412CasimirPoly '' z412RankLocus ℂ k ⊆
    polyMap z412CasimirPoly '' z412CartanSlice k := by
  rintro y ⟨α, hα, rfl⟩
  obtain ⟨c, hc⟩ := polyMap_qPoly_surjective (polyMap z412CasimirPoly α)
  have hval : polyMap z412CasimirPoly (cartanEmbed c) = polyMap z412CasimirPoly α := by
    funext i
    have hi := congrFun hc i
    rw [polyMap, Function.comp_apply, qPoly_eval] at hi
    exact hi
  refine ⟨cartanEmbed c, ⟨c, ?_, rfl⟩, hval⟩
  change (wedgeMatrix48 (cartanEmbed c)).rank ≤ k.val
  rw [cartan_wedge_rank c]
  let Snz : Finset (Fin 28) := Finset.univ.filter fun r => cartanForms c r ≠ 0
  let Sz : Finset (Fin 28) := Finset.univ.filter fun r => cartanForms c r = 0
  have hcard : Sz.card + Snz.card = 28 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 28)))
      (p := fun r => cartanForms c r = 0)
    simpa [Sz, Snz] using h
  have hrank_prod : (wedgeMatrix48 α * contractMatrix48 α).rank ≤ k.val :=
    (Matrix.rank_mul_le_left _ _).trans hα
  have hcp_zero : ∀ m < 28 - k.val,
      ((wedgeMatrix48 (cartanEmbed c) * contractMatrix48 (cartanEmbed c)).charpoly).coeff m = 0 := by
    intro m hm
    have hm28 : m < 28 := by omega
    obtain ⟨Q, _, hQ⟩ := charCoeff_eq_aeval_casimir m hm28
    have h1 := charpoly_coeff_eq_zero_of_rank_le (wedgeMatrix48 α * contractMatrix48 α)
      k.val hrank_prod m hm
    rw [← charCoeff_eval α m, hQ, eval_comp] at h1
    rw [← charCoeff_eval (cartanEmbed c) m, hQ, eval_comp, hval]
    exact h1
  have hcp_nz :
      ((wedgeMatrix48 (cartanEmbed c) * contractMatrix48 (cartanEmbed c)).charpoly).coeff Sz.card ≠ 0 := by
    rw [charpoly_cartan]
    have hsplit : (∏ r : Fin 28, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2))) =
        Polynomial.X ^ Sz.card *
          ∏ r ∈ Snz, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)) := by
      have hdisj : Disjoint Sz Snz := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Sz ∪ Snz = Finset.univ := by
        ext r; simp [Sz, Snz, em]
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      calc (∏ r ∈ Sz, (Polynomial.X - Polynomial.C (cartanForms c r ^ 2)))
          = ∏ r ∈ Sz, Polynomial.X := by
              apply Finset.prod_congr rfl
              intro r hr
              have h0 : cartanForms c r = 0 := (Finset.mem_filter.mp hr).2
              simp [h0]
        _ = Polynomial.X ^ Sz.card := Finset.prod_const _
    rw [hsplit, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hrnz : cartanForms c r ≠ 0 := (Finset.mem_filter.mp hr).2
    simp [pow_ne_zero 2 hrnz]
  have hSz_ge : 28 - k.val ≤ Sz.card := by
    by_contra hlt
    exact hcp_nz (hcp_zero Sz.card (by omega))
  have hSnz_eq : Fintype.card {r : Fin 28 // cartanForms c r ≠ 0} = Snz.card :=
    Fintype.card_subtype _
  rw [hSnz_eq]
  omega

theorem z412_nullcone_matrix_nilpotent (α : Z412Alpha)
    (h : ∀ i : Fin 7, aeval α (z412CasimirPoly i) = 0) :
    (wedgeMatrix48 α * contractMatrix48 α) ^ 28 = 0 ∧
    (contractMatrix48 α * wedgeMatrix48 α) ^ 28 = 0 := by
  have hpm : polyMap z412CasimirPoly α = 0 := funext h
  have hcp_wc : (wedgeMatrix48 α * contractMatrix48 α).charpoly = Polynomial.X ^ 28 := by
    have hlow : ∀ m < 28, (wedgeMatrix48 α * contractMatrix48 α).charpoly.coeff m = 0 := by
      intro m hm
      obtain ⟨Q, hQ0, hQ⟩ := charCoeff_eq_aeval_casimir m hm
      rw [← charCoeff_eval α m, hQ, eval_comp, hpm, hQ0]
    have hmon := (wedgeMatrix48 α * contractMatrix48 α).charpoly_monic
    have hdeg : (wedgeMatrix48 α * contractMatrix48 α).charpoly.natDegree = 28 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    generalize (wedgeMatrix48 α * contractMatrix48 α).charpoly = P at hlow hmon hdeg ⊢
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro m
    rcases lt_trichotomy m 28 with hm | rfl | hm
    · rw [hlow m hm, Polynomial.coeff_X_pow, ite_eq_right hm.ne]
    · rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, hdeg, Polynomial.coeff_X_pow_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_X_pow,
        ite_eq_right hm.ne']
  have hcp_cw : (contractMatrix48 α * wedgeMatrix48 α).charpoly = Polynomial.X ^ 28 := by
    rw [Matrix.charpoly_mul_comm, hcp_wc]
  constructor
  · have hch := Matrix.aeval_self_charpoly (wedgeMatrix48 α * contractMatrix48 α)
    rw [hcp_wc, map_pow, Polynomial.aeval_X] at hch
    exact hch
  · have hch := Matrix.aeval_self_charpoly (contractMatrix48 α * wedgeMatrix48 α)
    rw [hcp_cw, map_pow, Polynomial.aeval_X] at hch
    exact hch


end
end FormalChemResearch.CoupledCluster.Exterior.Reflection
