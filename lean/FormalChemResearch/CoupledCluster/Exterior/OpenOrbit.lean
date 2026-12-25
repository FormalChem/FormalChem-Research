module

public import FormalChemResearch.CoupledCluster.Exterior.Dynkin

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Graded
open Cartan Chart Certificates Invariants
open Reduction hiding lo hi
open Orbit hiding lo hi
open FormalChemResearch.CoupledCluster.Exterior.Lie
open BigOperators Polynomial Topology
noncomputable section
/-- **Openness of Every `Z_{SL_8}(h)`-Orbit in `U_h`**:
For every `y ∈ g1Weight h 2` with `ad01 h hh y` surjective, its `Z_{SL_8}(h)`-orbit contains
a Euclidean neighborhood of `coordWeight2 h y` in `Weight2Idx h → ℂ`. -/
theorem orbit_mem_nhds_of_surj (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (y : g1Weight h 2) (hsurj : Function.Surjective (ad01 h hh y)) :
    {z : Weight2Idx h → ℂ | ∃ g ∈ zSL8 h, sl8Wedge4Action g y.1 = (embedWeight2 h z).1} ∈
      𝓝 (coordWeight2 h y) := by
  let d0 := Module.finrank ℂ (g0Weight h 0)
  let b0 : Module.Basis (Fin d0) ℂ (g0Weight h 0) := Module.finBasis ℂ (g0Weight h 0)
  -- Linear map `L : (Fin d0 → ℂ) → Mat8 ℂ` parametrizing `g0Weight h 0`.
  let L : (Fin d0 → ℂ) →ₗ[ℂ] Mat8 ℂ :=
    { toFun := fun v => ∑ j : Fin d0, v j • (b0 j).1
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
  have hL_mem (v : Fin d0 → ℂ) : L v ∈ g0Weight h 0 :=
    (g0Weight h 0).sum_mem fun j _ => (g0Weight h 0).smul_mem (v j) (b0 j).2
  have hL_tr (v : Fin d0 → ℂ) : (L v).trace = 0 := (hL_mem v).1
  have hL_comm (v : Fin d0 → ℂ) : L v * diagC h = diagC h * L v := by
    have hbr := ((mem_g0Weight_iff_bracket h 0 (L v)).mp (hL_mem v)).2
    rw [Int.cast_zero, zero_smul, sub_eq_zero] at hbr
    exact hbr.symm
  let L_entry (a b : Fin 8) : (Fin d0 → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => L v a b
        map_add' := fun u v => by simp [map_add]
        map_smul' := fun c v => by simp [map_smul] }
  -- Step 1: `v ↦ (1 - L v).det` has strict FDeriv `0` at `v = 0` (since `(L v).trace = 0`!).
  let detF : (Fin d0 → ℂ) → ℂ := fun v => (1 - L v).det
  have hdetF_0 : detF 0 = 1 := by simp [detF]
  have hdetF_deriv : HasStrictFDerivAt detF (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) 0 := by
    have hdet_eq : detF = fun v => ∑ σ : Equiv.Perm (Fin 8),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 8, (1 - L v) (σ i) i := by
      funext v
      dsimp only [detF]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    have hterm (σ : Equiv.Perm (Fin 8)) :
        HasStrictFDerivAt (fun v => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 8, (1 - L v) (σ i) i)
          (if σ = 1 then -∑ i : Fin 8, L_entry i i else 0) 0 := by
      have hfac (i : Fin 8) :
          HasStrictFDerivAt (fun v => (1 - L v) (σ i) i) (-L_entry (σ i) i) 0 := by
        have h1 : (fun v => (1 - L v) (σ i) i) = fun v => (1 : Mat8 ℂ) (σ i) i - L_entry (σ i) i v := by
          funext v; simp [L_entry]
        rw [h1]
        have hs := (hasStrictFDerivAt_const ((1 : Mat8 ℂ) (σ i) i) (0 : Fin d0 → ℂ)).sub
          (L_entry (σ i) i).hasStrictFDerivAt
        have hzd : (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) - L_entry (σ i) i = -L_entry (σ i) i := zero_sub _
        rwa [hzd] at hs
      have hprod := hasStrictFDerivAt_finset_prod Finset.univ
        (fun i v => (1 - L v) (σ i) i) (fun i => -L_entry (σ i) i) 0 (fun i _ => hfac i)
      have hmul := hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
      have hf_eq : (((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ∑ i : Fin 8, (∏ j ∈ Finset.univ.erase i, (1 - L 0) (σ j) j) • (-L_entry (σ i) i)) =
          (if σ = 1 then -∑ i : Fin 8, L_entry i i else 0) := by
        by_cases hσ : σ = 1
        · subst hσ
          simp only [ite_true, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul,
            Equiv.Perm.coe_one, id_eq, map_zero, sub_zero, Matrix.one_apply_eq, Finset.prod_const_one,
            Finset.sum_neg_distrib]
        · simp only [hσ, ite_false]
          have hex1 : ∃ i1 : Fin 8, σ i1 ≠ i1 := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          obtain ⟨i1, hi1⟩ := hex1
          have hi2 : σ (σ i1) ≠ σ i1 := fun h => hi1 (σ.injective h)
          have hsum0 : (∑ i : Fin 8, (∏ j ∈ Finset.univ.erase i, (1 - L 0) (σ j) j) • (-L_entry (σ i) i)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hprod0 : (∏ j ∈ Finset.univ.erase i, (1 - L 0) (σ j) j) = 0 := by
              by_cases h1 : i = i1
              · apply Finset.prod_eq_zero (i := σ i1)
                · exact Finset.mem_erase.mpr ⟨h1 ▸ hi1, Finset.mem_univ _⟩
                · simp [hi2]
              · apply Finset.prod_eq_zero (i := i1)
                · exact Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ _⟩
                · simp [hi1]
            rw [hprod0]; ext v; simp
          rw [hsum0]; ext v; simp
      rwa [hf_eq] at hmul
    have hsum := hasStrictFDerivAt_finset_sum Finset.univ _ _ 0 (fun σ _ => hterm σ)
    have hsum_eq : (∑ σ : Equiv.Perm (Fin 8), if σ = 1 then -∑ i : Fin 8, L_entry i i else 0) = 0 := by
      rw [Finset.sum_ite_eq' Finset.univ 1]
      simp only [Finset.mem_univ, ite_true]
      ext v
      have htr := hL_tr v
      simp only [_root_.zero_apply, _root_.neg_apply, FunLike.coe_sum, Finset.sum_apply,
        L_entry, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.trace] at htr
      simp only [Matrix.diag] at htr
      rw [htr, neg_zero]
    rwa [hsum_eq] at hsum
  -- Step 2: `gInv v := scaleLast (detF v)⁻¹ * (1 - L v)` has strict FDeriv `-L` at `0`!
  let scaleLast (c : ℂ) : Mat8 ℂ := diagonal (fun i => if i = 7 then c else 1)
  let gInv (v : Fin d0 → ℂ) : Mat8 ℂ := scaleLast (detF v)⁻¹ * (1 - L v)
  have hdetF_inv_deriv : HasStrictFDerivAt (fun v => (detF v)⁻¹) (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) 0 := by
    have h1 := (hasStrictDerivAt_inv (by rw [hdetF_0]; exact one_ne_zero)).hasStrictFDerivAt.comp 0 hdetF_deriv
    simpa [ContinuousLinearMap.comp_zero] using h1
  have hgInv_0 : gInv 0 = 1 := by
    simp [gInv, hdetF_0, scaleLast]
  have hgInv_entry_deriv (a b : Fin 8) :
      HasStrictFDerivAt (fun v => gInv v a b) (-L_entry a b) 0 := by
    have heq : (fun v => gInv v a b) =
        fun v => (if a = 7 then (detF v)⁻¹ else 1) * (1 - L v) a b := by
      funext v; simp [gInv, scaleLast, Matrix.diagonal_mul]
    rw [heq]
    have h1 : HasStrictFDerivAt (fun v => if a = 7 then (detF v)⁻¹ else 1) (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) 0 := by
      by_cases ha : a = 7
      · simpa [ha] using hdetF_inv_deriv
      · simpa [ha] using hasStrictFDerivAt_const (1 : ℂ) (0 : Fin d0 → ℂ)
    have h2 : HasStrictFDerivAt (fun v => (1 - L v) a b) (-L_entry a b) 0 := by
      have : (fun v => (1 - L v) a b) = fun v => (1 : Mat8 ℂ) a b - L_entry a b v := by
        funext v; simp [L_entry]
      rw [this]
      have hs := (hasStrictFDerivAt_const ((1 : Mat8 ℂ) a b) (0 : Fin d0 → ℂ)).sub
        (L_entry a b).hasStrictFDerivAt
      have hzd : (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) - L_entry a b = -L_entry a b := zero_sub _
      rwa [hzd] at hs
    have hmul := h1.mul h2
    have hval1 : (if a = 7 then (detF 0)⁻¹ else (1 : ℂ)) = 1 := by
      rw [hdetF_0, inv_one]; split_ifs <;> rfl
    have hf_eq : ((if a = 7 then (detF 0)⁻¹ else (1 : ℂ)) • (-L_entry a b) +
        (1 - L 0) a b • (0 : (Fin d0 → ℂ) →L[ℂ] ℂ)) = -L_entry a b := by
      ext v
      simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, hval1, one_smul,
        smul_zero, add_zero]
    rwa [hf_eq] at hmul
  -- Step 3: `wedge2 (gInv v) p r` has strict FDeriv `-dWedge2 (L v) p r` at `0`!
  let dW2_entry (p r : Fin 28) : (Fin d0 → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => dWedge2 (L v) p r
        map_add' := fun u v => by simp [map_add, dWedge2_add]
        map_smul' := fun c v => by simp [map_smul, dWedge2_smul] }
  have hwedge2_deriv (p r : Fin 28) :
      HasStrictFDerivAt (fun v => wedge2 (gInv v) p r) (-dW2_entry p r) 0 := by
    have heq : (fun v => wedge2 (gInv v) p r) = fun v =>
        gInv v (lo p) (lo r) * gInv v (hi p) (hi r) -
        gInv v (lo p) (hi r) * gInv v (hi p) (lo r) := by
      funext v; exact Lie.wedge2_entry (gInv v) p r
    rw [heq]
    have h1 := (hgInv_entry_deriv (lo p) (lo r)).mul (hgInv_entry_deriv (hi p) (hi r))
    have h2 := (hgInv_entry_deriv (lo p) (hi r)).mul (hgInv_entry_deriv (hi p) (lo r))
    have hsub := h1.sub h2
    have hf_eq : (gInv 0 (lo p) (lo r) • (-L_entry (hi p) (hi r)) +
          gInv 0 (hi p) (hi r) • (-L_entry (lo p) (lo r)) -
          (gInv 0 (lo p) (hi r) • (-L_entry (hi p) (lo r)) +
           gInv 0 (hi p) (lo r) • (-L_entry (lo p) (hi r)))) = -dW2_entry p r := by
      ext v
      simp only [hgInv_0, _root_.neg_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, dW2_entry, L_entry, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, dWedge2, Matrix.of_apply]
      ring
    rwa [hf_eq] at hsub
  -- Step 4: `F v q := pull4 (gInv v) y.1 q.1` has strict FDeriv `v ↦ (q ↦ sl8InfAct (L v) y.1 q.1)` at `0`!
  let F : (Fin d0 → ℂ) → (Weight2Idx h → ℂ) := fun v q => pull4 (gInv v) y.1 q.1
  let f' : (Fin d0 → ℂ) →L[ℂ] (Weight2Idx h → ℂ) :=
    ContinuousLinearMap.pi fun q =>
      LinearMap.toContinuousLinearMap
        { toFun := fun v => sl8InfAct (L v) y.1 q.1
          map_add' := fun u v => by simp [map_add, sl8InfAct_add_left]
          map_smul' := fun c v => by simp [map_smul, sl8InfAct_smul_left] }
  have hF_0 : F 0 = coordWeight2 h y := by
    funext q
    change pull4 (gInv 0) y.1 q.1 = y.1 q.1
    rw [hgInv_0]
    have h1 := congrFun (sl8Wedge4Action_one y.1) q.1
    simpa [sl8Wedge4Action] using h1
  have hF_deriv : HasStrictFDerivAt F f' 0 := by
    refine hasStrictFDerivAt_pi'.mpr fun q => ?_
    let p0 := bridgeSlot q.1.rev 0
    let p5 := bridgeSlot q.1.rev 5
    have hpull_eq : (fun v => F v q) = fun v =>
        epsilon ℂ q.1.rev *
          ∑ r : Fin 28, ∑ s : Fin 28,
            wedge2 (gInv v) r p0 * wedgeMatrix48 y.1 r s * wedge2 (gInv v) s p5 := by
      funext v
      simp only [F, pull4, p0, p5, Matrix.mul_apply, Matrix.transpose_apply]
      refine congrArg (epsilon ℂ q.1.rev * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
    rw [hpull_eq]
    have hterm (r s : Fin 28) :
        HasStrictFDerivAt
          (fun v => wedge2 (gInv v) r p0 * wedgeMatrix48 y.1 r s * wedge2 (gInv v) s p5)
          (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
           (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5) 0 := by
      have h1 := (hwedge2_deriv r p0).mul_const (wedgeMatrix48 y.1 r s)
      have h2 := h1.mul (hwedge2_deriv s p5)
      have hf_eq :
          ((wedge2 (gInv 0) r p0 * wedgeMatrix48 y.1 r s) • (-dW2_entry s p5) +
            wedge2 (gInv 0) s p5 • (wedgeMatrix48 y.1 r s • (-dW2_entry r p0))) =
          (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
           (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5) := by
        ext v
        simp only [hgInv_0, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
          _root_.neg_apply, smul_eq_mul]
        ring
      rwa [hf_eq] at h2
    have hsum1 (r : Fin 28) := hasStrictFDerivAt_finset_sum Finset.univ _ _ 0 (fun s _ => hterm r s)
    have hsum2 := hasStrictFDerivAt_finset_sum Finset.univ _ _ 0 (fun r _ => hsum1 r)
    have hsc := hsum2.const_mul (epsilon ℂ q.1.rev)
    have hf_eq :
        (epsilon ℂ q.1.rev •
            ∑ r : Fin 28, ∑ s : Fin 28,
              (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
               (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5)) =
        (ContinuousLinearMap.proj q).comp f' := by
      ext v
      change (epsilon ℂ q.1.rev •
          ∑ r : Fin 28, ∑ s : Fin 28,
            (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
             (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5)) v =
        sl8InfAct (L v) y.1 q.1
      simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, _root_.sub_apply,
        smul_eq_mul, dW2_entry, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        wedge2_one, Matrix.one_apply, sl8InfAct, hL_tr v, zero_mul, zero_sub, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, p0, p5]
      have hA : (∑ r : Fin 28, ∑ s : Fin 28,
          (-(wedgeMatrix48 y.1 r s * (if s = p5 then (1 : ℂ) else 0)) * dWedge2 (L v) r p0 -
           (if r = p0 then (1 : ℂ) else 0) * wedgeMatrix48 y.1 r s * dWedge2 (L v) s p5)) =
          -((∑ r : Fin 28, dWedge2 (L v) r p0 * wedgeMatrix48 y.1 r p5) +
            ∑ s : Fin 28, wedgeMatrix48 y.1 p0 s * dWedge2 (L v) s p5) := by
        simp only [Finset.sum_sub_distrib]
        have hL1 : (∑ r : Fin 28, ∑ s : Fin 28,
            -(wedgeMatrix48 y.1 r s * (if s = p5 then (1 : ℂ) else 0)) * dWedge2 (L v) r p0) =
            -(∑ r : Fin 28, dWedge2 (L v) r p0 * wedgeMatrix48 y.1 r p5) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single p5]
          · simp [mul_comm]
          · intro s _ hs; simp [hs]
          · simp
        have hL2 : (∑ r : Fin 28, ∑ s : Fin 28,
            (if r = p0 then (1 : ℂ) else 0) * wedgeMatrix48 y.1 r s * dWedge2 (L v) s p5) =
            ∑ s : Fin 28, wedgeMatrix48 y.1 p0 s * dWedge2 (L v) s p5 := by
          rw [Finset.sum_eq_single p0]
          · refine Finset.sum_congr rfl fun s _ => by simp
          · intro r _ hr; refine Finset.sum_eq_zero fun s _ => by simp [hr]
          · simp
        rw [hL1, hL2]; ring
      rw [hA]; ring
    rwa [hf_eq] at hsc
  -- Step 5: `f'` is surjective since `ad01 h hh y` is surjective!
  have hf'_surj : f'.range = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨X, hX⟩ := hsurj (embedWeight2 h w)
    refine ⟨fun j => b0.repr X j, ?_⟩
    funext q
    have hLX : L (fun j => b0.repr X j) = X.1 := by
      have hval := congrArg Subtype.val (b0.sum_repr X)
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      exact hval
    have hq := congrFun (congrArg Subtype.val hX) q.1
    change sl8InfAct (L (fun j => b0.repr X j)) y.1 q.1 = w q
    rw [hLX]
    simpa [ad01, embedWeight2, q.2] using hq
  -- Step 6: Apply `HasStrictFDerivAt.map_nhds_eq_of_surj`!
  have hmap : Filter.map F (𝓝 (0 : Fin d0 → ℂ)) = 𝓝 (coordWeight2 h y) := by
    rw [← hF_0]
    exact hF_deriv.map_nhds_eq_of_surj hf'_surj
  -- Neighborhood `V = {v | detF v ≠ 0} ∈ 𝓝 0` maps into the `Z_{SL_8}(h)`-orbit!
  let V : Set (Fin d0 → ℂ) := {v | detF v ≠ 0}
  have hV_nhds : V ∈ 𝓝 (0 : Fin d0 → ℂ) := by
    have hcont : ContinuousAt detF 0 := hdetF_deriv.hasFDerivAt.continuousAt
    have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact hcont.preimage_mem_nhds (hopen.mem_nhds (by rw [hdetF_0]; exact one_ne_zero))
  have hFV_nhds : F '' V ∈ 𝓝 (coordWeight2 h y) := by
    rw [← hmap]
    exact Filter.image_mem_map hV_nhds
  refine Filter.mem_of_superset hFV_nhds ?_
  rintro z ⟨v, hv, rfl⟩
  have hgInv_det : (gInv v).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ i : Fin 8, if i = 7 then (detF v)⁻¹ else (1 : ℂ)) = (detF v)⁻¹ := by
      rw [Finset.prod_eq_single 7]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [hprod, inv_mul_cancel₀ hv]
  have hgInv_comm : gInv v * diagC h = diagC h * gInv v := by
    have hsc_comm : scaleLast (detF v)⁻¹ * diagC h = diagC h * scaleLast (detF v)⁻¹ := by
      simp only [scaleLast, diagC, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    have h1L_comm : (1 - L v) * diagC h = diagC h * (1 - L v) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hL_comm v]
    calc
      scaleLast (detF v)⁻¹ * (1 - L v) * diagC h
        = scaleLast (detF v)⁻¹ * ((1 - L v) * diagC h) := Matrix.mul_assoc _ _ _
      _ = scaleLast (detF v)⁻¹ * (diagC h * (1 - L v)) := by rw [h1L_comm]
      _ = (scaleLast (detF v)⁻¹ * diagC h) * (1 - L v) := (Matrix.mul_assoc _ _ _).symm
      _ = (diagC h * scaleLast (detF v)⁻¹) * (1 - L v) := by rw [hsc_comm]
      _ = diagC h * (scaleLast (detF v)⁻¹ * (1 - L v)) := Matrix.mul_assoc _ _ _
  let g : Mat8 ℂ := (gInv v)⁻¹
  have hg_det : g.det = 1 := by rw [Matrix.det_nonsing_inv, hgInv_det, Ring.inverse_one]
  have hginv : g⁻¹ = gInv v := Matrix.nonsing_inv_nonsing_inv (gInv v) (hgInv_det ▸ isUnit_one)
  have hg_comm : g * diagC h = diagC h * g := by
    have hu : IsUnit (gInv v).det := hgInv_det ▸ isUnit_one
    calc
      g * diagC h = g * (diagC h * (gInv v * g)) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = g * ((diagC h * gInv v) * g) := by simp only [Matrix.mul_assoc]
      _ = g * ((gInv v * diagC h) * g) := by rw [hgInv_comm]
      _ = (g * gInv v) * (diagC h * g) := by simp only [Matrix.mul_assoc]
      _ = diagC h * g := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hact_mem : sl8Wedge4Action g y.1 ∈ g1Weight h 2 :=
    sl8Wedge4Action_mem_g1Weight hh ⟨hg_det, hg_comm⟩ y.2
  have hact_eq : sl8Wedge4Action g y.1 = pull4 (gInv v) y.1 := by
    rw [sl8Wedge4Action, hg_det, one_smul, hginv]
  refine ⟨g, ⟨hg_det, hg_comm⟩, ?_⟩
  funext q
  by_cases hq : (∑ i : Fin 4, h (bridgeRowDigit q i)) = 2
  · simp only [embedWeight2, hq, dite_true, F, hact_eq]
  · simp only [embedWeight2, hq, dite_false]
    exact hact_mem q (by simpa using hq)

/-- **Path-Connectedness of the Surjective Locus `U_h`**:
For any `x, y ∈ g1Weight h 2` with `ad01 h hh x` and `ad01 h hh y` both surjective, there is a
continuous path `γ : ℝ → Weight2Idx h → ℂ` from `coordWeight2 h x` to `coordWeight2 h y` staying
inside `U_h` for all `t ∈ [0, 1]`. -/
theorem exists_path_in_surj_locus (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (x y : g1Weight h 2)
    (hx : Function.Surjective (ad01 h hh x))
    (hy : Function.Surjective (ad01 h hh y)) :
    ∃ γ : ℝ → Weight2Idx h → ℂ,
      Continuous γ ∧
      γ 0 = coordWeight2 h x ∧
      γ 1 = coordWeight2 h y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (ad01 h hh (embedWeight2 h (γ t))) := by
  let d0 := Module.finrank ℂ (g0Weight h 0)
  let b0 : Module.Basis (Fin d0) ℂ (g0Weight h 0) := Module.finBasis ℂ (g0Weight h 0)
  let M (z : g1Weight h 2) : Matrix (Weight2Idx h) (Fin d0) ℂ :=
    Matrix.of fun q j => (ad01 h hh z (b0 j)).1 q.1
  -- Extract maximal nonsingular column submatrices at `x` and `y`!
  have hfind_cols (z : g1Weight h 2) (hz : Function.Surjective (ad01 h hh z)) :
      ∃ col : Weight2Idx h → Fin d0, ((M z).submatrix id col).det ≠ 0 := by
    let S : Set (Weight2Idx h → ℂ) := Set.range (fun j : Fin d0 => (M z).col j)
    have hSspan : Submodule.span ℂ S = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨X, hX⟩ := hz (embedWeight2 h w)
      have hw : w = ∑ j : Fin d0, b0.repr X j • (M z).col j := by
        funext q
        have h1 : ad01 h hh z X = ∑ j : Fin d0, b0.repr X j • ad01 h hh z (b0 j) := by
          conv_lhs => rw [← b0.sum_repr X]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
        have hq := congrFun (congrArg Subtype.val (h1.symm.trans hX)) q.1
        simpa [M, embedWeight2, q.2, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hq.symm
      rw [hw]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ S
    have hBtop : Submodule.span ℂ B = ⊤ := by rw [hBspan, hSspan]
    let bB : Module.Basis B ℂ (Weight2Idx h → ℂ) :=
      Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact le_of_eq hBtop.symm)
    have hBfin : Finite B := Module.Finite.finite_basis bB
    let _ : Fintype B := Fintype.ofFinite B
    have hcard : Fintype.card B = Fintype.card (Weight2Idx h) := by
      have h1 := Module.finrank_eq_card_basis bB
      rw [Module.finrank_fintype_fun_eq_card] at h1
      exact h1.symm
    let eB : Weight2Idx h ≃ B := Fintype.equivOfCardEq hcard.symm
    have hpick : ∀ q : Weight2Idx h, ∃ j : Fin d0, (M z).col j = (eB q).1 := fun q => hBS (eB q).2
    choose col hcol using hpick
    refine ⟨col, ?_⟩
    have hli_col : LinearIndependent ℂ ((M z).submatrix id col).col := by
      have hcol_eq : ((M z).submatrix id col).col = fun q => bB (eB q) := by
        funext q r
        have := congrFun (hcol q) r
        simpa [Matrix.col_apply, bB] using this
      rw [hcol_eq]
      exact bB.linearIndependent.comp eB eB.injective
    have hu : IsUnit ((M z).submatrix id col) :=
      (Matrix.linearIndependent_col_iff_isUnit (A := (M z).submatrix id col)).mp hli_col
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨colx, hdetx⟩ := hfind_cols x hx
  obtain ⟨coly, hdety⟩ := hfind_cols y hy
  -- Polynomial determinants along the complex line `L(t) = (1 - t) • x + t • y`!
  let Mline (col : Weight2Idx h → Fin d0) : Matrix (Weight2Idx h) (Weight2Idx h) (Polynomial ℂ) :=
    Matrix.of fun q r =>
      Polynomial.C ((M x) q (col r)) * (1 - Polynomial.X) +
      Polynomial.C ((M y) q (col r)) * Polynomial.X
  let Px : Polynomial ℂ := (Mline colx).det
  let Py : Polynomial ℂ := (Mline coly).det
  have hM_comb (t : ℂ) (q : Weight2Idx h) (j : Fin d0) :
      M ((1 - t) • x + t • y) q j = (1 - t) * M x q j + t * M y q j := by
    simp only [M, Matrix.of_apply, ad01, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_add, SetLike.val_smul, sl8InfAct_add_right, sl8InfAct_smul_right,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hP_eval (col : Weight2Idx h → Fin d0) (t : ℂ) :
      (Mline col).det.eval t = ((M ((1 - t) • x + t • y)).submatrix id col).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext q r
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, Mline,
      Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Matrix.submatrix_apply, id_eq,
      hM_comb]
    ring
  have hPx0 : Px.eval 0 ≠ 0 := by
    rw [hP_eval colx 0]; simpa using hdetx
  have hPy1 : Py.eval 1 ≠ 0 := by
    rw [hP_eval coly 1]; simpa using hdety
  have hPx_ne : Px ≠ 0 := fun hz => hPx0 (by rw [hz, Polynomial.eval_zero])
  -- Common zero set `B ⊆ Px.roots.toFinset` omits `0` and `1`!
  let B : Finset ℂ := Px.roots.toFinset.filter fun z => Py.eval z = 0
  have hB_not0 : (0 : ℂ) ∉ B := by
    intro h0
    have hr := (Polynomial.mem_roots hPx_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h0).1)
    exact hPx0 hr
  have hB_not1 : (1 : ℂ) ∉ B := by
    intro h1
    exact hPy1 (Finset.mem_filter.mp h1).2
  -- Explicit real apex height `r > 0` avoiding every point of `B` on the two-segment broken line!
  let r : ℝ := 1 + ∑ b ∈ B, (|b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|))
  have hr_pos : 0 < r := by
    have hnn : 0 ≤ ∑ b ∈ B, (|b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|)) :=
      Finset.sum_nonneg fun b _ => add_nonneg
        (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
        (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
    linarith
  let apex : ℂ := ⟨1 / 2, r⟩
  let c : ℝ → ℂ := fun t =>
    if t ≤ (1 / 2 : ℝ) then ((2 * t : ℝ) : ℂ) * apex
    else ((2 - 2 * t : ℝ) : ℂ) * apex + ((2 * t - 1 : ℝ) : ℂ) * 1
  have hc_cont : Continuous c := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        continuous_const).add ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).mul continuous_const)
    · intro t ht
      rw [ht]; norm_num
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 1 := by
    simp [c]; norm_num
  have hc_avoids : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∉ B := by
    intro t ht hmem
    have hle_b : |((c t).im)| / (2 * |((c t).re)|) + |((c t).im)| / (2 * |1 - ((c t).re)|) < r := by
      have hterm : |((c t).im)| / (2 * |((c t).re)|) + |((c t).im)| / (2 * |1 - ((c t).re)|) ≤
          ∑ b ∈ B, (|b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|)) :=
        Finset.single_le_sum (f := fun b : ℂ => |b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|))
          (fun b _ => add_nonneg
            (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
            (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))) hmem
      linarith
    by_cases hhalf : t ≤ (1 / 2 : ℝ)
    · have hct : c t = ((2 * t : ℝ) : ℂ) * apex := by simp only [c, hhalf, ite_true]
      have ht_pos : 0 < t := by
        rcases lt_or_eq_of_le ht.1 with hlt | heq
        · exact hlt
        · rw [← heq, hc0] at hmem; exact (hB_not0 hmem).elim
      have hre : (c t).re = t := by
        rw [hct]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, apex]; ring
      have him : (c t).im = 2 * t * r := by
        rw [hct]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, apex]; ring
      have hratio : |(c t).im| / (2 * |(c t).re|) = r := by
        rw [hre, him, abs_of_pos ht_pos, abs_of_pos (mul_pos (mul_pos (by norm_num) ht_pos) hr_pos)]
        field_simp [ht_pos.ne']
      have hnn2 : 0 ≤ |(c t).im| / (2 * |1 - (c t).re|) :=
        div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      linarith
    · have hct : c t = ((2 - 2 * t : ℝ) : ℂ) * apex + ((2 * t - 1 : ℝ) : ℂ) * 1 := by
        simp only [c, hhalf, ite_false]
      have ht_lt : t < 1 := by
        rcases lt_or_eq_of_le ht.2 with hlt | heq
        · exact hlt
        · rw [heq, hc1] at hmem; exact (hB_not1 hmem).elim
      have hre : (c t).re = t := by
        rw [hct]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, apex]; ring
      have him : (c t).im = 2 * (1 - t) * r := by
        rw [hct]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, apex]; ring
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
      have hratio : |(c t).im| / (2 * |1 - (c t).re|) = r := by
        rw [hre, him, abs_of_pos h1mt, abs_of_pos (mul_pos (mul_pos (by norm_num) h1mt) hr_pos)]
        field_simp [h1mt.ne']
      have hnn1 : 0 ≤ |(c t).im| / (2 * |(c t).re|) :=
        div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      linarith
  let γ : ℝ → Weight2Idx h → ℂ :=
    fun t => coordWeight2 h ((1 - c t) • x + c t • y)
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun q => ?_
    have hq : (fun t => γ t q) = fun t => (1 - c t) * x.1 q.1 + c t * y.1 q.1 := by
      funext t; simp [γ, coordWeight2]
    rw [hq]
    exact ((continuous_const.sub hc_cont).mul continuous_const).add (hc_cont.mul continuous_const)
  refine ⟨γ, hγ_cont, ?_, ?_, ?_⟩
  · simp [γ, hc0]
  · simp [γ, hc1]
  · intro t ht
    have hnotB := hc_avoids t ht
    have hnz : Px.eval (c t) ≠ 0 ∨ Py.eval (c t) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnotB
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPx_ne).mpr hall.1),
        hall.2⟩
    have hsurj_of_det (col : Weight2Idx h → Fin d0)
        (hdet : ((M ((1 - c t) • x + c t • y)).submatrix id col).det ≠ 0) :
        Function.Surjective (ad01 h hh ((1 - c t) • x + c t • y)) := by
      intro w
      let A := (M ((1 - c t) • x + c t • y)).submatrix id col
      have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      let u : Weight2Idx h → ℂ := A⁻¹ *ᵥ coordWeight2 h w
      let X : g0Weight h 0 := ∑ r : Weight2Idx h, u r • b0 (col r)
      refine ⟨X, ?_⟩
      rw [← embed_coordWeight2 h (ad01 h hh _ X), ← embed_coordWeight2 h w]
      congr 1; funext q
      have h1 : coordWeight2 h (ad01 h hh ((1 - c t) • x + c t • y) X) q = (A *ᵥ u) q := by
        simp only [X, map_sum, map_smul, coordWeight2, Submodule.coe_sum, SetLike.val_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, A,
          Matrix.submatrix_apply, id_eq, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [h1]
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
    rw [show embedWeight2 h (γ t) = (1 - c t) • x + c t • y from embed_coordWeight2 h _]
    rcases hnz with h1 | h2
    · rw [hP_eval colx (c t)] at h1; exact hsurj_of_det colx h1
    · rw [hP_eval coly (c t)] at h2; exact hsurj_of_det coly h2

/-- **Euclidean Open-Orbit Uniqueness (`graded_open_orbit_unique`)**:
For any rational Cartan vector `h` (`∑ a, h a = 0`), the surjective locus
`U_h = {α ∈ g1Weight h 2 | ad(α) : g0Weight h 0 → g1Weight h 2 is surjective}`
is a **Matrix.single `Z_{SL_8}(h)`-orbit**! -/
theorem graded_open_orbit_unique (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (α β : Z412Alpha) (hα : α ∈ g1Weight h 2) (hβ : β ∈ g1Weight h 2)
    (hsurjα : Function.Surjective (ad01 h hh ⟨α, hα⟩))
    (hsurjβ : Function.Surjective (ad01 h hh ⟨β, hβ⟩)) :
    ∃ g : Mat8 ℂ, g.det = 1 ∧ g * diagC h = diagC h * g ∧ sl8Wedge4Action g α = β := by
  -- Helper: `zSL8 h` is a subgroup (closed under `1`, `*`, `⁻¹`) and `sl8Wedge4Action` is a group action!
  have hzSL8_mul {g1 g2 : Mat8 ℂ} (h1 : g1 ∈ zSL8 h) (h2 : g2 ∈ zSL8 h) :
      g1 * g2 ∈ zSL8 h := by
    refine ⟨by rw [Matrix.det_mul, h1.1, h2.1, mul_one], ?_⟩
    calc
      g1 * g2 * diagC h = g1 * (g2 * diagC h) := Matrix.mul_assoc _ _ _
      _ = g1 * (diagC h * g2) := by rw [h2.2]
      _ = (g1 * diagC h) * g2 := (Matrix.mul_assoc _ _ _).symm
      _ = (diagC h * g1) * g2 := by rw [h1.2]
      _ = diagC h * (g1 * g2) := Matrix.mul_assoc _ _ _
  have hzSL8_inv {g : Mat8 ℂ} (hg : g ∈ zSL8 h) : g⁻¹ ∈ zSL8 h := by
    have hu : IsUnit g.det := hg.1 ▸ isUnit_one
    refine ⟨by rw [Matrix.det_nonsing_inv, hg.1, Ring.inverse_one], ?_⟩
    calc
      g⁻¹ * diagC h = g⁻¹ * (diagC h * (g * g⁻¹)) := by rw [Matrix.mul_nonsing_inv g hu, Matrix.mul_one]
      _ = g⁻¹ * ((diagC h * g) * g⁻¹) := by simp only [Matrix.mul_assoc]
      _ = g⁻¹ * ((g * diagC h) * g⁻¹) := by rw [hg.2]
      _ = (g⁻¹ * g) * (diagC h * g⁻¹) := by simp only [Matrix.mul_assoc]
      _ = diagC h * g⁻¹ := by rw [Matrix.nonsing_inv_mul g hu, Matrix.one_mul]
  have hact_mul {g1 g2 : Mat8 ℂ} (h1 : g1.det = 1) (h2 : g2.det = 1) (x : Z412Alpha) :
      sl8Wedge4Action (g1 * g2) x = sl8Wedge4Action g1 (sl8Wedge4Action g2 x) := by
    apply phi1_injective
    have hg12 : (g1 * g2).det = 1 := by rw [Matrix.det_mul, h1, h2, mul_one]
    have hge_mul (A B : Mat8 ℂ) (hA : A.det = 1) (hB : B.det = 1) :
        groupEmb56 (A * B) = groupEmb56 A * groupEmb56 B := by
      simp only [groupEmb56, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        wedge2_mul, Matrix.mul_inv_rev, ← transpose_mul]
    rw [← groupEmb56_conj_phi1 (g1 * g2) hg12 x, ← groupEmb56_conj_phi1 g1 h1,
      ← groupEmb56_conj_phi1 g2 h2 x, hge_mul g1 g2 h1 h2, Matrix.mul_inv_rev,
      hge_mul g2⁻¹ g1⁻¹ (by rw [Matrix.det_nonsing_inv, h2, Ring.inverse_one])
        (by rw [Matrix.det_nonsing_inv, h1, Ring.inverse_one])]
    simp only [Matrix.mul_assoc]
  -- Orbit of `z : Weight2Idx h → ℂ` in `Weight2Idx h → ℂ`
  let orbit (z : Weight2Idx h → ℂ) : Set (Weight2Idx h → ℂ) :=
    {w | ∃ g ∈ zSL8 h, sl8Wedge4Action g (embedWeight2 h z).1 = (embedWeight2 h w).1}
  have horb_self (z : Weight2Idx h → ℂ) : z ∈ orbit z :=
    ⟨1, ⟨Matrix.det_one, by simp⟩, sl8Wedge4Action_one _⟩
  have horb_symm {z1 z2 : Weight2Idx h → ℂ} (h12 : z2 ∈ orbit z1) : z1 ∈ orbit z2 := by
    obtain ⟨g, hg, hact⟩ := h12
    refine ⟨g⁻¹, hzSL8_inv hg, ?_⟩
    rw [← hact, ← hact_mul (hzSL8_inv hg).1 hg.1,
      Matrix.nonsing_inv_mul g (hg.1 ▸ isUnit_one), sl8Wedge4Action_one]
  have horb_trans {z1 z2 z3 : Weight2Idx h → ℂ} (h12 : z2 ∈ orbit z1) (h23 : z3 ∈ orbit z2) :
      z3 ∈ orbit z1 := by
    obtain ⟨g1, hg1, hact1⟩ := h12
    obtain ⟨g2, hg2, hact2⟩ := h23
    exact ⟨g2 * g1, hzSL8_mul hg2 hg1, by rw [hact_mul hg2.1 hg1.1, hact1, hact2]⟩
  -- Every orbit of a surjective point is open!
  have horb_isOpen (z : Weight2Idx h → ℂ)
      (hz : Function.Surjective (ad01 h hh (embedWeight2 h z))) :
      IsOpen (orbit z) := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨g, hg, hact⟩ := hw
    -- Surjectivity transfers along `g ∈ zSL8 h`!
    have hw_surj : Function.Surjective (ad01 h hh (embedWeight2 h w)) := by
      intro u
      have hu' : sl8Wedge4Action g⁻¹ u.1 ∈ g1Weight h 2 :=
        sl8Wedge4Action_mem_g1Weight hh (hzSL8_inv hg) u.2
      obtain ⟨X, hX⟩ := hz ⟨sl8Wedge4Action g⁻¹ u.1, hu'⟩
      have hXg : g * X.1 * g⁻¹ ∈ g0Weight h 0 := by
        rw [mem_g0Weight_iff_bracket]
        have hXbr := ((mem_g0Weight_iff_bracket h 0 X.1).mp X.2).2
        rw [Int.cast_zero, zero_smul, sub_eq_zero] at hXbr
        refine ⟨?_, ?_⟩
        · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul g (hg.1 ▸ isUnit_one),
            Matrix.one_mul, X.2.1]
        · rw [Int.cast_zero, zero_smul, sub_eq_zero]
          calc
            diagC h * (g * X.1 * g⁻¹) = (diagC h * g) * X.1 * g⁻¹ := by simp only [Matrix.mul_assoc]
            _ = (g * diagC h) * X.1 * g⁻¹ := by rw [hg.2]
            _ = g * (diagC h * X.1) * g⁻¹ := by simp only [Matrix.mul_assoc]
            _ = g * (X.1 * diagC h) * g⁻¹ := by rw [hXbr]
            _ = g * X.1 * (diagC h * g⁻¹) := by simp only [Matrix.mul_assoc]
            _ = g * X.1 * (g⁻¹ * diagC h) := by rw [(hzSL8_inv hg).2]
            _ = g * X.1 * g⁻¹ * diagC h := by simp only [Matrix.mul_assoc]
      refine ⟨⟨g * X.1 * g⁻¹, hXg⟩, ?_⟩
      apply Subtype.ext; apply phi1_injective
      change phi1 (sl8InfAct (g * X.1 * g⁻¹) (embedWeight2 h w).1) = phi1 u.1
      rw [← bracket_phi0_phi1 _ hXg.1, ← hact, ← groupEmb56_conj_phi0 g hg.1 X.1,
        ← groupEmb56_conj_phi1 g hg.1]
      have hG2 := groupEmb56_inv_mul g hg.1
      have hbr_conj : (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹) *
            (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) -
          (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) *
            (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹) =
          groupEmb56 g * (phi0 X.1 * phi1 (embedWeight2 h z).1 -
            phi1 (embedWeight2 h z).1 * phi0 X.1) * groupEmb56 g⁻¹ := by
        have h1 : groupEmb56 g⁻¹ * groupEmb56 g = 1 := hG2
        calc
          (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹) *
              (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) -
          (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) *
              (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹)
            = groupEmb56 g * phi0 X.1 * (groupEmb56 g⁻¹ * groupEmb56 g) *
                phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹ -
              groupEmb56 g * phi1 (embedWeight2 h z).1 * (groupEmb56 g⁻¹ * groupEmb56 g) *
                phi0 X.1 * groupEmb56 g⁻¹ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hbr_conj, bracket_phi0_phi1 X.1 X.2.1, groupEmb56_conj_phi1 g hg.1]
      have hX_val : sl8InfAct X.1 (embedWeight2 h z).1 = sl8Wedge4Action g⁻¹ u.1 :=
        congrArg Subtype.val hX
      rw [hX_val, ← hact_mul hg.1 (hzSL8_inv hg).1,
        Matrix.mul_nonsing_inv g (hg.1 ▸ isUnit_one), sl8Wedge4Action_one]
    have hnhds := orbit_mem_nhds_of_surj h hh (embedWeight2 h w) hw_surj
    rw [coord_embedWeight2] at hnhds
    exact Filter.mem_of_superset hnhds fun v hv => horb_trans ⟨g, hg, hact⟩ hv
  -- Join `coordWeight2 h ⟨α, hα⟩` to `coordWeight2 h ⟨β, hβ⟩` by a path `γ` in `U_h`!
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_surj⟩ :=
    exists_path_in_surj_locus h hh ⟨α, hα⟩ ⟨β, hβ⟩ hsurjα hsurjβ
  let zα := coordWeight2 h ⟨α, hα⟩
  let zβ := coordWeight2 h ⟨β, hβ⟩
  let U1 : Set ℝ := γ ⁻¹' orbit zα
  let U2 : Set ℝ := γ ⁻¹' (⋃ z ∈ {z : Weight2Idx h → ℂ |
    Function.Surjective (ad01 h hh (embedWeight2 h z)) ∧ z ∉ orbit zα}, orbit z)
  have hU1_open : IsOpen U1 :=
    (horb_isOpen zα (by rw [embed_coordWeight2]; exact hsurjα)).preimage hγ_cont
  have hU2_open : IsOpen U2 := by
    apply IsOpen.preimage hγ_cont
    apply isOpen_biUnion
    intro z hz
    exact horb_isOpen z hz.1
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U1 ∪ U2 := by
    intro t ht
    by_cases hmem : γ t ∈ orbit zα
    · exact Or.inl hmem
    · refine Or.inr ?_
      exact Set.mem_iUnion₂.mpr ⟨γ t, ⟨hγ_surj t ht, hmem⟩, horb_self (γ t)⟩
  have hdisj : Set.Icc (0 : ℝ) 1 ∩ (U1 ∩ U2) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    obtain ⟨z, ⟨_, hz_not⟩, htz⟩ := Set.mem_iUnion₂.mp h2
    exact hz_not (horb_trans h1 (horb_symm htz))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U1 := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change γ 0 ∈ orbit zα
    rw [hγ0]; exact horb_self zα
  have hnot_inter : ¬(Set.Icc (0 : ℝ) 1 ∩ U2).Nonempty := by
    intro hne2
    have hpre : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
    have hne := hpre U1 U2 hU1_open hU2_open hIcc_sub ⟨0, h0_mem⟩ hne2
    obtain ⟨t, ht⟩ := hne
    have : t ∈ Set.Icc (0 : ℝ) 1 ∩ (U1 ∩ U2) := ⟨ht.1, ht.2⟩
    rw [hdisj] at this
    exact this
  have h1_mem : (1 : ℝ) ∈ U1 := by
    rcases hIcc_sub ⟨zero_le_one, le_rfl⟩ with h1 | h2
    · exact h1
    · exact (hnot_inter ⟨1, ⟨⟨zero_le_one, le_rfl⟩, h2⟩⟩).elim
  have hβ_orb : zβ ∈ orbit zα := by
    change coordWeight2 h ⟨β, hβ⟩ ∈ orbit zα
    rw [← hγ1]; exact h1_mem
  obtain ⟨g, hg, hact⟩ := hβ_orb
  rw [embed_coordWeight2, embed_coordWeight2] at hact
  exact ⟨g, hg.1, hg.2, hact⟩


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
