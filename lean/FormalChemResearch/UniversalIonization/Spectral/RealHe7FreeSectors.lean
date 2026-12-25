module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriSectors
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Remove

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



theorem triProj_mass_zero (Z : ℕ) (hZ : 1 ≤ Z) (u : TriH) :
    ‖v3 (P₃ Z 0 u)‖^2 = ‖(putOrb (hyd1s Z)).adjoint (v3 u)‖^2 := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  rw [P₃_val,projL_zero,norm_sq_eq_re_inner (𝕜 := ℂ),putOrb_inner,
    he_inner_one (hyd1s_norm_sq hz),one_mul,norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem one3_gap_zero (Z : ℕ) (hZ : 1 ≤ Z) (u : TriH) :
    -((Z:ℝ)^2/8) * ‖v3 u‖^2 ≤ (one3 Z 0 u u).re +
      3*(Z:ℝ)^2/8 * ‖v3 (P₃ Z 0 u)‖^2 := by
  let m (v : TriL) (p : X) := ∫ x : Space, ‖v (triJoin (x,p))‖^2
  have hi (v : TriL) : Integrable (fun p : Space × X => ‖v (triJoin p)‖^2)
      (volume.prod volume) := ((Lp.memLp v).comp_measurePreserving triJoin_mp).norm.integrable_sq
  have hm (v : TriL) : Integrable (m v) := (hi v).integral_prod_right
  have hv (v : TriL) : (∫ p, m v p) = ‖v‖^2 := by
    rw [lp_norm_sq]
    exact (integral_prod_symm _ (hi v)).symm.trans
      (triJoin_mp.integral_comp triJoin.toHomeomorph.measurableEmbedding (fun x => ‖v x‖^2))
  let c := (putOrb (hyd1s Z)).adjoint (v3 u)
  let k := fun a => m (triGrad 0 a u)
  let n := m (triNuc 0 u)
  have hs : Integrable (fun p => ∑ a, k a p) :=
    integrable_finsetSum Finset.univ (fun a _ => hm _)
  have hn : Integrable n := hm _
  have hc := (Lp.memLp c).norm.integrable_sq
  have hna : ∀ᵐ p : X, ∀ᵐ x : Space,
      triNuc 0 u (triJoin (x,p)) = v3 u (triJoin (x,p)) / (Real.sqrt ‖x‖ : ℂ) := by
    apply Measure.ae_ae_of_ae_prod (p := fun y : X × Space => triNuc 0 u (triFlip y) =
      v3 u (triFlip y) / (Real.sqrt ‖y.2‖ : ℂ))
    filter_upwards [triFlip_mp.quasiMeasurePreserving.ae (triNuc_ae 0 u)] with y hy
    rw [show triFlip y = triJoin (y.2,y.1) from rfl,triJoin_zero] at hy
    exact hy
  have hb : ∀ᵐ p, -((Z:ℝ)^2/8) * m (v3 u) p ≤
      (∑ a, k a p)/2 - Z * n p + 3*(Z:ℝ)^2/8 * ‖c p‖^2 := by
    filter_upwards [slice_block (d := sectorDirections 3) spaceDirections triJoin triJoin_mp
      (fun a => (0,a)) triJoin_left u,putOrb_adj_ae (hyd1s Z) (v3 u),hna] with p hp hw hn'
    obtain ⟨f,hf,hd⟩ := hp
    have he : m (v3 u) p = ‖v1 f‖^2 := by
      rw [lp_norm_sq]
      exact integral_congr_ae (hf.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx.symm)
    have hg : (∑ a, k a p) = gradSq f := by
      apply Finset.sum_congr rfl
      intro a _
      rw [lp_norm_sq]
      exact integral_congr_ae ((hd a).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx.symm)
    have hw' : c p = ⟪hyd1s Z,v1 f⟫_ℂ := by
      rw [orb_inner]
      exact hw.trans (integral_congr_ae (hf.mono fun x hx => congrArg (star (hyd1s Z x) * ·) hx.symm))
    have hn'' : n p = nuc1 (v1 f) := by
      apply integral_congr_ae
      filter_upwards [hf,hn'] with x hx hy
      rw [hy,show v1 f x = v3 u (triJoin (x,p)) from hx,norm_div,Complex.norm_real,
        Real.norm_eq_abs,div_pow,sq_abs,Real.sq_sqrt (norm_nonneg _)]
    rw [he,hg,hw',hn'']
    exact orb_gap_nat Z hZ f
  have hk := hs.div_const 2
  have H := integral_mono_ae ((hm (v3 u)).const_mul (-((Z:ℝ)^2/8)))
    ((hk.sub (hn.const_mul (Z:ℝ))).add (hc.const_mul (3*(Z:ℝ)^2/8))) hb
  rw [integral_add' (hk.sub (hn.const_mul (Z:ℝ))) (hc.const_mul (3*(Z:ℝ)^2/8)),
    integral_sub' hk (hn.const_mul (Z:ℝ))] at H
  simp only [integral_const_mul,integral_div,integral_finsetSum _ (fun a _ => hm (triGrad 0 a u)),
    k,n,hv,← lp_norm_sq] at H
  rw [one3_self,triProj_mass_zero Z hZ]
  exact H

theorem one3_gap (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (u : TriH) :
    -((Z:ℝ)^2/8) * ‖v3 u‖^2 ≤ (one3 Z i u u).re +
      3*(Z:ℝ)^2/8 * ‖v3 (P₃ Z i u)‖^2 := by
  have h := one3_gap_zero Z hZ (triPerm (flip3 i) u)
  rwa [← turn_P₃,triPerm_norm,triPerm_norm,one3_turn_zero] at h

theorem free_sectors (Z : ℕ) (hZ : 1 ≤ Z) (η : TriH) :
    -(3*(Z:ℝ)^2/8) * ‖v3 η‖^2 - 3*(Z:ℝ)^2/8 * (∑ i, ‖v3 (P₃ Z i η)‖^2) ≤
      qZ Z η + E Z 2 * ‖v3 η‖^2 - ∑ i, pairW i η := by
  rw [← free3_eq,free3,Complex.re_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one3_gap Z hZ i η)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith only [h]

theorem occN_sector (Z : ℕ) (hZ : 1 ≤ Z) {η : TriH} (hη : alt η) (n : Fin 3) :
    occN Z (occ Z n.val η) = (n.val:ℂ) • occ Z n.val η := by
  fin_cases n
  · simpa using occN_zero Z hZ hη
  · simpa using occN_one Z hZ hη
  · simpa [two_smul] using occN_two Z hZ hη

theorem sector_projection_sum (Z : ℕ) (hZ : 1 ≤ Z) {η : TriH} (hη : alt η) (n : Fin 3) :
    (∑ i, ‖v3 (P₃ Z i (occ Z n.val η))‖^2) = n.val * ‖v3 (occ Z n.val η)‖^2 := by
  rw [occ_mass_proj Z hZ,occN_sector Z hZ hη n,v3_smul,inner_smul_right,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul,← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]

theorem free_sector (Z : ℕ) (hZ : 1 ≤ Z) {η : TriH} (hη : alt η) (n : Fin 3) :
    (-(3*(Z:ℝ)^2/8) - 3*(Z:ℝ)^2/8 * n.val) * ‖v3 (occ Z n.val η)‖^2 ≤
      (free3 Z (occ Z n.val η) (occ Z n.val η)).re := by
  have h := free_sectors Z hZ (occ Z n.val η)
  rw [sector_projection_sum Z hZ hη n,← free3_eq,← mul_assoc,← sub_mul] at h
  exact h

theorem free_sector_two {η : TriH} (hη : alt η) (n : Fin 3) :
    (-3/2 - 3/2 * (n.val:ℝ)) * ‖v3 (occ 2 n.val η)‖^2 ≤
      (free3 2 (occ 2 n.val η) (occ 2 n.val η)).re := by
  have h := free_sector 2 (by decide) hη n
  norm_num at h ⊢
  exact h

theorem free_sector_three {η : TriH} (hη : alt η) (n : Fin 3) :
    (-27/8 - 27/8 * (n.val:ℝ)) * ‖v3 (occ 3 n.val η)‖^2 ≤
      (free3 3 (occ 3 n.val η) (occ 3 n.val η)).re := by
  have h := free_sector 3 (by decide) hη n
  norm_num at h ⊢
  exact h

end
end AtomicIonization.Unconditional
