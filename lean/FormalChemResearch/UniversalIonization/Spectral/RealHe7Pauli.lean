module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriSectors
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Decompose

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



def B_g (g : Orb) (η : TriH) : PairL := (putOrb g).adjoint (v3 η)

theorem B_g_inner (g : Orb) (η : TriH) (k : PairL) :
    ⟪k,B_g g η⟫_ℂ = ⟪directL k g,v3 η⟫_ℂ := by
  rw [B_g,ContinuousLinearMap.adjoint_inner_right,putOrb_eq]

theorem B_g_ae (g : Orb) (η : TriH) :
    ∀ᵐ Y : X, B_g g η Y = ∫ x, star (g x) * v3 η ![x,Y 0,Y 1] := by
  obtain ⟨k,hk,_⟩ := contract_tri_pair η g
  have he : HeSpatial.val k = (putOrb g).adjoint (v3 η) := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,putOrb_pairing,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk] with p hp
    simp only [hp,RCLike.inner_apply,Complex.star_def,mul_comm]
  rw [B_g,← he]
  filter_upwards [hk] with Y hY
  rw [hY]
  have hj (x : Space) : triJoin (x,Y) = ![x,Y 0,Y 1] := by
    funext i
    refine Fin.cases (triJoin_zero _ _) (fun j => ?_) i
    rw [triJoin_succ]
    fin_cases j <;> rfl
  simp only [hj]

theorem B_g_orth {Z : ℕ} {u : H1} {η : TriH} (h : remOrth Z u η) {g : Orb}
    (hg : perpZ Z g) : ⟪HeSpatial.val u,B_g g η⟫_ℂ = 0 :=
  (B_g_inner g η _).trans (h.direct hg)

theorem B_g_bound (η : TriH) (g : Orb) (hη : alt η) :
    2 * ‖B_g g η‖^2 ≤ ‖g‖^2 * ‖v3 η‖^2 := by
  obtain ⟨k,hk,_⟩ := putOrb_contract g η
  change HeSpatial.val k = B_g g η at hk
  have h : ⟪createL k g,v3 η⟫_ℂ = (Real.sqrt 2 : ℂ) * ⟪B_g g η,B_g g η⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪g,takeCore k (v3 η)⟫_ℂ = _
    rw [takeCore_alt k hη,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,hk,
      ← B_g_inner]
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (createL k g) (v3 η)) 2
  rw [h,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num),inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    createL,Jχ_norm (rep_mem (coreWave_rep k)),wave_mass_eq (coreWave_rep k),hk] at hb
  by_cases hz : B_g g η = 0
  · rw [hz,norm_zero]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).mp
  nlinarith only [hb,mul_nonneg (sq_nonneg ‖Rφ (coreWave k) g‖) (sq_nonneg ‖v3 η‖)]

theorem annihilation_bound (η : TriH) (g : Orb) (hη : alt η) :
    2 * (∫ Y : X, ‖∫ x, star (g x) * v3 η ![x,Y 0,Y 1]‖^2) ≤
      ‖g‖^2 * ‖v3 η‖^2 := by
  have hb := B_g_bound η g hη
  rw [lp_norm_sq (B_g g η)] at hb
  exact le_trans (le_of_eq (congrArg ((2:ℝ) * ·)
    (integral_congr_ae ((EventuallyEq.symm (B_g_ae g η)).fun_comp (fun z : ℂ => ‖z‖^2))))) hb

def doubleOrb (Z : ℕ) (η : TriH) := (directL (hyd1sPair Z)).adjoint (v3 η)

attribute [local irreducible] projL turn putOrb directL pairKet in
theorem projL_double (e : Orb) (v : TriL) :
    projL e 1 (projL e 2 v) = directL (pairKet e e) ((directL (pairKet e e)).adjoint v) := by
  apply triKet_ext
  intro f g h
  simp only [← projL_inner,projL_ket_one,projL_ket_two,inner_smul_left,
    inner_conj_symm]
  simp only [triKet,putOrb_eq,directL_inner,pairKet_inner,ContinuousLinearMap.adjoint_inner_right]
  ring

theorem P₃_double (Z : ℕ) (η : TriH) :
    v3 (P₃ Z 1 (P₃ Z 2 η)) = directL (hyd1sPair Z) (doubleOrb Z η) := by
  rw [P₃_val,P₃_val,doubleOrb,hyd1sPair_eq,projL_double]

theorem doubleOrb_perp (Z : ℕ) {η : TriH} (hη : alt η) : perpZ Z (doubleOrb Z η) := by
  have hs : turn 1 (v3 η) = -v3 η := (swapTri_alt_iff _).mp hη
  rw [perpZ,doubleOrb,ContinuousLinearMap.adjoint_inner_right,hyd1sPair_eq,← putOrb_eq]
  let t := triKet (hyd1s Z) (hyd1s Z) (hyd1s Z)
  have he : turn 1 t = t := turn_one_ket _ _ _
  have h := turn_inner 1 t (v3 η)
  rw [he,hs,inner_neg_right] at h
  exact neg_eq_self.mp h.symm

theorem hyd1sPair_norm_sq (Z : ℕ) (hZ : 1 ≤ Z) : ‖hyd1sPair Z‖^2 = 1 := by
  have he : ‖hyd1s Z‖^2 = 1 := hyd1s_norm_sq (by exact_mod_cast hZ)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),hyd1sPair_eq,pairKet_inner,he_inner_one he,one_mul]
  rfl

theorem doubleOrb_mass (Z : ℕ) (hZ : 1 ≤ Z) {η : TriH} (hη : alt η) :
    ‖v3 (occ Z 2 η)‖^2 = 2 * ‖doubleOrb Z η‖^2 := by
  rw [occ_double_mass Z hη,P₃_double,norm_sq_eq_re_inner (𝕜 := ℂ),
    directL_inner,he_inner_one (hyd1sPair_norm_sq Z hZ),mul_one,norm_sq_eq_re_inner (𝕜 := ℂ)]

end
end AtomicIonization.Unconditional
