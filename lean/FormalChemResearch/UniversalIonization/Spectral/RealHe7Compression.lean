module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ChannelEstimate
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Parity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory HeSpatial HeReflection Parity
open scoped InnerProductSpace
noncomputable section

open OAI.Coulomb (inner_toLp_complex norm_toLp_sq_complex)

/-- Orthogonality removes the constant part of the radial cross term.
One third of the even mass completes the square with the centred orbital. -/
private theorem even_radial_square (a : ℂ) {v : Orb} (hv : wt v) (hp : perpZ 2 v) :
    rSq (a • hyd1s 2 + v) + 2 * ‖a‖^2 + ‖v‖^2 / 3 =
      rSq v + ‖(3 : ℂ) • (a • He) + v‖^2 / 3 + 7/32 * ‖a‖^2 := by
  have he := one_wt
  unfold wt at he hv
  have hpair : ⟪he.toLp _,hv.toLp _⟫_ℂ = ⟪He,v⟫_ℂ := by
    calc
      _ = ⟪He + (3/4 : ℂ) • hyd1s 2,v⟫_ℂ := by
        rw [inner_toLp_complex,orb_inner]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add He ((3/4 : ℂ) • hyd1s 2),
          Lp.coeFn_smul (3/4 : ℂ) (hyd1s 2),H_mem.coeFn_toLp] with x hx hy hz
        have hval : (He + (3/4 : ℂ) • hyd1s 2) x = (‖x‖ : ℂ)^2 * hyd1s 2 x := by
          rw [hx,Pi.add_apply,He,hz,hy,Pi.smul_apply,smul_eq_mul,H]
          push_cast
          ring
        simp only [hval,Complex.real_smul,Complex.star_def,map_mul,map_pow,Complex.conj_ofReal]
        ring
      _ = _ := by
        rw [inner_add_left,inner_smul_left,show ⟪hyd1s 2,v⟫_ℂ = 0 from hp,mul_zero,add_zero]
  have hnorm {f : Orb} (hf : MemLp (fun x => ‖x‖ • f x) 2 volume) :
      ‖hf.toLp _‖^2 = rSq f := by
    rw [norm_toLp_sq_complex]
    simp only [rSq,norm_smul,mul_pow,Real.norm_of_nonneg (norm_nonneg _)]
  have hsum : rSq (a • hyd1s 2 + v) = ‖a • he.toLp _ + hv.toLp _‖^2 := by
    rw [← MemLp.toLp_const_smul,← MemLp.toLp_add,norm_toLp_sq_complex,rSq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (a • hyd1s 2) v,Lp.coeFn_smul a (hyd1s 2)] with x hx hy
    rw [hx,Pi.add_apply,hy,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_comm a ‖x‖,
      ← smul_add,norm_smul,mul_pow,Real.norm_of_nonneg (norm_nonneg _)]
  rw [hsum,norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),norm_smul,mul_pow,
    hnorm he,one_second,hnorm hv,inner_smul_left,hpair,norm_smul,mul_pow,
    Complex.norm_ofNat,norm_smul,mul_pow,He_sq,inner_smul_left,map_ofNat,
    RCLike.ofNat_mul_re,inner_smul_left]
  ring

private theorem compressed_weight {w : Orb} (hw : wt w) :
    rSq (Q₀Z 2 w) + 5/3 * ‖Q₀Z 2 w‖^2 + 13/30 * oddSq (Q₀Z 2 w) ≤ B2 w := by
  let a := ⟪hyd1s 2,w⟫_ℂ
  obtain ⟨hd,hp,ho⟩ := parity_decomposition w
  have he : part false w = a • hyd1s 2 + part false (Q₀Z 2 w) := by
    apply add_right_cancel (b := part true w)
    rw [Parity.add,← ho]
    exact hd
  have hr {f : Orb} (hf : wt f) : rSq f = rSq (part false f) + rSq (part true f) :=
    radial_mass (fun x => ‖x‖^2) (by simp) f (moment hf) (fun i => moment (part_wt i hf))
  have hs := even_radial_square a (part_wt false (Q_wt hw)) hp
  have hq : ‖Q₀Z 2 w‖^2 = ‖w‖^2 - ‖a‖^2 := Q₀Z_sq (by norm_num) w
  rw [B2,oddSq_eq,oddSq_eq,hr hw,hr (Q_wt hw),he,← ho]
  linarith only [hs,hq,Parity.mass (Q₀Z 2 w),sq_nonneg ‖a‖,
    sq_nonneg ‖(3 : ℂ) • (a • He) + part false (Q₀Z 2 w)‖]

/-- Compressing the second channel moment by the ground-state projection
costs at most the parity weights `r² + 2` and `r² + 21/10`. -/
theorem channel_compression (φ : Wave) (h : Good φ) (w : Orb) (hw : wt w) :
    wt (Q₀Z 2 w) ∧ Ucost 2 2 φ (Q₀Z 2 w) ≤ 2 * Tφ 2 φ * B2 w := by
  have ht : 1 ≤ Tφ 2 φ := by
    have hm : 0 ≤ waveMass (residualZ (2 : ℕ) φ) := integral_nonneg fun _ => sq_nonneg _
    exact le_add_of_nonneg_right (div_nonneg hm (by norm_num))
  have hodd : 2/3 * m₀ φ ≤ 2 * Tφ 2 φ * (13/30) := by
    have hc : 0 ≤ heCrossProjectedR2 φ := integral_nonneg fun _ => by positivity
    unfold m₀
    linarith only [h.2.2.2,hc,ht]
  refine ⟨Q_wt hw,(channel_estimate φ h _ (Q_wt hw) (Q₀Z_perp (by norm_num) w)).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (compressed_weight hw) (by linarith only [ht]))
  rw [mul_add (2 * Tφ 2 φ) (_ + _),← mul_assoc _ (13/30 : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hodd (by rw [oddSq_eq]; positivity))

end
end AtomicIonization.Unconditional
