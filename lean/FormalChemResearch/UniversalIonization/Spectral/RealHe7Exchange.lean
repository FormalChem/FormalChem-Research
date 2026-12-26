module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Riesz

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

def coulEx (h : Space → ℂ) : ℝ :=
  (∫ p : Space × Space, star (h p.1) * h p.2 / (‖p.1-p.2‖ : ℂ)).re

namespace RieszExchange
abbrev Plane := Space × Space
def product (h : Space → ℂ) (p : Plane × Space) : ℂ :=
  ((‖p.1.1-p.2‖^2 * ‖p.1.2-p.2‖^2)⁻¹ : ℝ) • (star (h p.1.1) * h p.1.2)

theorem off_diag : ∀ᵐ p : Plane, p.1 ≠ p.2 := by
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
  exact ae_of_all _ fun x => (volume.ae_ne x).mono fun _ hy => hy.symm

theorem square (h : Space → ℂ) (z : Space) :
    0 ≤ (∫ p : Plane, product h (p,z)).re := by
  let g (x : Space) : ℂ := ((‖x-z‖^2)⁻¹ : ℝ) • h x
  have he (p : Plane) : product h (p,z) = conj (g p.1) * g p.2 := by
    simp only [g,product,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal,
      mul_inv,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => conj (g x)) g, integral_conj,
    Complex.conj_mul', ← Complex.ofReal_pow,Complex.ofReal_re]
  positivity

end RieszExchange

open RieszExchange in
theorem coulomb_exchange_nonneg (h : Space → ℂ) (hm : Measurable h)
    (hi : Integrable (fun p : Space × Space => ‖h p.1‖ * ‖h p.2‖ / ‖p.1-p.2‖)) :
    0 ≤ coulEx h := by
  obtain ⟨c,hc,hk⟩ := riesz_kernel
  have ht : Integrable (product h) ((volume : Measure RieszExchange.Plane).prod volume) := by
    refine (integrable_prod_iff (by unfold product; apply Measurable.aestronglyMeasurable; simp only [Complex.star_def,Complex.real_smul]; fun_prop)).mpr ⟨?_,?_⟩
    · filter_upwards [off_diag] with p hp
      exact ((hk _ _ hp).1).smul_const (star (h p.1) * h p.2)
    refine (hi.const_mul c).congr ?_
    filter_upwards [off_diag] with p hp
    have hn (z : Space) : ‖product h (p,z)‖ =
        (‖p.1-z‖^2 * ‖p.2-z‖^2)⁻¹ * (‖h p.1‖ * ‖h p.2‖) := by
      rw [product,norm_smul,Real.norm_of_nonneg (by positivity),norm_mul,norm_star]
    simp_rw [hn,integral_mul_const]
    rw [← riesz,(hk _ _ hp).2]
    ring
  have he : (∫ p, product h p ∂(volume : Measure RieszExchange.Plane).prod volume) =
      (c : ℂ) * ∫ p : RieszExchange.Plane, star (h p.1) * h p.2 / (‖p.1-p.2‖ : ℂ) := by
    rw [integral_prod _ ht, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [off_diag] with p hp
    change (∫ z : Space, ((‖p.1-z‖^2 * ‖p.2-z‖^2)⁻¹ : ℝ) •
      (star (h p.1) * h p.2)) = _
    rw [integral_smul_const (fun z : Space => (‖p.1-z‖^2 * ‖p.2-z‖^2)⁻¹)
      (star (h p.1) * h p.2), ← riesz,(hk _ _ hp).2,Complex.real_smul,Complex.ofReal_div]
    ring
  rw [integral_prod_symm _ ht] at he
  apply nonneg_of_mul_nonneg_right _ hc
  unfold coulEx
  rw [← Complex.re_ofReal_mul, ← he]
  exact (integral_nonneg (square h)).trans_eq (integral_re ht.integral_prod_right)

end
end AtomicIonization.Unconditional
