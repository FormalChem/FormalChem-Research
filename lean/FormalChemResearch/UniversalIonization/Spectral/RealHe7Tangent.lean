module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Parity
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7AngularDensity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

open Parity

theorem odd_tangent (r : ℝ) :
    1 / Real.sqrt (r^2+2) - 1/(20 * Real.sqrt (r^2+2)^3) ≤
      1 / Real.sqrt (r^2+21/10) := by
  let a := Real.sqrt (r^2+2)
  let b := Real.sqrt (r^2+21/10)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 - a^2 = 1/10 := by
    unfold a b
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  change 1/a - 1/(20*a^3) ≤ 1/b
  field_simp
  nlinarith only [congrArg (fun t => t * b) he,
    mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ b+2*a by positivity)]

private theorem tangent_int (i : Bool) (f : Orb) :
    Integrable (fun x => Parity.inv i x * ‖f x‖^2) := by
  have hm : Measurable (Parity.inv i) := (root_cont i).measurable.inv
  exact (Lp.memLp f).norm.integrable_sq.mono_nonneg
    (hm.aestronglyMeasurable.mul (Lp.memLp f).norm.integrable_sq.aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (inv_nonneg.mpr (root_pos _ _).le) (sq_nonneg _))
    (ae_of_all _ fun x => mul_le_of_le_one_left (sq_nonneg _)
      (inv_le_one_of_one_le₀ (root_ge _ x)))

theorem invB_tangent (f : OrbH) :
    nuc1 (v1 f) - corr (v1 f) ≤ (⟪invB (v1 f),v1 f⟫_ℂ).re := by
  let g := v1 f
  let t (x : Space) := 1/(20*(root false x)^3)
  have ht : Integrable (fun x => t x * ‖part true g x‖^2) := by
    have hm : Measurable t := by unfold t root; fun_prop
    refine (Lp.memLp (part true g)).norm.integrable_sq.mono_nonneg
      (hm.aestronglyMeasurable.mul (Lp.memLp _).norm.integrable_sq.aestronglyMeasurable)
      (ae_of_all _ fun x => mul_nonneg (by unfold t; have := root_pos false x; positivity)
        (sq_nonneg _)) ?_
    filter_upwards with x
    apply mul_le_of_le_one_left (sq_nonneg _)
    have hh := one_le_pow₀ (root_ge false x) (n := 3)
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hi : Integrable (fun x => ‖g x‖^2 / ‖x‖) :=
    linear_coulomb_integrable (ContinuousLinearMap.id ℝ Space) spaceDirections (fun _ => rfl)
      (Lp.memLp (v1 f)) (fun a => Lp.memLp (f.val (some a))) ((mem_weakGraph _ _).mp f.property)
  have he : corr g = nuc1 g - (∫ x, Parity.inv false x * ‖g x‖^2) +
      (∫ x, t x * ‖part true g x‖^2) := by
    rw [nuc1,← integral_sub hi (tangent_int false g),
      ← integral_add (hi.sub' (tangent_int false g)) ht]
    apply integral_congr_ae
    filter_upwards [part_ae true g] with x hx
    simp only [hx,sign,↓reduceIte,Bool.false_eq_true,t,Parity.inv,root,HeliumSharp.radialPotential,
      neg_mul,one_mul,← sub_eq_add_neg]
    ring
  have hh : (∫ x, Parity.inv false x * ‖part true g x‖^2) -
      (∫ x, t x * ‖part true g x‖^2) ≤ ∫ x, Parity.inv true x * ‖part true g x‖^2 := by
    rw [← integral_sub (tangent_int false _) ht]
    refine integral_mono ((tangent_int false _).sub ht) (tangent_int true _) fun x => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [t,Parity.inv,root,one_div] using odd_tangent ‖x‖)
      (sq_nonneg _)
  change nuc1 g - corr g ≤ (⟪invB g,g⟫_ℂ).re
  rw [he,radial_mass (Parity.inv false) (by simp [Parity.inv,root_neg]) g
    (tangent_int _ _) (fun _ => tangent_int _ _),invB_selfAdjoint,invB,(valid_inv g).form]
  linarith only [hh]

theorem invB_gain (φ : Wave) (f : OrbH) :
    2*Tφ 2 φ * (nuc1 (v1 f) - corr (v1 f)) ≤
      2*Tφ 2 φ * (⟪invB (v1 f),v1 f⟫_ℂ).re := by
  have ht : 0 ≤ waveMass (residualZ (2:ℕ) φ) := integral_nonneg fun _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_left (invB_tangent f) (by unfold Tφ; positivity)

end
end AtomicIonization.Unconditional
