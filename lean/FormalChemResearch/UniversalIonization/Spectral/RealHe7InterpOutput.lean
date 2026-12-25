module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Parity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

theorem interpolation_point {V : Type} [NormedAddCommGroup V]
    (s d : ℝ) (hs : 0 < s) (u v : V) :
    interpWeight s d * ‖u+v‖^2 ≤ d^2 * ‖u‖^2 / s^2 + ‖v‖^2 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
    (interpWeight_bounds s d).1).trans ?_
  unfold interpWeight
  field_simp
  nlinarith only [sq_nonneg (d^2 * ‖u‖ - s^2 * ‖v‖)]

theorem interpChannel_int (s : ℝ) (φ : Wave) (v : Orb) :
    Integrable (fun x => interpWeight s (dxy x) * channelDensity φ v x) := by
  have hi : Integrable (channelDensity φ v) :=
    (Lp.memLp (Lχ φ v)).norm.integrable_sq.add (Lp.memLp (Jχ φ v)).norm.integrable_sq
  have hm : Measurable (fun x => interpWeight s (dxy x)) := by
    unfold interpWeight dxy
    fun_prop
  refine hi.mono_nonneg (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (interpWeight_bounds _ _).1
      (by unfold channelDensity; positivity)) ?_
  exact ae_of_all _ fun _ => mul_le_of_le_one_left (by unfold channelDensity; positivity)
    (interpWeight_bounds _ _).2

theorem interpChannel_le {φ : Wave} (hm : MemLp (waveFn φ) 2) (hp : wtPair φ)
    {u v : Orb} (hu : wt u) (hv : wt v) (s : ℝ) (hs : 0 < s) :
    interpChannel s φ (u+v) ≤ channelMom 2 φ u / s^2 + channelMom 0 φ v := by
  rw [interpChannel,channelMom,channelMom,← integral_div,← integral_add
    ((channel_integrable hm hp hu 2 (by decide)).div_const _)
    (channel_integrable hm hp hv 0 (by decide))]
  refine integral_mono_ae (interpChannel_int _ _ _)
    (((channel_integrable hm hp hu 2 (by decide)).div_const _).add
      (channel_integrable hm hp hv 0 (by decide))) ?_
  filter_upwards [Lp.coeFn_add (Lχ φ u) (Lχ φ v),Lp.coeFn_add (Jχ φ u) (Jχ φ v)] with x hl hj
  simp only [channelDensity,map_add,hl,hj,Pi.add_apply,pow_zero,one_mul,mul_add,add_div]
  linarith only [interpolation_point s (dxy x) hs (Lχ φ u x) (Lχ φ v x),
    interpolation_point s (dxy x) hs (Jχ φ u x) (Jχ φ v x)]

theorem interpC_le (φ : Wave) (u v : Orb) (s : ℝ) (hs : 0 < s) :
    interpWeight s (10/9) * Cnorm 2 φ (u+v) ≤ (10/9)^2 * Cnorm 2 φ u / s^2 + Cnorm 2 φ v := by
  simp only [Cnorm,map_add,Nat.cast_ofNat]
  linear_combination (norm := ring_nf)
    interpolation_point s (10/9) hs (Rφ φ u) (Rφ φ v) +
    interpolation_point s (10/9) hs (Q₀Z 2 (Rφ φ u)) (Q₀Z 2 (Rφ φ v)) / 2
  exact le_rfl

theorem interpolation_output (φ : Wave) (h : Good φ) (u v : Orb) (hu : wt u) (hv : wt v)
    (s : ℝ) (hs : 0 < s) :
    interp s φ (u+v) ≤ Ucost 2 2 φ u / s^2 + Ucost 0 2 φ v := by
  simp only [interp,Ucost,Nat.cast_ofNat,pow_zero,one_mul]
  linear_combination (norm := ring_nf)
    interpChannel_le (φ := φ) h.1.mem h.1.radius_integrable hu hv s hs +
    interpChannel_le (residualZ_mem 2 h.1.mem) (HeWeight.residual_wt h.1) hu hv s hs / 2 +
    interpC_le φ u v s hs
  exact le_rfl

end
end AtomicIonization.Unconditional
