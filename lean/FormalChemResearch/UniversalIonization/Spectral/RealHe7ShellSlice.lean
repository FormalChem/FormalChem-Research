module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Shell
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Contract

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

open HeShell

namespace HeShell
open HydrogenAngular

private theorem shell_coeff (f : Orb) (g : Space → ℂ) (he : (f : Space → ℂ) =ᵐ[volume] g)
    (n : ℕ) (t : ℝ) :
    (∑ a ∈ below n, t * ‖∫ x, conj (scaledHydrogenOrbital 2 n a x) * g x‖ ^ 2) =
      t * ‖pN n f‖ ^ 2 := by
  rw [pN_sq,Finset.mul_sum,← Finset.sum_attach]
  rw [Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [orb_inner]
  have h : (∫ x, star (basisOrb n a x) * f x) =
      ∫ x, conj (scaledHydrogenOrbital 2 n a.val x) * g x := by
    apply integral_congr_ae
    filter_upwards [he,basis_ae a] with x hx hy
    rw [hx,hy,Complex.star_def]
  rw [h]

private theorem smooth_bound (f : OrbH) {g : Space → ℂ} (hs : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (he : (v1 f : Space → ℂ) =ᵐ[volume] g) :
    -(1/8 : ℝ)*‖v1 f‖^2 - 15/8*‖pN 1 (v1 f)‖^2 - 3/8*‖pN 2 (v1 f)‖^2 -
      7/72*‖pN 3 (v1 f)‖^2 ≤ h1Z 2 f := by
  have h := hydrogen_projected_gap_scaled (by norm_num : (0:ℝ) < 2) 3 hs hc
  have hI : Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI] at h
  simp only [shell_coeff _ _ he] at h
  have hm : ‖v1 f‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [lp_norm_sq]
    exact integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have hn : nuc1 (v1 f) = ∫ x, ‖g x‖ ^ 2 / ‖x‖ :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  rw [hm,h1Z,hn,orb_grad_smooth hs hc he]
  norm_num [hydrogenEnergy,hydrogenQuadratic] at h
  linarith only [h]

end HeShell

theorem one_shell_bound (f : OrbH) :
    -(1/8 : ℝ)*‖v1 f‖^2 - 15/8*‖pN 1 (v1 f)‖^2 - 3/8*‖pN 2 (v1 f)‖^2 -
      7/72*‖pN 3 (v1 f)‖^2 ≤ h1Z 2 f := by
  obtain ⟨u,hu,h⟩ := orb_smooth_dense f
  have hv : Tendsto (fun n => v1 (u n)) atTop (𝓝 (v1 f)) :=
    ((weakGraphValue spaceDirections).continuous.tendsto _).comp hu
  have hp n := (((pN n).continuous.tendsto _).comp hv).norm.pow 2
  refine le_of_tendsto_of_tendsto (((((hv.norm.pow 2).const_mul (-(1/8 : ℝ))).sub
    ((hp 1).const_mul (15/8))).sub ((hp 2).const_mul (3/8))).sub ((hp 3).const_mul (7/72)))
    (((continuous_h1Z 2).tendsto f).comp hu) (Eventually.of_forall fun n => ?_)
  obtain ⟨g,hs,hc,he⟩ := h n
  exact smooth_bound _ hs hc he

namespace HeShell

def occ (b : Bool) (n : ℕ) (u : PairL) : ℝ :=
  ∑ a : Idx n, ‖takeOrb b (basisOrb n a) u‖ ^ 2

def localOcc (b : Bool) (n : ℕ) (u : PairL) (y : Space) : ℝ :=
  ∑ a : Idx n, ‖takeOrb b (basisOrb n a) u y‖ ^ 2

theorem local_int (b : Bool) (n : ℕ) (u : PairL) : Integrable (localOcc b n u) :=
  integrable_finsetSum _ fun _ _ => (Lp.memLp _).norm.integrable_sq

theorem local_eq (b : Bool) (n : ℕ) (u : PairL) :
    (∫ y, localOcc b n u y) = occ b n u := by
  unfold localOcc occ
  rw [integral_finsetSum _ (fun a _ => (Lp.memLp (takeOrb b (basisOrb n a) u)).norm.integrable_sq)]
  simp_rw [← lp_norm_sq]

theorem local_proj (b : Bool) (n : ℕ) (u : PairL) :
    ∀ᵐ y, ∀ f : Orb, ((f : Space → ℂ) =ᵐ[volume] fun x => u (axes b (x,y))) →
      ‖pN n f‖ ^ 2 = localOcc b n u y := by
  filter_upwards [ae_all_iff.mpr fun a : Idx n => fibre_ae b (basisOrb n a) u] with y hy
  intro f hf
  rw [pN_sq,localOcc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [take_eq,hy a,orb_inner]
  have h : (∫ x, star (basisOrb n a x) * f x) =
      ∫ x, star (basisOrb n a x) * u (axes b (x,y)) :=
    integral_congr_ae (hf.mono fun x hx => congrArg (star (basisOrb n a x) * ·) hx)
  rw [h]

def partEnergy (i : Fin 2) (u : H1) : ℝ :=
  (∑ a, ‖grad u i a‖ ^ 2) / 2 - 2 * ∫ x, ‖val u x‖ ^ 2 / ‖x i‖

theorem slice_bound (u : H1) (b : Bool) (i : Fin 2)
    (hi : ∀ p, axes b p i = p.1) (hd : ∀ a, axes b (spaceDirections a,0) = direction i a) :
    -(1/8 : ℝ)*‖val u‖^2 - 15/8*occ b 1 (val u) - 3/8*occ b 2 (val u) -
      7/72*occ b 3 (val u) ≤ partEnergy i u := by
  let e := axes b
  have he : MeasurePreserving e (volume.prod volume) volume := axes_mp b
  let m := fun y : Space => ∫ x : Space, ‖val u (e (x,y))‖ ^ 2
  let k := fun (a : Fin 3) (y : Space) => ∫ x : Space, ‖grad u i a (e (x,y))‖ ^ 2
  let v := fun y : Space => ∫ x : Space, ‖val u (e (x,y))‖ ^ 2 / ‖e (x,y) i‖
  have hm0 := ((Lp.memLp (val u)).comp_measurePreserving he).norm.integrable_sq
  have hm : Integrable m := hm0.integral_prod_right
  have hk0 a := ((Lp.memLp (grad u i a)).comp_measurePreserving he).norm.integrable_sq
  have hk a : Integrable (k a) := (hk0 a).integral_prod_right
  have hv0 := he.integrable_comp_of_integrable (nuclear_integrable i
    (f := val u) (g := fun a => grad u i a) (Lp.memLp _) (fun a => Lp.memLp _)
    (fun a => (mem_weakGraph _ _).mp u.property (i,a)))
  have hv : Integrable v := hv0.integral_prod_right
  have hs := integrable_finsetSum Finset.univ fun a _ => hk a
  have ho n := local_int b n (val u)
  have H := integral_mono_ae (((((hm.const_mul (-(1/8 : ℝ))).sub
      ((ho 1).const_mul (15/8))).sub ((ho 2).const_mul (3/8))).sub ((ho 3).const_mul (7/72))))
    ((hs.div_const 2).sub (hv.const_mul 2)) (by
      filter_upwards [slice_block spaceDirections e he (fun a => (i,a)) hd u,
        local_proj b 1 (val u),local_proj b 2 (val u),local_proj b 3 (val u)]
        with y hy h1 h2 h3
      obtain ⟨g,hg,hg'⟩ := hy
      have hm' : ‖v1 g‖^2 = m y := by
        rw [lp_norm_sq]
        exact integral_congr_ae (hg.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
      have hk' a : ‖g.val (some a)‖^2 = k a y := by
        rw [lp_norm_sq]
        exact integral_congr_ae ((hg' a).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
      have hv' : nuc1 (v1 g) = v y := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        change ‖g.val none x‖^2 / ‖x‖ = ‖val u (axes b (x,y))‖^2 / ‖axes b (x,y) i‖
        rw [hi,hx]
      have hh := one_shell_bound g
      rw [hm',h1 _ hg,h2 _ hg,h3 _ hg,h1Z,gradSq,hv'] at hh
      simp_rw [hk'] at hh
      exact hh)
  have hm' : (∫ y, m y) = ‖val u‖ ^ 2 := by
    rw [lp_norm_sq]
    exact (integral_prod_symm _ hm0).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖val u x‖ ^ 2))
  have hk' a : (∫ y, k a y) = ‖grad u i a‖ ^ 2 := by
    rw [lp_norm_sq]
    exact (integral_prod_symm _ (hk0 a)).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖grad u i a x‖ ^ 2))
  have hv' : (∫ y, v y) = ∫ x, ‖val u x‖ ^ 2 / ‖x i‖ :=
    (integral_prod_symm _ hv0).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖val u x‖ ^ 2 / ‖x i‖))
  have h1 := (hm.const_mul (-(1/8 : ℝ))).sub ((ho 1).const_mul (15/8))
  rw [integral_sub' (h1.sub ((ho 2).const_mul (3/8))) ((ho 3).const_mul (7/72)),
    integral_sub' h1 ((ho 2).const_mul (3/8)),
    integral_sub' (hm.const_mul (-(1/8 : ℝ))) ((ho 1).const_mul (15/8)),
    integral_sub' (hs.div_const 2) (hv.const_mul 2)] at H
  simp only [integral_const_mul,local_eq,integral_div,integral_finsetSum _ (fun a _ => hk a),
    hm',hk',hv'] at H
  exact H

end HeShell

end
end AtomicIonization.Unconditional
