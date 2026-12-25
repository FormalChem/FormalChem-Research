module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Newton
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Exchange

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

namespace HeExchange

def cross (a b : TriL) (x : Configuration 3) := star (a x) * b x / (dxy x : ℂ)

theorem swapped {a : TriL} (hi : Integrable (fun x => ‖a x‖^2 / dxy x)) :
    Integrable (fun x => ‖swapTri a x‖^2 / dxy x) ∧
    (∫ x, ‖swapTri a x‖^2 / dxy x) = ∫ x, ‖a x‖^2 / dxy x := by
  let e := permuteConfiguration (Equiv.swap (0:Fin 3) 1)
  have he := permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1)
  have eq : (fun x => ‖a (e x)‖^2 / dxy (e x)) =ᵐ[volume] fun x => ‖swapTri a x‖^2 / dxy x := by
    filter_upwards [swapTri_ae a] with x hx
    simp only [e,permuteConfiguration_apply,dxy_swap,hx]
  exact ⟨(he.integrable_comp_of_integrable hi).congr eq,
    (integral_congr_ae eq.symm).trans (he.integral_comp
      e.toHomeomorph.measurableEmbedding (fun x => ‖a x‖^2 / dxy x))⟩

theorem cross_int {a b : TriL} (ha : Integrable (fun x => ‖a x‖^2 / dxy x))
    (hb : Integrable (fun x => ‖b x‖^2 / dxy x)) : Integrable (cross a b) := by
  have hm : Measurable (cross a b) := by
    have h1 := (Lp.stronglyMeasurable a).measurable
    have h2 := (Lp.stronglyMeasurable b).measurable
    unfold cross dxy
    simp only [Complex.star_def]
    fun_prop
  refine (ha.add hb).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [cross,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ dxy x from norm_nonneg _),
    Pi.add_apply,← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖a x‖-‖b x‖)]) (norm_nonneg _)

theorem cross_nonneg {φ : Wave} (hm : MemLp (waveFn φ) 2)
    (f : Orb) (hi : Integrable (cross (Lχ φ f) (swapTri (Lχ φ f)))) :
    0 ≤ (∫ x, cross (Lχ φ f) (swapTri (Lχ φ f)) x).re := by
  let k := hm.aestronglyMeasurable.mk (waveFn φ)
  have hk : Measurable k := hm.aestronglyMeasurable.measurable_mk
  have he : waveFn φ =ᵐ[volume] k := hm.aestronglyMeasurable.ae_eq_mk
  let g (z x : Space) := f x * star (k (x,z))
  let F (p : P × Space) := star (g p.2 p.1.1) * g p.2 p.1.2 / (‖p.1.1-p.1.2‖ : ℂ)
  have hy : ∀ᵐ p : P × Space, φ p.1.2 p.2 = k (p.1.2,p.2) :=
    volume_preserving_prodAssoc.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae he)
  have hx : ∀ᵐ p : P × Space, φ p.1.1 p.2 = k (p.1.1,p.2) :=
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (volume : Measure Space))).quasiMeasurePreserving.ae hy)
  have eq : (fun p => cross (Lχ φ f) (swapTri (Lχ φ f)) (xyz p)) =ᵐ[volume] F := by
    filter_upwards [xyz_mp.quasiMeasurePreserving.ae (Lχ_ae hm f),
      xyz_mp.quasiMeasurePreserving.ae (swap_Lχ_ae hm f),hx,hy] with p h1 h2 h3 h4
    have h0 : xyz p 0 = p.1.1 := triJoin_zero p.1.1 (pairJoin (p.1.2,p.2))
    have h1' : xyz p 1 = p.1.2 := triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 0
    have h2' : xyz p 2 = p.2 := triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 1
    simp only [cross,F,g,dxy,h1,h2,h0,h1',h2',h3,h4,star_mul',star_star]
    ring
  have ht : Integrable F (volume.prod volume) := (xyz_mp.integrable_comp_of_integrable hi).congr eq
  rw [← xyz_mp.integral_comp',integral_congr_ae eq,Measure.volume_eq_prod,integral_prod_symm _ ht]
  refine le_trans ?_ (le_of_eq (integral_re ht.integral_prod_right))
  apply integral_nonneg_of_ae
  filter_upwards [ht.prod_left_ae] with z hz
  have hg : Measurable (g z) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    simp only [g,Complex.star_def]
    fun_prop
  apply coulomb_exchange_nonneg (g z) hg
  refine hz.norm.congr ?_
  filter_upwards with p
  simp only [F,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem identity (a b : ℂ) (d : ℝ) :
    (‖a‖^2 + ‖(a-b)/(Real.sqrt 2 : ℂ)‖^2)/d =
      (3/2)*(‖a‖^2/d) + (‖b‖^2/d)/2 - (star a * b / (d:ℂ)).re := by
  have he : RCLike.re (⟪a,b⟫_ℂ) = (star a * b).re := by
    rw [RCLike.inner_apply,mul_comm]
    rfl
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num),norm_sub_sq (𝕜 := ℂ),he,Complex.div_ofReal_re]
  ring

theorem bound {φ : Wave} (hm : MemLp (waveFn φ) 2) (f : Orb)
    (hi : Integrable (fun x => ‖Lχ φ f x‖^2 / dxy x)) : Vcost φ f ≤ 2 * Dcost φ f := by
  let a := Lχ φ f
  let b := swapTri a
  obtain ⟨hj,he⟩ := swapped hi
  have hk := cross_int hi hj
  have hn := cross_nonneg hm f hk
  have hreal : Integrable (fun x => (cross a b x).re) := hk.re
  have hr : (∫ x, (cross a b x).re) = (∫ x, cross a b x).re := integral_re hk
  have hv : Vcost φ f = ∫ x, (3/2)*(‖a x‖^2 / dxy x) + (‖b x‖^2 / dxy x)/2 -
      (cross a b x).re := by
    apply integral_congr_ae
    filter_upwards [Jχ_ae hm f,Lχ_ae hm f,swap_Lχ_ae hm f] with x hx hy hz
    simp only [cross,b,a,hx,hy,hz]
    exact identity _ _ _
  have hd : Integrable (fun x => (3/2)*(‖a x‖^2 / dxy x) + (‖b x‖^2 / dxy x)/2) :=
    (hi.const_mul (3/2)).add (hj.div_const 2)
  rw [hv,integral_sub hd hreal,hr]
  unfold b a Dcost
  rw [integral_add (hi.const_mul (3/2)) (hj.div_const 2),integral_const_mul,integral_div]
  linarith only [he,hn]

end HeExchange

theorem residual_coulomb (φ : Wave) (h : Good φ) (f : OrbH) :
    Vcost (residualZ 2 φ) (v1 f) ≤ 2 * heProjectedOccupancy φ * nuc1 (v1 f) := by
  have hm := residualZ_mem 2 h.1.mem
  have hi := (HeNewton.direct hm (ground_rotation φ h.1).residual f).1
  rw [mul_assoc]
  exact (HeExchange.bound hm _ hi).trans (mul_le_mul_of_nonneg_left (residual_direct φ h f)
    (by norm_num))

end
end AtomicIonization.Unconditional
