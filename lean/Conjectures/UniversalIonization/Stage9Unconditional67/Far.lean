import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearFar
import Conjectures.UniversalIonization.Stage9Unconditional67.Box

namespace W4Ionization.Unconditional.Screening.Refined
open OAI.CoulombAtom MeasureTheory Slater Universal RealHamiltonian RadialIMS
open private extra_valid extra_trace fill
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearFar
open scoped Real
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {Z m : ℕ} {t x r : ℝ} {F : fermionGraph (m+1)}

-- Keep the occupation factor in the kinetic sum. Only the missing charge
-- is placed in the added orbitals, at a cost linear in that charge.
theorem fill_estimate (h : State Z (m+1) t F)
    (hx : 0 < x) (hl : 50 ≤ x^3) (hz : (Z:ℝ) = x^42)
    (hr : 0 < r) (hm : massAt F (2*r) ≤ t^18) :
    ∃ (ρ : Position → ℝ) (T : ℝ), TrialDensity ρ ∧
      E Z (m+1) ≤ T + radialV Z (fromDensity ρ) ∧
      (∀ y, ‖y‖ ≤ r → ρ y = graphDensity F y) ∧
      (∀ y, 6*r/5 < ‖y‖ → ρ y = 0) ∧ (∫ y, ρ y) = t^18 ∧
      T - formKinetic (graphFormVector F) ≤ (25000*x^42 + 154*x^28*(t^18-massAt F r))/r^2 := by
  have hw : 0 < r/100 := by positivity
  have hp : 0 < (Z:ℝ) := Nat.cast_pos.mpr h.Zpos
  have hρ := retained_valid F r hw
  obtain ⟨hlo,hhi⟩ := trace_bounds F r hw
  have hle := hhi.trans ((mass_mono F (show r+r/100 ≤ 2*r by linarith)).trans (hm.trans_eq h.charge))
  obtain ⟨α,hα,hfill⟩ := fill hp (integral_nonneg hρ.pos) hle
  obtain ⟨v,hv,ho,hs,hk⟩ := Box.family hx hl hz hr
  have hdisj (j y) (hy : (v j).f y ≠ 0) : chi r (r/100) y = 0 := chi_outer hw (hs j y hy).1.le
  have hn : (∫ y, retained F r (r/100) y) + α*Z ≤ ((m+1:ℕ):ℝ) :=
    hfill.trans_le (by exact_mod_cast h.excess.le)
  have he := localized_radial_hartree_extra Z F h.mass (chi_lip r hw) (chi_range r (r/100))
    hv ho hdisj hα hn
  refine ⟨extraDensity (retained F r (r/100)) v α,
    localKinetic F (chi r (r/100)) + α * ((∑ j, Slater.kinetic (v j))/2),
    extra_valid hρ hv hα.1,he,?_,?_,?_,?_⟩
  · intro y hy
    have hv0 (j) : (v j).f y = 0 := by
      by_contra hj
      linarith only [hr,hy,(hs j y hj).1]
    simp [extraDensity,hv0,retained_inner F hw hy]
  · intro y hy
    have hv0 (j) : (v j).f y = 0 := by
      by_contra hj
      exact hy.not_ge (hs j y hj).2.le
    have h0 := retained_outer F hw (b := r) (y := y) (by linarith)
    simp [extraDensity,hv0,h0]
  · rw [extra_trace hρ hv ho,hfill,h.charge]
  have hcap : ((m+1:ℕ):ℝ) ≤ 2*Z := by exact_mod_cast h.cap
  have hπ : π^2 ≤ 10 := by nlinarith only [Real.pi_lt_d4,Real.pi_pos]
  have hims := (kinetic_bound F h.mass r hw).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul hπ hcap (Nat.cast_nonneg _) (by norm_num))
      (by positivity : 0 ≤ 8*(r/100)^2)))
  rw [hz] at hims
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hk j
  rw [← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hf : α*Z ≤ t^18 - massAt F r := by rw [h.charge]; linarith only [hlo,hfill]
  have ha := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 154*x^28/r^2)
  have hext := mul_le_mul_of_nonneg_left hsum hα.1
  rw [show 10*(2*x^42)/(8*(r/100)^2) = 25000*x^42/r^2 by ring] at hims
  rw [add_div,show 154*x^28*(t^18-massAt F r)/r^2 = (t^18-massAt F r)*(154*x^28/r^2) by ring]
  linarith only [hims,hext,ha]

def layerTest (z : ℝ) (M : ℝ → ℝ) (r v : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧ (∀ u, u < r → g u = 0) ∧
    (∀ u, r ≤ u → g u ≤ (z - M u)^2 / u^2) ∧ (∫ u in Set.Ioi (0:ℝ), g u) = v

-- Prepend a disjoint annulus. The previous test stays in the comparison,
-- so no old contribution is discarded when the inner radius decreases.
theorem prepend {z s v : ℝ} {M : ℝ → ℝ} (hm : Monotone M)
    (hs : 0 < s) (hr : s ≤ r) (hz : M r ≤ z) (h : layerTest z M r v) :
    layerTest z M s (v + (z-M r)^2 * (1/s - 1/r)) := by
  obtain ⟨g,hi,h0,hg,hv⟩ := h
  let G := (z-M r)^2
  let f := fun u => G*(tailLayer s u - tailLayer r u)
  have hp := hs.trans_le hr
  have hf : IntegrableOn f (Set.Ioi 0) :=
    ((tail_int hs).integrable.sub (tail_int hp).integrable).const_mul G
  refine ⟨fun u => g u + f u,hi.integrable.fun_add hf.integrable,?_,?_,?_⟩
  · intro u hu
    have hu' := hu.trans_le hr
    simp [h0 u hu',f,tailLayer,hu.not_ge,hu'.not_ge]
  · intro u hu
    rcases lt_or_ge u r with hu'|hu'
    · simp only [h0 u hu',zero_add,f,tailLayer,ite_eq_left hu,ite_eq_right hu'.not_ge,
        zero_div,sub_zero,mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hz)
        (sub_le_sub_left (hm hu'.le) _) 2) (sq_nonneg _)
    simpa only [f,tailLayer,ite_eq_left hu,ite_eq_left hu',sub_self,mul_zero,add_zero] using hg u hu'
  · rw [integral_add hi.integrable hf.integrable,hv]
    unfold f
    rw [integral_const_mul,integral_sub (tail_int hs).integrable (tail_int hp).integrable,
      tail_integral hs,tail_integral hp]

theorem far_estimate (h : State Z (m+1) t F)
    (hx : 0 < x) (hl : 50 ≤ x^3) (hz : (Z:ℝ) = x^42)
    (hk : K t = 8*x^77) (hfar : massAt F (5*reach x) < t^18) :
    t^18 - massAt F (reach x) ≤ 50*x^36 := by
  have hr := reach_pos hx
  let D := fun u => t^18 - massAt F u
  let P := layerTest (t^18) (massAt F)
  have hn (u : ℝ) (hu : u ≤ 5*reach x) : massAt F u ≤ t^18 :=
    (mass_mono F hu).trans hfar.le
  have hpos (u : ℝ) (_ : 0 < u) (hu : u ≤ reach x) : 0 ≤ D u :=
    sub_nonneg.mpr (hn u (by linarith))
  have cost (u v : ℝ) (hp : 0 < u) (hu : u ≤ reach x) (ht : P u v) :
      v*u^3 ≤ 82 * budget x ^ 2 + 13/60 * (D u*u)^2 := by
    obtain ⟨g,hi,h0,hg,hv⟩ := ht
    obtain ⟨ρ,T,hρ,he,hin,hout,hm,hc⟩ :=
      fill_estimate h hx hl hz hp (hn (2*u) (by linarith))
    have hh := compare_layers h hρ he hp (show u ≤ 6*u/5 by linarith) hin hout hm hi h0 hg
    rw [hv,hk,show 1/u - 1/(6*u/5) = 1/(6*u) by field_simp; ring] at hh
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp.le 3))
      (far_cost hx hl hp hu (hpos u hp hu))
    unfold D
    rw [mul_one_div] at hh
    linarith only [hc,hh]
  have base : P (reach x) 0 :=
    ⟨fun _ => 0,by simp,fun _ _ => rfl,fun _ _ => by positivity,by simp⟩
  have init := prepend (mass_mono F) (by positivity : 0 < 2*reach x/3)
    (by linarith : 2*reach x/3 ≤ reach x) (hn _ (by linarith)) base
  rw [zero_add] at init
  exact far_tail hx (inward (P := P) (D := D) hx (by positivity : 0 ≤ t^18)
    (fun u _ _ => sub_le_self _ (massAt_nonneg F u)) cost
    (fun u _ hp hu ht => prepend (mass_mono F) (by positivity) (by linarith)
      (hn u (by linarith)) ht) hpos (by positivity) (by linarith) init)

end
end W4Ionization.Unconditional.Screening.Refined
