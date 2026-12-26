module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearNear
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearCubeOrbitals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open OAI.CoulombAtom MeasureTheory Slater Universal RealHamiltonian RadialIMS
open scoped Real
noncomputable section
set_option maxHeartbeats 500000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {N Z m : ℕ} {t r : ℝ} {F : fermionGraph N}

namespace RadialIMS

theorem extra_valid {ρ : Position → ℝ} (hρ : TrialDensity ρ)
    {v : Fin Z → Orbital} (hv : ∀ j, Regular (v j)) {α : ℝ} (ha : 0 ≤ α) :
    TrialDensity (extraDensity ρ v α) := by
  have hi := integrable_finsetSum Finset.univ fun j _ => (hv j).mem.integrable_sq
  refine ⟨fun y => add_nonneg (hρ.pos y) (mul_nonneg ha
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)),hρ.int.add (hi.const_mul α),?_⟩
  simp only [extraDensity,add_div,mul_div_assoc,Finset.sum_div]
  exact hρ.nuc.add ((integrable_finsetSum _ fun j _ => (hv j).attraction).const_mul α)

theorem extra_trace {ρ : Position → ℝ} (hρ : TrialDensity ρ)
    {v : Fin Z → Orbital} (hv : ∀ j, Regular (v j)) (ho : Slater.Orthonormal v (fun _ => 0))
    (α : ℝ) : (∫ y, extraDensity ρ v α y) = (∫ y, ρ y) + α*Z := by
  have hm (j) : (∫ x, (v j).f x ^ 2) = 1 := by simpa only [sq,ite_true] using ho j j rfl
  have hi := integrable_finsetSum Finset.univ fun j _ => (hv j).mem.integrable_sq
  unfold extraDensity
  rw [integral_add hρ.int (hi.const_mul α),integral_const_mul,
    integral_finsetSum _ (fun j _ => (hv j).mem.integrable_sq)]
  simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem fill {z q : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (hle : q ≤ z) :
    ∃ α ∈ Set.Icc (0:ℝ) 1, q + α*z = z := by
  exact ⟨(z-q)/z,⟨div_nonneg (sub_nonneg.mpr hle) hz.le,
    (div_le_one hz).mpr (sub_le_self _ hq)⟩,by rw [div_mul_cancel₀ _ hz.ne']; ring⟩

/-- Complete the missing trace with equal occupations in the disjoint outer cube. -/
private theorem far_trial {F : fermionGraph (m+1)} (h : State Z (m+1) t F)
    (hr : 0 < r) (hm : massAt F (2*r) ≤ t^18) :
    ∃ (ρ : Position → ℝ) (T : ℝ), TrialDensity ρ ∧
      E Z (m+1) ≤ T + radialV Z (fromDensity ρ) ∧
      (∀ y, ‖y‖ ≤ r → ρ y = graphDensity F y) ∧
      (∀ y, 6*r/5 < ‖y‖ → ρ y = 0) ∧ (∫ y, ρ y) = t^18 ∧
      T - formKinetic (graphFormVector F) ≤ 4480*t^30/r^2 := by
  have ht := h.positive
  have hw : 0 < r/16 := by positivity
  have hz : 0 < (Z:ℝ) := Nat.cast_pos.mpr h.Zpos
  have hρ := retained_valid F r hw
  have hle := (trace_bounds F r hw).2.trans
    ((mass_mono F (show r+r/16 ≤ 2*r by linarith)).trans (hm.trans_eq h.charge))
  obtain ⟨α,hα,hfill⟩ := fill hz (integral_nonneg hρ.pos) hle
  obtain ⟨v,hv,ho,hs,_,hc⟩ := Cube.family h.Zpos hr
  have hdisj (j y) (hy : (v j).f y ≠ 0) : chi r (r/16) y = 0 :=
    chi_outer hw (by linarith only [(hs j y hy).1])
  have hn : (∫ y, retained F r (r/16) y) + α*Z ≤ ((m+1:ℕ):ℝ) :=
    hfill.trans_le (by exact_mod_cast h.excess.le)
  have he := localized_radial_hartree_extra Z F h.mass (chi_lip r hw) (chi_range r (r/16))
    hv ho hdisj hα hn
  refine ⟨extraDensity (retained F r (r/16)) v α,
    localKinetic F (chi r (r/16)) + α * ((∑ j, Slater.kinetic (v j))/2),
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
  have hk := (kinetic_bound F h.mass r hw).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (sq_nonneg π))
      (by positivity : 0 ≤ 8*(r/16)^2)))
  have hp : 0 ≤ (∑ j, Slater.kinetic (v j))/2 := div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hk' := mul_le_of_le_one_left hp hα.2
  have hexp : (Z:ℝ)^((5:ℝ)/3) = t^30 := by
    rw [← h.charge,← Real.rpow_natCast_mul ht.le]
    norm_num
  rw [← Finset.sum_div,hexp] at hc
  linarith only [hk,hk',hc]

private theorem far_step {F : fermionGraph (m+1)} (h : State Z (m+1) t F)
    (hr : 0 < r) (hm : massAt F (2*r) ≤ t^18) :
    (deficit t (massAt F) (2*r))^2/(4*r) ≤
      K t + 4480*t^30/r^2 + deficit t (massAt F) r^2/(12*r) := by
  obtain ⟨ρ,T,hρ,he,hin,hout,htrace,hcost⟩ := far_trial h hr hm
  have hr2 : 0 < 2*r := by positivity
  have hm' := (mass_mono F (show r ≤ 2*r by linarith)).trans hm
  simp only [deficit,max_eq_left (sub_nonneg.mpr hm),max_eq_left (sub_nonneg.mpr hm')]
  let G := (t^18 - massAt F (2*r))^2
  let g := fun u => G * (tailLayer r u - tailLayer (2*r) u)
  have hi : IntegrableOn g (Set.Ioi 0) :=
    ((tail_int hr).integrable.sub (tail_int hr2).integrable).const_mul G
  have hzero (u : ℝ) (hu : u < r) : g u = 0 := by
    simp [g,tailLayer,hu.not_ge,show ¬ 2*r ≤ u by linarith]
  have hg (u : ℝ) (hu : r ≤ u) : g u ≤ (t^18 - massAt F u)^2/u^2 := by
    rcases lt_or_ge u (2*r) with hu'|hu'
    · simp only [g,tailLayer,ite_eq_left hu,ite_eq_right hu'.not_ge,zero_div,sub_zero,mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hm)
        (sub_le_sub_left (mass_mono F hu'.le) _) 2) (sq_nonneg _)
    simp only [g,tailLayer,ite_eq_left hu,ite_eq_left hu',sub_self,mul_zero]
    positivity
  have hcomp := compare_layers h hρ he hr (show r ≤ 6*r/5 by linarith) hin hout htrace hi hzero hg
  unfold g at hcomp
  rw [integral_const_mul,integral_sub (tail_int hr).integrable (tail_int hr2).integrable,
    tail_integral hr,tail_integral hr2] at hcomp
  rw [show (t^18-massAt F (2*r))^2/(4*r) = G * (1/r - 1/(2*r))/2 by unfold G; ring]
  exact hcomp.trans (add_le_add (add_le_add le_rfl hcost) (le_of_eq (by ring)))

end RadialIMS

theorem State.far (h : State Z N t F) :
    massAt F (5*radius t) < t^18 → ∀ r, 0 < r → r ≤ radius t →
      (deficit t (massAt F) (2*r))^2/(4*r) ≤
        K t + 4480*t^30/r^2 + deficit t (massAt F) r^2/(12*r) := by
  intro hf r hr hle
  have hm := (mass_mono F (show 2*r ≤ 5*radius t by linarith only [hr,hle])).trans hf.le
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero Z h.excess)
  | succ m => exact far_step h hr hm

end
end AtomicIonization.Unconditional.Screening
