module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeGroundMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian MeasureTheory Filter HeSpatial
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 350000

-- 奇宇称变分极化率 α(φ) := sup { 2 |⟨D φ, ψ⟩|² / (E(ψ) - E(2,2)‖ψ‖²) : ψ ∈ H¹_odd \ {0} }
def heOddPolarizability (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
  sSup { v : ℝ | ∃ ψ : OAI.CoulombAtom.FormVector 2,
    OAI.CoulombAtom.SobolevFermion ψ ∧
    (∀ s, ∀ᵐ X, ψ.value s (-X) = -ψ.value s X) ∧
    0 < OAI.CoulombAtom.formEnergy 2 ψ - AtomicIonization.RealHamiltonian.E 2 2 * OAI.CoulombAtom.formMass ψ ∧
    v = 2 * ‖∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space,
          ((p.1 ⟨2, by decide⟩ + p.2 ⟨2, by decide⟩ : ℝ) : ℂ) *
            star (φ p.1 p.2) *
            ((1 / Real.sqrt 2 : ℂ) *
              (ψ.value (fun i : Fin 2 => if i = 0 then (0 : Fin 2) else 1) ![p.1, p.2] -
               ψ.value (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) ![p.1, p.2]))‖ ^ 2 /
        (OAI.CoulombAtom.formEnergy 2 ψ - AtomicIonization.RealHamiltonian.E 2 2 * OAI.CoulombAtom.formMass ψ) }

def HeOdd (ψ : FormVector 2) := ∀ s, ∀ᵐ x, ψ.value s (-x) = -ψ.value s x

def HeOddGap (Δ : ℝ) : Prop :=
  ∀ ψ : FormVector 2, SobolevFermion ψ → HeOdd ψ →
    Δ * formMass ψ ≤ formEnergy 2 ψ - E 2 2 * formMass ψ

variable {ψ : FormVector 2} {φ : Wave} {Δ : ℝ}

theorem he_even_odd_integral {f g : X → ℂ} (hf : ∀ᵐ x, f (-x) = f x)
    (hg : ∀ᵐ x, g (-x) = -g x) : (∫ x, star (f x) * g x) = 0 := by
  apply neg_eq_self.mp
  rw [← integral_neg]
  refine Eq.trans ?_ (neg_integral (fun x => star (f x) * g x))
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,mul_neg]

theorem he_odd_orthogonal (h : IsHeGroundSpatialSinglet φ) (ho : HeOdd ψ) (s : Spins 2) :
    (∫ x, star (amp φ x) * ψ.value s x) = 0 := he_even_odd_integral h.even (ho s)

theorem he_ground_even {Φ : fermionGraph 2} (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (s : Spins 2) :
    ∀ᵐ x, graphComponent s none Φ (-x) = graphComponent s none Φ x := by
  obtain ⟨φ,hφ,_,hs⟩ := he_ground_spatial_of_graph hn h
  filter_upwards [hs s,neg_preserving.quasiMeasurePreserving.ae (hs s),hφ.even] with x hx hy he
  rw [hy,hx,he]

theorem he_odd_ground_orthogonal {Φ G : fermionGraph 2}
    (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1) (h : WeakEigen 2 (E 2 2) Φ)
    (ho : HeOdd (graphFormVector G)) :
    ⟪fermionGraphValue 2 Φ,fermionGraphValue 2 G⟫_ℂ = 0 := by
  change ⟪(fermionGraphValue 2 Φ).val,(fermionGraphValue 2 G).val⟫_ℂ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [L2.inner_def]
  refine Eq.trans ?_ (he_even_odd_integral (he_ground_even hn h s) (ho s))
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem he_odd_bare_gap : HeOddGap heBareGap := by
  intro ψ hψ ho
  have hz (s) := he_even_odd_integral (Eventually.of_forall hePair_even) (ho s)
  have hf := HeBare.sobolev hψ
  simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
    mul_zero,sub_zero] at hf
  unfold heBareGap
  linarith only [hf]

namespace HeSpatial

def singletPart (ψ : FormVector 2) (x : X) :=
  c * (ψ.value (heSpin 0 1) x - ψ.value (heSpin 1 0) x)

theorem singletPart_mem (h : SobolevFermion ψ) : MemLp (singletPart ψ) 2 :=
  ((h.1 (heSpin 0 1)).sub (h.1 (heSpin 1 0))).const_mul c

private theorem singletPart_point (a b : ℂ) : ‖c * (a - b)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have he : ‖c‖ ^ 2 = 1 / 2 := by
    norm_num [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow,Real.sq_sqrt]
  rw [norm_mul,mul_pow,he]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,sq_nonneg (‖a‖ - ‖b‖)]

theorem singletPart_mass (h : SobolevFermion ψ) :
    (∫ x, ‖singletPart ψ x‖ ^ 2) ≤ formMass ψ := by
  let q := fun s x => ‖ψ.value s x‖ ^ 2
  have hi (s) : Integrable (q s) := (h.1 s).norm.integrable_sq
  have hp (s) : 0 ≤ ∫ x, q s x := integral_nonneg fun _ => sq_nonneg _
  have ht := integral_mono (singletPart_mem h).norm.integrable_sq
    ((hi (heSpin 0 1)).add (hi (heSpin 1 0))) (fun x => singletPart_point _ _)
  simp only [Pi.add_apply, integral_add (hi (heSpin 0 1)) (hi (heSpin 1 0))] at ht
  change _ ≤ ∑ s, ∫ x, q s x
  rw [heSpin_sum]
  linarith only [ht,hp (heSpin 0 0),hp (heSpin 1 1)]

def dipolePair (φ : Wave) (ψ : FormVector 2) :=
  ∫ p : P, ((p.1 2 + p.2 2 : ℝ) : ℂ) * star (φ p.1 p.2) *
    (c * (ψ.value (fun i : Fin 2 => if i = 0 then (0 : Fin 2) else 1) ![p.1,p.2] -
          ψ.value (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) ![p.1,p.2]))

theorem dipolePair_sq (h : IsHeGroundSpatialSinglet φ) (hψ : SobolevFermion ψ) :
    ‖dipolePair φ ψ‖ ^ 2 ≤ heDipoleSq φ * formMass ψ := by
  let d := fun p : P => p.1 2 + p.2 2
  have hd := weight_mem h.mem (w := d) (by unfold d; fun_prop) h.dipole_integrable
  have hs := (singletPart_mem hψ).comp_measurePreserving (volume_preserving_finTwoArrow Space).symm
  have hc := OAI.Coulomb.integralInner_sq_le hd hs
  have e : (∫ p : P, ‖(singletPart ψ ∘ (MeasurableEquiv.finTwoArrow).symm) p‖ ^ 2) =
      ∫ x, ‖singletPart ψ x‖ ^ 2 :=
    (volume_preserving_finTwoArrow Space).symm.integral_comp' (fun x => ‖singletPart ψ x‖ ^ 2)
  rw [e] at hc
  simp only [scaled_norm_sq,Complex.star_def,map_mul,Complex.conj_ofReal] at hc
  have e₁ : (fun i : Fin 2 => if i = 0 then (0 : Fin 2) else 1) = heSpin 0 1 := by
    funext i
    fin_cases i <;> rfl
  have e₂ : (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) = heSpin 1 0 := by
    funext i
    fin_cases i <;> rfl
  unfold dipolePair
  rw [e₁,e₂]
  exact hc.trans (mul_le_mul_of_nonneg_left (singletPart_mass hψ)
    (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

end HeSpatial

theorem heDipoleSq_nonneg (φ : Wave) : 0 ≤ heDipoleSq φ :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem heOddPolarizability_le (h : IsHeGroundSpatialSinglet φ) (hΔ : 0 < Δ)
    (gap : HeOddGap Δ) : heOddPolarizability φ ≤ 2 * heDipoleSq φ / Δ := by
  apply Real.sSup_le _ (div_nonneg (mul_nonneg (by norm_num) (heDipoleSq_nonneg φ)) hΔ.le)
  rintro _ ⟨ψ,hψ,ho,hpos,rfl⟩
  change 2 * ‖dipolePair φ ψ‖ ^ 2 / _ ≤ _
  rw [div_le_div_iff₀ hpos hΔ]
  calc
    _ ≤ 2 * (heDipoleSq φ * formMass ψ) * Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dipolePair_sq h hψ)
        (by norm_num)) hΔ.le
    _ = 2 * heDipoleSq φ * (Δ * formMass ψ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gap ψ hψ ho)
      (mul_nonneg (by norm_num) (heDipoleSq_nonneg φ))

theorem heOddPolarizability_bare (h : IsHeGroundSpatialSinglet φ) :
    heOddPolarizability φ ≤ 2 * heDipoleSq φ / heBareGap :=
  heOddPolarizability_le h heBareGap_pos he_odd_bare_gap

end
end AtomicIonization.Unconditional
