/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: exact maximum of the Frumkin peak-curvature envelope and unique inversion.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part3FrumkinThreshold

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Set Filter
open Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel
open scoped Topology

noncomputable section

/-- Dimensionless curvature in the maximization defining the exact B3 envelope. -/
def frumkinEnvelopeValue (Γ θ : ℝ) : ℝ :=
  (Γ * θ ^ 2 - 1) * (θ * (1 - θ)) / (1 - Γ * (θ * (1 - θ))) ^ 3

/-- At γ = 1 this is exactly the existing QE curvature with its voltage scale removed. -/
theorem frumkinQEcurvature_eq_envelopeValue (p : FrumkinParams) (hγ : p.γ = 1) (θ : ℝ) :
    frumkinQEcurvature p θ = p.f * frumkinEnvelopeValue (-p.g) θ := by
  unfold frumkinQEcurvature frumkinU frumkinEnvelopeValue
  rw [hγ]
  ring

/-- The compact extension of the maximum. On the physical domain the maximizing
coverage lies in the open interval, as shown by `frumkinMmax_isGreatest`. -/
def frumkinMmax (Γ : ℝ) : ℝ :=
  sSup (frumkinEnvelopeValue Γ '' Icc (1 / 2) 1)

lemma denom_pos {Γ : ℝ} (hΓ : Γ ∈ Ico 1 4) (θ : ℝ) :
    0 < 1 - Γ * (θ * (1 - θ)) := by
  have h : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ Γ by linarith [hΓ.1]), hΓ.2]

theorem frumkinMmax_continuousOn : ContinuousOn frumkinMmax (Ico 1 4) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply isCompact_Icc.continuous_sSup (f := fun Γ : Ico (1 : ℝ) 4 => frumkinEnvelopeValue Γ)
  change Continuous fun x : Ico (1 : ℝ) 4 × ℝ => frumkinEnvelopeValue x.1 x.2
  unfold frumkinEnvelopeValue
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · exact fun x => (pow_pos (denom_pos x.1.property x.2) 3).ne'

lemma attained {Γ : ℝ} (hΓ : Γ ∈ Ico 1 4) :
    ∃ θ ∈ Icc (1 / 2 : ℝ) 1, frumkinMmax Γ = frumkinEnvelopeValue Γ θ ∧
      ∀ t ∈ Icc (1 / 2 : ℝ) 1, frumkinEnvelopeValue Γ t ≤ frumkinEnvelopeValue Γ θ := by
  apply isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr (by norm_num))
  apply Continuous.continuousOn
  unfold frumkinEnvelopeValue
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · exact fun θ => (pow_pos (denom_pos hΓ θ) 3).ne'

lemma value_le {Γ θ : ℝ} (hΓ : Γ ∈ Ico 1 4) (hθ : θ ∈ Icc (1 / 2 : ℝ) 1) :
    frumkinEnvelopeValue Γ θ ≤ frumkinMmax Γ := by
  obtain ⟨t, _, he, h⟩ := attained hΓ
  exact (h θ hθ).trans_eq he.symm

theorem frumkinMmax_one : frumkinMmax 1 = 0 := by
  have h : (1 : ℝ) ∈ Ico 1 4 := by norm_num
  obtain ⟨θ, hθ, he, _⟩ := attained h
  refine le_antisymm ?_ ?_
  swap
  · simpa [frumkinEnvelopeValue] using value_le h (show (1 : ℝ) ∈ Icc (1 / 2) 1 by norm_num)
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hθ.1, hθ.2])
      (mul_nonneg (by linarith [hθ.1]) (sub_nonneg.mpr hθ.2))) (pow_pos (denom_pos h θ) 3).le

theorem frumkinMmax_pos {Γ : ℝ} (hΓ : Γ ∈ Ioo 1 4) : 0 < frumkinMmax Γ := by
  have hc : Continuous (fun t : ℝ => Γ * t ^ 2) := by fun_prop
  have hp : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 < Γ * t ^ 2 :=
    (hc.continuousWithinAt.tendsto).eventually (lt_mem_nhds (by simpa using hΓ.1))
  have hi : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  have hj : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨θ, hθ, ht, hl⟩ := (hp.and (hi.and hj)).exists
  have hg : Γ ∈ Ico 1 4 := ⟨hΓ.1.le, hΓ.2⟩
  exact lt_of_lt_of_le (div_pos (mul_pos (sub_pos.mpr hθ)
    (mul_pos (by linarith) (sub_pos.mpr ht))) (pow_pos (denom_pos hg θ) 3))
    (value_le hg ⟨hl.le, ht.le⟩)

theorem frumkinMmax_isGreatest {Γ : ℝ} (hΓ : Γ ∈ Ioo 1 4) :
    IsGreatest (frumkinEnvelopeValue Γ '' Ioo (1 / 2) 1) (frumkinMmax Γ) := by
  have hg : Γ ∈ Ico 1 4 := ⟨hΓ.1.le, hΓ.2⟩
  obtain ⟨θ, hθ, he, _⟩ := attained hg
  refine ⟨⟨θ, ⟨?_, ?_⟩, he.symm⟩, ?_⟩
  · apply lt_of_le_of_ne hθ.1
    rintro rfl
    have hp := (frumkinMmax_pos hΓ).trans_eq he
    rw [frumkinEnvelopeValue, lt_div_iff₀ (pow_pos (denom_pos hg _) 3)] at hp
    linarith [hΓ.2]
  · apply lt_of_le_of_ne hθ.2
    rintro rfl
    simpa [frumkinEnvelopeValue] using (frumkinMmax_pos hΓ).trans_eq he
  · rintro _ ⟨t, ht, rfl⟩
    exact value_le hg (Ioo_subset_Icc_self ht)

theorem frumkinMmax_strictMonoOn : StrictMonoOn frumkinMmax (Ioo 1 4) := by
  intro a ha b hb hab
  obtain ⟨θ, hθ, he⟩ := (frumkinMmax_isGreatest ha).1
  have ht : 0 < θ := by linarith [hθ.1]
  have hp := mul_pos ht (sub_pos.mpr hθ.2)
  have da := pow_pos (denom_pos (Γ := a) ⟨ha.1.le, ha.2⟩ θ) 3
  have db := pow_pos (denom_pos (Γ := b) ⟨hb.1.le, hb.2⟩ θ) 3
  have hn := (frumkinMmax_pos ha).trans_eq he.symm
  rw [frumkinEnvelopeValue, lt_div_iff₀ da, zero_mul] at hn
  rw [← he]
  refine lt_of_lt_of_le ?_ (value_le (Γ := b) ⟨hb.1.le, hb.2⟩ (Ioo_subset_Icc_self hθ))
  unfold frumkinEnvelopeValue
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left hn.le db
    (pow_le_pow_left₀ (denom_pos (Γ := b) ⟨hb.1.le, hb.2⟩ θ).le
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hab.le hp.le) _) 3))
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (sub_lt_sub_right (mul_lt_mul_of_pos_right hab (pow_pos ht 2)) _) hp) db)

/-- At Γ = 4 the cleared inequality factors by 2θ − 1. Its remaining
factor is strictly positive at 1/2, so a fixed nearby coverage suffices. -/
theorem frumkinMmax_tendsto_atTop : Tendsto frumkinMmax (𝓝[<] 4) atTop := by
  refine tendsto_atTop.2 fun m => ?_
  let q := fun t : ℝ => (2 * t + 1) * (t * (1 - t)) - m * (2 * t - 1) ^ 5
  have hc : Continuous q := by unfold q; fun_prop
  have hq : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), 0 < q t :=
    hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by norm_num [q]))
  have hi : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), 1 / 2 < t := self_mem_nhdsWithin
  have hj : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨θ, hp, hl, hu⟩ := (hq.and (hi.and hj)).exists
  let r := fun Γ : ℝ => (Γ * θ ^ 2 - 1) * (θ * (1 - θ)) - m * (1 - Γ * (θ * (1 - θ))) ^ 3
  have hr : 0 < r 4 := by
    rw [show r 4 = (2 * θ - 1) * q θ by unfold r q; ring]
    exact mul_pos (by linarith) hp
  have cr : Continuous r := by unfold r; fun_prop
  have he : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), 0 < r Γ :=
    cr.continuousWithinAt.tendsto.eventually (lt_mem_nhds hr)
  have h1 : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), 1 < Γ := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  have h4 : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), Γ < 4 := self_mem_nhdsWithin
  filter_upwards [he, h1, h4] with Γ h ha hb
  have hg : Γ ∈ Ico 1 4 := ⟨ha.le, hb⟩
  exact le_trans ((le_div_iff₀ (pow_pos (denom_pos hg θ) 3)).mpr (sub_pos.mp h).le)
    (value_le hg ⟨hl.le, hu.le⟩)

/-- The exact B3 equation has a unique solution on the stable physical branch. -/
theorem frumkinMmax_existsUnique {m : ℝ} (hm : 0 < m) :
    ∃! Γ : ℝ, Γ ∈ Ioo 1 4 ∧ frumkinMmax Γ = m := by
  have h4 : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), Γ < 4 := self_mem_nhdsWithin
  have h1 : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), 1 < Γ := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨b, hb, hbl, hbu⟩ :=
    ((frumkinMmax_tendsto_atTop.eventually (eventually_gt_atTop m)).and (h1.and h4)).exists
  have hc : ContinuousOn frumkinMmax (Icc 1 b) :=
    frumkinMmax_continuousOn.mono fun _ h => ⟨h.1, h.2.trans_lt hbu⟩
  obtain ⟨Γ, hΓ, he⟩ := intermediate_value_Ioo hbl.le hc
    (show m ∈ Ioo (frumkinMmax 1) (frumkinMmax b) from ⟨frumkinMmax_one ▸ hm, hb⟩)
  have hg : Γ ∈ Ioo 1 4 := ⟨hΓ.1, hΓ.2.trans hbu⟩
  exact ⟨Γ, ⟨hg, he⟩, fun _ h => frumkinMmax_strictMonoOn.injOn h.1 hg (h.2.trans he.symm)⟩

/-! ## General-γ exact inversion (Theorem III.B3) -/

/-- The exact B3 inversion threshold: for `m > 0`, `frumkinGammaMin m` is the
unique `Γ ∈ (1,4)` with `frumkinMmax Γ = m`. -/
noncomputable def frumkinGammaMin (m : ℝ) : ℝ :=
  if hm : 0 < m then (frumkinMmax_existsUnique hm).choose else 1

theorem frumkinGammaMin_spec {m : ℝ} (hm : 0 < m) :
    frumkinGammaMin m ∈ Ioo 1 4 ∧ frumkinMmax (frumkinGammaMin m) = m := by
  unfold frumkinGammaMin
  rw [dite_eq_left hm]
  exact ((frumkinMmax_existsUnique hm).choose_spec).1

theorem frumkinGammaMin_mem {m : ℝ} (hm : 0 < m) : frumkinGammaMin m ∈ Ioo 1 4 :=
  (frumkinGammaMin_spec hm).1

theorem frumkinMmax_frumkinGammaMin {m : ℝ} (hm : 0 < m) :
    frumkinMmax (frumkinGammaMin m) = m :=
  (frumkinGammaMin_spec hm).2

/-- For `s ∈ (0,1)`, the dimensionless curvature `frumkinEnvelopeValue Γ s` is
bounded by the envelope maximum `frumkinMmax Γ`. -/
theorem frumkinEnvelopeValue_le_mmax {Γ : ℝ} (hΓ : Γ ∈ Ioo 1 4) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    frumkinEnvelopeValue Γ s ≤ frumkinMmax Γ := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ s
  · exact value_le ⟨hΓ.1.le, hΓ.2⟩ ⟨hhalf, hs.2.le⟩
  · have hs' : 1 - s ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨by linarith [lt_of_not_ge hhalf], by linarith [hs.1]⟩
    have hMpos := frumkinMmax_pos hΓ
    have hdenpos : 0 < 1 - Γ * (s * (1 - s)) := by
      have hb : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * s - 1)]
      have h1 : Γ * (s * (1 - s)) ≤ Γ * (1 / 4) := mul_le_mul_of_nonneg_left hb (by linarith [hΓ.1])
      linarith [hΓ.2]
    by_cases hnum : Γ * s ^ 2 - 1 ≤ 0
    · have hle : frumkinEnvelopeValue Γ s ≤ 0 := by
        unfold frumkinEnvelopeValue
        have hnum' : (Γ * s ^ 2 - 1) * (s * (1 - s)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hnum (mul_nonneg hs.1.le (by linarith [hs.2]))
        exact div_nonpos_of_nonpos_of_nonneg hnum' (pow_nonneg hdenpos.le 3)
      linarith
    · have hs2le : s ^ 2 ≤ (1 - s) ^ 2 := by
        have h : s < 1 - s := by linarith [lt_of_not_ge hhalf]
        nlinarith [sq_nonneg (s - (1 - s)), hs.1]
      have hle_num : Γ * s ^ 2 - 1 ≤ Γ * (1 - s) ^ 2 - 1 := by
        have := mul_le_mul_of_nonneg_left hs2le (by linarith [hΓ.1])
        linarith
      have hbpos : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (by linarith [hs.2])
      have h1 : (Γ * s ^ 2 - 1) * (s * (1 - s)) ≤
          (Γ * (1 - s) ^ 2 - 1) * (s * (1 - s)) :=
        mul_le_mul_of_nonneg_right hle_num hbpos
      have h2 : frumkinEnvelopeValue Γ s ≤ frumkinEnvelopeValue Γ (1 - s) := by
        unfold frumkinEnvelopeValue
        have hden : 1 - Γ * ((1 - s) * (1 - (1 - s))) = 1 - Γ * (s * (1 - s)) := by ring
        rw [hden, show 1 - (1 - s) = s by ring, mul_comm (1 - s) s]
        exact div_le_div_of_nonneg_right h1 (pow_nonneg hdenpos.le 3)
      exact h2.trans (value_le ⟨hΓ.1.le, hΓ.2⟩ hs')

/-- **Theorem III.B3 (general-`γ` curvature envelope).** For any `γ ∈ [0,1]` and
`1 < Γ = -g < 4`, the quasi-equilibrium curvature at every coverage is bounded
by the exact envelope `f * frumkinMmax Γ`; the endpoint `γ = 1` (equivalently
`γ = 0` after `θ ↦ 1 - θ`) attains the maximum. -/
theorem frumkin_curvature_le_envelope (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (hΓ1 : 1 < -p.g) (h4 : -p.g < 4) (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η ≤
      p.f * frumkinMmax (-p.g) := by
  rw [deriv_frumkinResponse_comp p hc η]
  unfold frumkinQEcurvature
  set θ := frumkinTheta p c η
  set Γ := -p.g
  have hθ := frumkinTheta_mem p c η
  have hΓIoo : Γ ∈ Ioo 1 4 := ⟨by dsimp [Γ]; exact hΓ1, by dsimp [Γ]; exact h4⟩
  have hMpos := frumkinMmax_pos hΓIoo
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
  have hb0 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0.le hθ1.le
  have hDpos : 0 < 1 - Γ * (θ * (1 - θ)) := by
    have hb : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
    have h1 : Γ * (θ * (1 - θ)) ≤ Γ * (1 / 4) := mul_le_mul_of_nonneg_left hb (by linarith [hΓIoo.1])
    linarith [hΓIoo.2]
  have hrewrite : p.f * θ * (1 - θ) * (-(p.g * frumkinU θ p.γ + 1)) /
        (1 + p.g * θ * (1 - θ)) ^ 3
      = p.f * (θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1)) /
          (1 - Γ * (θ * (1 - θ))) ^ 3 := by
    dsimp [Γ]; ring
  rw [hrewrite]
  have hinner : θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1) / (1 - Γ * (θ * (1 - θ))) ^ 3
      ≤ frumkinMmax Γ := by
    by_cases hneg : Γ * frumkinU θ p.γ - 1 ≤ 0
    · have hnum : θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb0 hneg
      have hle0 : θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1) /
          (1 - Γ * (θ * (1 - θ))) ^ 3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (pow_nonneg hDpos.le 3)
      linarith
    · have hpos : 0 < Γ * frumkinU θ p.γ - 1 := lt_of_not_ge hneg
      have hu_le : frumkinU θ p.γ ≤ max (θ ^ 2) ((1 - θ) ^ 2) := by
        unfold frumkinU
        have hγ := p.γ_mem
        have hle1 : (1 - p.γ) * (1 - θ) ^ 2 ≤ (1 - p.γ) * max (θ ^ 2) ((1 - θ) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hγ.2])
        have hle2 : p.γ * θ ^ 2 ≤ p.γ * max (θ ^ 2) ((1 - θ) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hγ.1
        have hsum : (1 - p.γ) * max (θ ^ 2) ((1 - θ) ^ 2) +
            p.γ * max (θ ^ 2) ((1 - θ) ^ 2) = max (θ ^ 2) ((1 - θ) ^ 2) := by ring
        linarith
      have hmax_bound : Γ * frumkinU θ p.γ - 1 ≤
          max (Γ * θ ^ 2 - 1) (Γ * (1 - θ) ^ 2 - 1) := by
        have hmul : Γ * frumkinU θ p.γ ≤ Γ * max (θ ^ 2) ((1 - θ) ^ 2) :=
          mul_le_mul_of_nonneg_left hu_le (by linarith [hΓIoo.1])
        rw [mul_max_of_nonneg _ _ (by linarith [hΓIoo.1])] at hmul
        have hsub : max (Γ * θ ^ 2) (Γ * (1 - θ) ^ 2) - 1 =
            max (Γ * θ ^ 2 - 1) (Γ * (1 - θ) ^ 2 - 1) := by
          rcases le_total (Γ * θ ^ 2) (Γ * (1 - θ) ^ 2) with h | h
          · rw [max_eq_right h, max_eq_right (by linarith)]
          · rw [max_eq_left h, max_eq_left (by linarith)]
        linarith
      have hA : θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1) ≤
          max (θ * (1 - θ) * (Γ * θ ^ 2 - 1))
            (θ * (1 - θ) * (Γ * (1 - θ) ^ 2 - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hmax_bound hb0
        rw [mul_max_of_nonneg _ _ hb0] at hmul
        exact hmul
      have hE1 : θ * (1 - θ) * (Γ * θ ^ 2 - 1) =
          frumkinEnvelopeValue Γ θ * (1 - Γ * (θ * (1 - θ))) ^ 3 := by
        unfold frumkinEnvelopeValue
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 hDpos.ne')]
        ring
      have hE2 : θ * (1 - θ) * (Γ * (1 - θ) ^ 2 - 1) =
          frumkinEnvelopeValue Γ (1 - θ) * (1 - Γ * (θ * (1 - θ))) ^ 3 := by
        unfold frumkinEnvelopeValue
        have hden : 1 - Γ * ((1 - θ) * (1 - (1 - θ))) = 1 - Γ * (θ * (1 - θ)) := by ring
        rw [hden, show 1 - (1 - θ) = θ by ring]
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 hDpos.ne')]
        ring
      have hmaxE : max (frumkinEnvelopeValue Γ θ) (frumkinEnvelopeValue Γ (1 - θ)) ≤
          frumkinMmax Γ := by
        refine max_le (frumkinEnvelopeValue_le_mmax hΓIoo hθ) ?_
        exact frumkinEnvelopeValue_le_mmax hΓIoo
          ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      rw [div_le_iff₀ (pow_pos hDpos 3)]
      calc θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1)
          ≤ max (θ * (1 - θ) * (Γ * θ ^ 2 - 1))
              (θ * (1 - θ) * (Γ * (1 - θ) ^ 2 - 1)) := hA
        _ = max (frumkinEnvelopeValue Γ θ) (frumkinEnvelopeValue Γ (1 - θ)) *
              (1 - Γ * (θ * (1 - θ))) ^ 3 := by
            rw [hE1, hE2, max_mul_of_nonneg _ _ (pow_nonneg hDpos.le 3)]
        _ ≤ frumkinMmax Γ * (1 - Γ * (θ * (1 - θ))) ^ 3 :=
            mul_le_mul_of_nonneg_right hmaxE (pow_nonneg hDpos.le 3)
        _ = frumkinMmax Γ * (1 - Γ * (θ * (1 - θ))) ^ 3 := rfl
  have hfinal : p.f * (θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1)) /
      (1 - Γ * (θ * (1 - θ))) ^ 3 ≤ p.f * frumkinMmax Γ := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hinner p.f_pos.le
  exact hfinal

/-- **Theorem III.B3 (exact inversion, general `γ`).** In the globally stable
attractive regime `g < 0` and `-g < 4`, a positive curvature peak `M` forces
`-g ≥ Γ_min(M/f)`, the unique solution of `frumkinMmax Γ = M/f` on `(1,4)`. -/
theorem frumkin_gamma_min_le_of_peak (p : FrumkinParams) {c η M : ℝ} (hc : 0 < c)
    (hneg : p.g < 0) (hMpos : 0 < M) (h4 : -p.g < 4)
    (hM : M ≤ deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η) :
    frumkinGammaMin (M / p.f) ≤ -p.g := by
  have hΓ1 : 1 < -p.g := by
    by_contra hnot
    have hle : -p.g ≤ 1 := le_of_not_gt hnot
    have hnonpos := frumkin_curvature_nonpos_of_gamma_le_one p hc hneg hle η
    linarith
  have hcurv := frumkin_curvature_le_envelope p hc hΓ1 h4 η
  have hMle : M ≤ p.f * frumkinMmax (-p.g) := hM.trans hcurv
  have hm : 0 < M / p.f := div_pos hMpos p.f_pos
  have hspec := frumkinGammaMin_spec hm
  have hle : frumkinMmax (frumkinGammaMin (M / p.f)) ≤ frumkinMmax (-p.g) := by
    rw [hspec.2]
    exact (div_le_iff₀ p.f_pos).mpr (by linarith [hMle])
  by_contra hnot
  have hlt : -p.g < frumkinGammaMin (M / p.f) := lt_of_not_ge hnot
  have hstrict := frumkinMmax_strictMonoOn ⟨hΓ1, h4⟩ hspec.1 hlt
  linarith


end

end FormalChemResearch.ElectrocatalysisLimits
