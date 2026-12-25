module

public import FormalChemResearch.MullerQ2Atomic.Young

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

/-- Natural tail after the Ky Fan projection. Defect ε and one-body cost u
are dimensionless. Energies in the expansion are unscaled. -/
structure Rounding (Z a E hf correction : ℝ) where
  ε : ℝ
  u : ℝ
  positive : 0 ≤ ε
  tail : ε ≤ 4*u
  oneBody : ℝ
  direct : ℝ
  exchange : ℝ
  gap : u/2 ≤ oneBody
  hartree : -7*ε ≤ direct
  hardy : exchange ≤ 5*ε^a + 7*u
  expansion : Z^2*oneBody + Z*(direct-exchange-correction) ≤ E-hf

variable {Z a E H C : ℝ}

theorem Rounding.lower (r : Rounding Z a E H C) (z : 256 ≤ Z) :
    Z^2*(r.u/2) - Z*(7*r.ε + 5*r.ε^a + 7*r.u + C) ≤ E-H := by
  have b := mul_le_mul_of_nonneg_left r.gap (sq_nonneg Z)
  have c := mul_le_mul_of_nonneg_left (sub_le_sub r.hartree r.hardy) (by linarith : 0 ≤ Z)
  linarith [r.expansion]

theorem power_rounding (r : Rounding Z a E H 0) (z : 256 ≤ Z)
    (ha : 1/2 < a) (hb : a < 1) : H - coeff a/Z^decay a ≤ E := by
  have hz : 0 < Z := by linarith
  have hu : 0 ≤ r.u := by linarith [r.positive,r.tail]
  have b := mul_le_mul_of_nonneg_left r.tail (show 0 ≤ Z^2/16 + 7*Z by positivity)
  have c := mul_nonneg (show 0 ≤ Z^2/4-35*Z by nlinarith) hu
  linarith [r.lower z,young_minimum ha hb hz r.positive]

theorem chf_natural_orbital_rounding (r : Rounding Z 1 E H C) (z : 256 ≤ Z)
    (hc : C ≤ 16*r.u) : H ≤ E := by
  have a := r.lower z
  rw [Real.rpow_one] at a
  have b := mul_le_mul_of_nonneg_left (show 7*r.ε + 5*r.ε + 7*r.u + C ≤ 71*r.u by
    linarith [r.tail]) (show 0 ≤ Z by linarith)
  have c := mul_nonneg (show 0 ≤ Z^2/2 - 71*Z by nlinarith)
    (show 0 ≤ r.u by linarith [r.tail,r.positive])
  linarith

/-- x = Z √e, k = Z² κ in the coherent-reference expansion. -/
structure Coherent (Z ref E : ℝ) where
  x : ℝ
  k : ℝ
  kinetic : 0 ≤ k
  diag : ℝ
  off : ℝ
  exchange : ℝ
  block : x^2/6 + k/32 ≤ diag
  residual : -50*Real.sqrt 2*x/Z ≤ off
  hardy : exchange ≤ k + 4*x^2
  expansion : diag + off - exchange/Z ≤ E-ref

theorem hf_square_completion {ref : ℝ} (c : Coherent Z ref E) (hz : 256 ≤ Z) :
    ref - 10000/Z^2 ≤ E := by
  have z : 0 < Z := by linarith
  have b : c.exchange/Z ≤ (c.k+4*c.x^2)/256 :=
    (div_le_div_of_nonneg_right c.hardy z.le).trans
      (div_le_div_of_nonneg_left (by have := c.kinetic; positivity) (by norm_num) hz)
  have t : -10000/Z^2 ≤ c.x^2/8 - 50*Real.sqrt 2*c.x/Z := by
    field_simp
    nlinarith [sq_nonneg (c.x*Z-200*Real.sqrt 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have o := c.residual
  rw [neg_div] at t
  rw [neg_mul, neg_mul, neg_div] at o
  linarith [c.kinetic,c.expansion,c.block,sq_nonneg c.x]

def dipole : ℝ := 112/6561

structure PairTrial (Z ref E : ℝ) where
  coupling : ℝ
  excitation : ℝ
  distance : dipole - 8/Z ≤ coupling
  diagonal : excitation ≤ 3
  rayleigh : E - ref = ((dipole/6)^2*excitation - 2*(dipole/6)*coupling) /
    (1+(dipole/6/Z)^2)

theorem pair_gain {ref : ℝ} (q : PairTrial Z ref E) (h : 57397 ≤ Z) :
    E ≤ ref - gain := by
  have z : 0 < Z := by linarith
  have a : 8/Z ≤ dipole/2 := (div_le_iff₀ z).2 (by unfold dipole; linarith)
  have b : dipole/6/Z ≤ 1 := (div_le_iff₀ z).2 (by unfold dipole; linarith)
  have c := pow_le_pow_left₀ (by unfold dipole; positivity) b 2
  have v : E-ref ≤ -gain := by
    rw [q.rayleigh, div_le_iff₀ (by positivity : 0 < 1+(dipole/6/Z)^2)]
    have d := q.distance
    unfold gain dipole at *
    linarith [q.diagonal]
  linarith

structure HeLike (Z : ℝ) where
  hf : Spectrum
  exactStates : Spectrum
  chf : Spectrum
  power : ℝ → Spectrum
  reference : ℝ
  coherent : 256 ≤ Z → ∀ x, Coherent Z reference (hf.energy x)
  trial : exactStates.State
  pair : 57397 ≤ Z → PairTrial Z reference (exactStates.energy trial)
  chfDet : ∀ x, ∃ y, chf.energy y = hf.energy x
  chfTail : 256 ≤ Z → ∀ x, chf.energy x < hf.bottom →
    ∃ C, ∃ r : Rounding Z 1 (chf.energy x) hf.bottom C, C ≤ 16*r.u
  powerTail : 256 ≤ Z → ∀ a, 1/2 < a → a ≤ 1 → ∀ x,
    (power a).energy x < hf.bottom → Rounding Z a ((power a).energy x) hf.bottom 0

theorem chf_eq_hf (m : HeLike Z) (h : 256 ≤ Z) : m.chf.bottom = m.hf.bottom := by
  apply le_antisymm
  · apply m.hf.lower
    intro x
    obtain ⟨y,hy⟩ := m.chfDet x
    exact (m.chf.trial y).trans_eq hy
  · apply m.chf.lower
    intro x
    by_contra! b
    obtain ⟨_,r,hr⟩ := m.chfTail h x b
    exact b.not_ge (chf_natural_orbital_rounding r h hr)

theorem hf_separation (m : HeLike Z) (h : 57397 ≤ Z) :
    3*gain/4 ≤ m.hf.bottom - m.exactStates.bottom := by
  have b : 256 ≤ Z := by linarith
  have t : 10000/Z^2 ≤ gain/4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Z))]
    unfold gain
    linarith [pow_le_pow_left₀ (by norm_num) h 2]
  have l := m.hf.lower (fun x => hf_square_completion (m.coherent b x) b)
  linarith [pair_gain (m.pair h) h,m.exactStates.trial m.trial]

theorem chf_he_like_lower_bound_disproof (m : HeLike Z) (h : 57397 ≤ Z) :
    392/43046721 ≤ m.chf.bottom - m.exactStates.bottom ∧
    m.exactStates.bottom < m.chf.bottom := by
  rw [chf_eq_hf m (by linarith)]
  constructor <;> linarith [hf_separation m h,gain_values.2]

theorem power_functional_sharp_threshold_general (m : HeLike Z)
    (ha : 1/2 < a) (hb : a ≤ 1) (h : (cutoff a : ℝ) ≤ Z) :
    (if a = 1 then 392/43046721 else 784/129140163) ≤
      (m.power a).bottom - m.exactStates.bottom := by
  have t := cutoff_base h
  have z : 256 ≤ Z := by linarith
  have sep := hf_separation m t
  split
  · rename_i e
    subst a
    have b : m.hf.bottom ≤ (m.power 1).bottom := by
      apply Spectrum.lower
      intro x
      by_contra! w
      let r := m.powerTail z 1 ha hb x w
      exact w.not_ge (chf_natural_orbital_rounding r z (by linarith [r.tail,r.positive]))
    linarith [gain_values.2]
  · rename_i e
    have lt := lt_of_le_of_ne hb e
    have loss := threshold_loss ha lt h
    have b : m.hf.bottom - gain/4 ≤ (m.power a).bottom := by
      apply Spectrum.lower
      intro x
      by_cases w : (m.power a).energy x < m.hf.bottom
      · linarith [power_rounding (m.powerTail z a ha hb x w) z ha lt]
      · linarith [gain_values.1]
    linarith [gain_values.1]

theorem sharp_half (family : ∀ n : ℕ, HeLike n)
    (flss : ∀ n, ((family n).power (1/2)).bottom ≤ (family n).exactStates.bottom)
    (ha : 1/2 ≤ a) (hb : a ≤ 1) :
    (∀ n, ((family n).power a).bottom ≤ (family n).exactStates.bottom) ↔ a = 1/2 := by
  constructor
  · intro h
    by_contra e
    have k := power_functional_sharp_threshold_general (family (cutoff a))
      (lt_of_le_of_ne ha (Ne.symm e)) hb le_rfl
    split at k <;> linarith [h (cutoff a)]
  · rintro rfl
    exact flss

end FormalChemResearch.MullerQ2Atomic
