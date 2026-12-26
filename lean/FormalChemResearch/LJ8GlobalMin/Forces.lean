module

public import FormalChemResearch.LJ8GlobalMin.Model
public import FormalChemResearch.LJ8GlobalMin.PairBounds

/-!
# Stationary-point identities: dilation, virial balance and axial force balance

The Lennard–Jones energy is smooth on collision-free configurations.  Along the
one-parameter dilation group and along single-particle translations, stationarity forces
the exact virial identities and the axial force balance used by the separation and
subcluster layers.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

variable {N : ℕ}

/-! ### Dilation and the virial identity -/

/-- Global dilation of a configuration by a scalar. -/
def dilate (σ : ℝ) (X : Config 3 N) : Config 3 N := fun i k => σ * X i k

theorem sqDist_dilate (X : Config 3 N) (σ : ℝ) (i j : Fin N) :
    sqDist (dilate σ X) i j = σ ^ 2 * sqDist X i j := by
  simp only [sqDist, dilate, dotProduct, Pi.sub_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The exact dilation formula for the energy. -/
theorem energy_dilate (X : Config 3 N) (σ : ℝ) :
    energy N (dilate σ X) =
      ∑ p ∈ unorderedPairs N,
        (σ⁻¹ ^ 12 * (sqDist X p.1 p.2)⁻¹ ^ 6 -
          2 * σ⁻¹ ^ 6 * (sqDist X p.1 p.2)⁻¹ ^ 3) := by
  rw [energy_eq_sum_unordered]
  apply Finset.sum_congr rfl
  intro p _
  simp only [sqDist_dilate, ljPair_eq, mul_inv_rev, ← inv_pow]
  ring

theorem energy_hasDerivAt_dilate_one (X : Config 3 N) :
    HasDerivAt (fun σ => energy N (dilate σ X))
      (-12 * ∑ p ∈ unorderedPairs N,
        ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) 1 := by
  have hinv : HasDerivAt (fun σ : ℝ => σ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hpair (q : ℝ) :
      HasDerivAt (fun σ : ℝ => σ⁻¹ ^ 12 * q⁻¹ ^ 6 - 2 * σ⁻¹ ^ 6 * q⁻¹ ^ 3)
        (-12 * (q⁻¹ ^ 6 - q⁻¹ ^ 3)) 1 := by
    convert ((hinv.pow 12).mul_const (q⁻¹ ^ 6)).sub
      (((hinv.pow 6).const_mul 2).mul_const (q⁻¹ ^ 3)) using 1
    norm_num
    ring
  have hsum := HasDerivAt.fun_sum (u := unorderedPairs N)
    (fun p _ => hpair (sqDist X p.1 p.2))
  simp_rw [energy_dilate]
  simpa only [Finset.mul_sum] using hsum

theorem stationary_virial_identity (X : Config 3 N)
    (hstat : HasDerivAt (fun σ => energy N (dilate σ X)) 0 1) :
    (∑ p ∈ unorderedPairs N,
      ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) = 0 := by
  have heq := (energy_hasDerivAt_dilate_one X).unique hstat
  linarith

/-- Virial shifting of the energy at a stationary point. -/
theorem energy_virial_shift (X : Config 3 N)
    (hstat : HasDerivAt (fun σ => energy N (dilate σ X)) 0 1) (shift : ℝ) :
    energy N X = ∑ p ∈ unorderedPairs N,
      ((1 + shift) * (sqDist X p.1 p.2)⁻¹ ^ 6 -
        (2 + shift) * (sqDist X p.1 p.2)⁻¹ ^ 3) := by
  have hv := stationary_virial_identity X hstat
  calc
    energy N X = energy N X + shift * (∑ p ∈ unorderedPairs N,
        ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) := by
      rw [hv, mul_zero, add_zero]
    _ = _ := by
      rw [energy_eq_sum_unordered, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [ljPair_eq]
      ring

/-- A stationary configuration has vanishing dilation derivative at scale `1`. -/
theorem Stationary.dilation {X : Config 3 N} (hs : Stationary N X) :
    HasDerivAt (fun t => energy N (dilate t X)) 0 1 := by
  have hd : HasDerivAt (fun t : ℝ => t - 1) 1 1 := (hasDerivAt_id' _).sub_const _
  have ht : HasDerivAt (fun t : ℝ => energy N (X + t • X)) 0 ((1 : ℝ) - 1) := by
    simpa using hs X
  have e : (fun t : ℝ => energy N (dilate t X)) =
      (fun t : ℝ => energy N (X + t • X)) ∘ (fun t : ℝ => t - 1) := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    funext i k
    simp [dilate]
    ring
  rw [e]
  simpa using ht.comp (h := fun t : ℝ => t - 1) 1 hd

/-- Stationarity rewritten in shifted virial form. -/
theorem Stationary.energy_shift {X : Config 3 N} (hs : Stationary N X) (s : ℝ) :
    energy N X = ∑ p ∈ unorderedPairs N,
      ((1 + s) * (sqDist X p.1 p.2)⁻¹ ^ 6 -
        (2 + s) * (sqDist X p.1 p.2)⁻¹ ^ 3) :=
  energy_virial_shift X hs.dilation s

/-! ### Single-particle translation and axial force balance -/

/-- Translate particle `i` by `t` times the direction `u`. -/
def translateParticle (X : Config 3 N) (i : Fin N) (u : Fin 3 → ℝ) (t : ℝ) : Config 3 N :=
  fun j a => if j = i then X j a + t * u a else X j a

/-- Coordinate dot product in `ℝ³`. -/
def coordDot (x y : Fin 3 → ℝ) : ℝ := ∑ a, x a * y a

theorem ljPair_translateParticle_hasDerivAt (X : Config 3 N) (hfree : CollisionFree X)
    (i j : Fin N) (hij : i ≠ j) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => ljPair (sqDist (translateParticle X i u t) i j))
      ((12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
        coordDot (fun a => X i a - X j a) u) 0 := by
  let q := sqDist X i j
  let d := coordDot (fun a => X i a - X j a) u
  let v := coordDot u u
  have hdist (t : ℝ) : sqDist (translateParticle X i u t) i j =
      q + (2 * d) * t + v * t ^ 2 := by
    simp [q, d, v, sqDist, dotProduct, coordDot, translateParticle, hij.symm,
      Fin.sum_univ_three]
    ring
  have hpoly : HasDerivAt (fun t => q + (2 * d) * t + v * t ^ 2) (2 * d) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * d)).const_add q).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul v) using 1 <;> first | rfl | simp
  have hq : q ≠ 0 := (hfree i j hij).ne'
  simp_rw [hdist, ljPair_eq]
  have hinv := hpoly.inv (show q + (2 * d) * 0 + v * (0 : ℝ) ^ 2 ≠ 0 by simpa using hq)
  convert (hinv.pow 6).sub ((hinv.pow 3).const_mul 2) using 1
  change (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * d = _
  norm_num
  field_simp [hq]
  ring

theorem inducedEnergy_translateParticle (X : Config 3 N) (i : Fin N)
    (u : Fin 3 → ℝ) (t : ℝ) :
    inducedEnergy (translateParticle X i u t) (Finset.univ.erase i) =
      inducedEnergy X (Finset.univ.erase i) := by
  unfold inducedEnergy
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hp).2
  have hna : p.1 ≠ i := Finset.ne_of_mem_erase ha
  have hnb : p.2 ≠ i := Finset.ne_of_mem_erase hb
  simp [sqDist, dotProduct, translateParticle, hna, hnb]

private theorem sqDist_comm' (X : Config 3 N) (i j : Fin N) : sqDist X i j = sqDist X j i :=
  sqDist_comm X i j

/-- Energy split around a single particle. -/
theorem energy_eq_induced_add_star (X : Config 3 N) (i : Fin N) :
    energy N X = inducedEnergy X (Finset.univ.erase i) +
      ∑ j ∈ Finset.univ.erase i, ljPair (sqDist X i j) := by
  rw [vertex_deletion_sound X (Finset.univ.erase i)]
  congr 1
  symm
  let edge (j : Fin N) := if i < j then (i, j) else (j, i)
  let other (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) :
      p ∈ incidentPairs (Finset.univ.erase i) ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    classical
    simp only [incidentPairs, unorderedPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true, not_and_or, not_not]
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hne with h | h
    · simp [edge, not_lt_of_gt h, hmem, h]
    · simp [edge, hmem, h]
  · intro p hp
    rcases (hmem p).1 hp with ⟨hlt, h | h⟩
    · simpa [other, h] using (ne_of_gt (h ▸ hlt))
    · have hne := ne_of_lt (h ▸ hlt)
      simp [other, hne]
  · intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases h : i < j <;> simp [edge, other, h, hne]
  · rintro ⟨a, b⟩ hp
    rcases (hmem (a, b)).1 hp with ⟨hlt, h | h⟩
    · change a = i at h
      subst a
      simp [edge, other, hlt]
    · change b = i at h
      subst b
      change a < i at hlt
      simp [edge, other, not_lt_of_gt hlt, ne_of_lt hlt]
  · intro j _
    by_cases h : i < j
    · simp [edge, h]
    · simp [edge, h, sqDist_comm' X i j]

/-- Directional derivative of the energy when a single particle is translated. -/
theorem energy_hasDerivAt_translateParticle_zero (X : Config 3 N) (hfree : CollisionFree X)
    (i : Fin N) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => energy N (translateParticle X i u t))
      (∑ j ∈ Finset.univ.erase i,
        (12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X j a) u) 0 := by
  have hfun : (fun t => energy N (translateParticle X i u t)) =
      fun t => inducedEnergy (translateParticle X i u t) (Finset.univ.erase i) +
        ∑ j ∈ Finset.univ.erase i, ljPair (sqDist (translateParticle X i u t) i j) := by
    funext t
    exact energy_eq_induced_add_star (translateParticle X i u t) i
  rw [hfun]
  have hconst : HasDerivAt (fun t => inducedEnergy (translateParticle X i u t)
      (Finset.univ.erase i)) 0 0 := by
    have e : (fun t => inducedEnergy (translateParticle X i u t) (Finset.univ.erase i)) =
        fun _ => inducedEnergy X (Finset.univ.erase i) := by
      funext t
      exact inducedEnergy_translateParticle X i u t
    rw [e]
    exact hasDerivAt_const 0 _
  have hsum : HasDerivAt (fun t => ∑ j ∈ Finset.univ.erase i,
      ljPair (sqDist (translateParticle X i u t) i j))
      (∑ j ∈ Finset.univ.erase i,
        (12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X j a) u) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ.erase i)
      (fun j hj => ljPair_translateParticle_hasDerivAt X hfree i j
        (Finset.ne_of_mem_erase hj).symm u)
  have hadd := hconst.add hsum
  convert hadd using 1
  simp

theorem stationary_axial_force_balance (X : Config 3 N) (hfree : CollisionFree X)
    (i j : Fin N) (hij : i ≠ j)
    (hstat : HasDerivAt
      (fun t => energy N (translateParticle X i (fun a => X i a - X j a) t)) 0 0) :
    12 * ((sqDist X i j)⁻¹ ^ 7 - (sqDist X i j)⁻¹ ^ 4) * sqDist X i j =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) := by
  have h := (energy_hasDerivAt_translateParticle_zero X hfree i
    (fun a => X i a - X j a)).unique hstat
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at h
  have hdot : coordDot (fun a => X i a - X j a) (fun a => X i a - X j a) = sqDist X i j := by
    simp only [coordDot, sqDist, dotProduct, Pi.sub_apply]
  rw [hdot] at h
  linear_combination -h

/-! ### The axial balance in pair-face form -/

/-- Virial summand `q⁻¹^6 - q⁻¹^3`. -/
def vir (q : ℝ) : ℝ := q⁻¹ ^ 6 - q⁻¹ ^ 3

/-- Projection of the `ik` edge on the axial direction. -/
def proj (d a b : ℝ) : ℝ := (a + d - b) / 2

/-- Axial force coefficient for the `ik` bond. -/
def force (d a b : ℝ) : ℝ := proj d a b / a * vir a

theorem Stationary.translate_hasDerivAt {X : Config 3 N} (hs : Stationary N X) (i : Fin N)
    (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => energy N (translateParticle X i u t)) 0 0 := by
  let V : Config 3 N := fun k => if k = i then u else 0
  have e (t : ℝ) : translateParticle X i u t = X + t • V := by
    funext k a
    by_cases hk : k = i
    · subst hk; simp [translateParticle, V]
    · simp [translateParticle, V, hk]
  simp_rw [e]
  exact hs V

theorem Stationary.axial {X : Config 3 N} (hs : Stationary N X) (hf : CollisionFree X)
    (i j : Fin N) (hne : i ≠ j) :
    vir (sqDist X i j) +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        force (sqDist X i j) (sqDist X i k) (sqDist X j k) = 0 := by
  let u : Fin 3 → ℝ := fun a => X i a - X j a
  have hd : HasDerivAt (fun t => energy N (translateParticle X i u t)) 0 0 :=
    hs.translate_hasDerivAt i u
  have hb := stationary_axial_force_balance X hf i j hne hd
  have hdot (k : Fin N) :
      coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) =
      proj (sqDist X i j) (sqDist X i k) (sqDist X j k) := by
    simp only [coordDot, proj, sqDist, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
    ring
  have hsum : ∀ k : Fin N,
      (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
        coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) =
        -12 * force (sqDist X i j) (sqDist X i k) (sqDist X j k) := by
    intro k
    rw [hdot k]
    unfold force vir
    ring
  simp_rw [hsum, ← Finset.mul_sum] at hb
  have hj : 12 * ((sqDist X i j)⁻¹ ^ 7 - (sqDist X i j)⁻¹ ^ 4) * sqDist X i j =
      12 * vir (sqDist X i j) := by
    unfold vir
    field_simp [(hf i j hne).ne']
  rw [hj] at hb
  linarith only [hb]

/-- The remaining six particles of an eight-particle configuration. -/
def otherSix (k : Fin 6) : Fin 8 := k.succ.succ

theorem sum_six_eq (f : Fin 8 → ℝ) :
    (∑ k ∈ ((Finset.univ : Finset (Fin 8)).erase 0).erase 1, f k) =
      ∑ k : Fin 6, f (otherSix k) := by
  have hset : ((Finset.univ : Finset (Fin 8)).erase 0).erase 1 =
      Finset.univ.image (otherSix : Fin 6 → Fin 8) := by decide
  rw [hset, Finset.sum_image]
  intro a _ b _ h
  have h' : a.val + 2 = b.val + 2 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem sum_six_eq' (f : Fin 8 → ℝ) :
    (∑ k ∈ ((Finset.univ : Finset (Fin 8)).erase 1).erase 0, f k) =
      ∑ k : Fin 6, f (otherSix k) := by
  have hset : ((Finset.univ : Finset (Fin 8)).erase 1).erase 0 =
      Finset.univ.image (otherSix : Fin 6 → Fin 8) := by decide
  rw [hset, Finset.sum_image]
  intro a _ b _ h
  have h' : a.val + 2 = b.val + 2 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Axial balance in the two-orientation form for the pair `0, 1` at `N = 8`. -/
theorem Stationary.balance8 {X : Config 3 8} (hs : Stationary 8 X) (hf : CollisionFree X) :
    (vir (sqDist X 0 1) +
        ∑ k : Fin 6, force (sqDist X 0 1) (sqDist X 0 (otherSix k))
          (sqDist X 1 (otherSix k)) = 0) ∧
    (vir (sqDist X 0 1) +
        ∑ k : Fin 6, force (sqDist X 1 0) (sqDist X 1 (otherSix k))
          (sqDist X 0 (otherSix k)) = 0) := by
  have a := hs.axial hf 0 1 (by decide)
  have b := hs.axial hf 1 0 (by decide)
  rw [sqDist_comm X 1 0] at b
  constructor
  · rw [sum_six_eq (fun k => force (sqDist X 0 1) (sqDist X 0 k) (sqDist X 1 k))] at a
    exact a
  · rw [sqDist_comm X 1 0]
    rw [sum_six_eq' (fun k => force (sqDist X 0 1) (sqDist X 1 k) (sqDist X 0 k))] at b
    exact b

end FormalChemResearch.LJ8GlobalMin
