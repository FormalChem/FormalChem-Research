import Conjectures.LJ9GlobalMin.LJ9UpperAndWitness

open scoped Matrix.Norms.Frobenius
open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace LJ9GlobalMin
noncomputable section
variable {d N : ℕ}

def virialTerm (q : ℝ) := q⁻¹ ^ 6 - q⁻¹ ^ 3
def shiftedLjPair (s q : ℝ) := ljPair q + s * virialTerm q
def shiftedLjEnergy (s : ℝ) (X : Config d N) := ∑ p ∈ unorderedPairs N, shiftedLjPair s (sqDist X p.1 p.2)

-- Specialize the planar module's private star decomposition and line calculus to 3D.
private theorem sqDist_comm (X : Config d N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  unfold sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

private def retainedLJEnergy (X : Config 3 N) (i : Fin N) : ℝ :=
  ∑ p ∈ retainedPairs {i}, ljPair (sqDist X p.1 p.2)

private theorem ljEnergy_eq_retained_add_star (X : Config 3 N) (i : Fin N) :
    ljEnergy 3 N X = retainedLJEnergy X i +
      ∑ j ∈ Finset.univ.erase i, ljPair (sqDist X i j) := by
  have hsplit : retainedLJEnergy X i + (∑ p ∈ incidentPairs {i}, ljPair (sqDist X p.1 p.2)) =
      ljEnergy 3 N X :=
    Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
      (fun p => p.1 ∉ ({i} : Finset (Fin N)) ∧ p.2 ∉ ({i} : Finset (Fin N)))
      (fun p => ljPair (sqDist X p.1 p.2))
  rw [← hsplit]
  congr 1
  symm
  let edge (j : Fin N) := if i < j then (i, j) else (j, i)
  let other (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) :
      p ∈ incidentPairs {i} ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    simp only [incidentPairs, unorderedPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, not_and_or, not_not]
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [edge, not_lt_of_gt h, hmem, h]
    · simp [edge, hmem, h]
  · intro p hp
    rcases (hmem p).1 hp with ⟨hlt, h | h⟩
    · simpa [other, h] using (ne_of_gt (h ▸ hlt))
    · have hne := ne_of_lt (h ▸ hlt)
      simp [other, hne]
  · intro j hj
    have hne := Finset.ne_of_mem_erase hj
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
    · simp [edge, h, sqDist_comm X i j]

def translateParticle (X : Config 3 N) (i : Fin N) (u : Fin 3 → ℝ) (t : ℝ) : Config 3 N :=
  fun j a => if j = i then X j a + t * u a else X j a

private theorem retainedLJEnergy_translateParticle (X : Config 3 N) (i : Fin N)
    (u : Fin 3 → ℝ) (t : ℝ) :
    retainedLJEnergy (translateParticle X i u t) i = retainedLJEnergy X i := by
  unfold retainedLJEnergy
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hp).2
  simp [sqDist, translateParticle, Finset.notMem_singleton.mp ha, Finset.notMem_singleton.mp hb]

private theorem hasDerivAt_ljPair {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt ljPair (6 * q⁻¹ ^ 4 - 6 * q⁻¹ ^ 7) q := by
  have hinv := (hasDerivAt_id q).inv hq
  convert (hinv.pow 6).sub ((hinv.pow 3).const_mul 2) using 1
  · rfl
  · dsimp
    field_simp [hq]
    ring

private theorem ljPair_translateParticle_hasDerivAt (X : Config 3 N) (hfree : CollisionFree X)
    (i j : Fin N) (hij : i ≠ j) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => ljPair (sqDist (translateParticle X i u t) i j))
      ((12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
        coordDot (fun a => X i a - X j a) u) 0 := by
  let q := sqDist X i j
  let D := coordDot (fun a => X i a - X j a) u
  let v := coordDot u u
  have hdist (t : ℝ) : sqDist (translateParticle X i u t) i j =
      q + (2 * D) * t + v * t ^ 2 := by
    simp only [q, D, v, sqDist, coordDot, Fin.sum_univ_three, translateParticle,
      eq_self, ite_true, ite_eq_right hij.symm]
    ring
  have hpoly : HasDerivAt (fun t => q + (2 * D) * t + v * t ^ 2) (2 * D) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * D)).const_add q).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul v) using 1 <;> first | rfl | simp
  have hbase : q + (2 * D) * 0 + v * (0 : ℝ) ^ 2 = q := by simp
  have hcoeff : (6 * q⁻¹ ^ 4 - 6 * q⁻¹ ^ 7) * (2 * D) =
      (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * D := by ring
  have hcomp := (hasDerivAt_ljPair (hfree i j hij).ne').comp_of_eq 0 hpoly hbase.symm
  rw [hcoeff] at hcomp
  simp_rw [hdist]
  exact hcomp

theorem ljEnergy_hasDerivAt_translateParticle_zero (X : Config 3 N) (hfree : CollisionFree X)
    (i : Fin N) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => ljEnergy 3 N (translateParticle X i u t))
      (∑ j ∈ Finset.univ.erase i,
        (12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X j a) u) 0 := by
  simp_rw [ljEnergy_eq_retained_add_star _ i, retainedLJEnergy_translateParticle]
  exact (HasDerivAt.fun_sum (u := Finset.univ.erase i)
    (fun j hj => ljPair_translateParticle_hasDerivAt X hfree i j
      (Finset.ne_of_mem_erase hj).symm u)).const_add _

private theorem stationary_line_hasDerivAt (X D : Config 3 N)
    (hstat : GeneralRigidityUniqueness.Stationary (ljEnergy 3 N) X) :
    HasDerivAt (fun t : ℝ => ljEnergy 3 N (X + t • D)) 0 0 := by
  let Y : GeneralRigidityUniqueness.Points 3 N := X
  let V : GeneralRigidityUniqueness.Points 3 N := D
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add Y
  simp only [id_eq, one_smul] at hline
  have hderiv := hstat.1.hasFDerivAt
  rw [hstat.2] at hderiv
  have hbase : Y = Y + (0 : ℝ) • V := by simp
  exact hderiv.comp_hasDerivAt_of_eq 0 hline hbase

theorem stationary_force (X : Config 3 N) (hf : CollisionFree X)
    (hs : Stationary (ljEnergy 3 N) X) (i : Fin N) (u : Fin 3 → ℝ) :
    ∑ j ∈ Finset.univ.erase i, virialTerm (sqDist X i j) / sqDist X i j *
      coordDot (X i - X j) u = 0 := by
  let D : Config 3 N := fun k a => if k = i then u a else 0
  have hline (t : ℝ) : X + t • D = translateParticle X i u t := by
    funext k a
    by_cases hk : k = i <;> simp [D, translateParticle, hk, Pi.add_apply, Pi.smul_apply]
  have hzero := stationary_line_hasDerivAt X D hs
  simp_rw [hline] at hzero
  have h := (ljEnergy_hasDerivAt_translateParticle_zero X hf i u).unique hzero
  apply (mul_eq_zero.mp (show (-12 : ℝ) * _ = 0 from ?_)).resolve_left (by norm_num)
  rw [Finset.mul_sum, ← h]
  apply Finset.sum_congr rfl
  intro j _
  simp only [virialTerm, div_eq_mul_inv, Pi.sub_def]
  ring

theorem stationary_force_vector (X : Config 3 N) (hf : CollisionFree X)
    (hs : Stationary (ljEnergy 3 N) X) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, (virialTerm (sqDist X i j) / sqDist X i j) •
      (X i - X j) = 0 := by
  funext a
  simpa [Finset.sum_apply, coordDot, Pi.smul_apply] using
    stationary_force X hf hs i (fun b => if b = a then 1 else 0)

theorem stationary_virial_zero (X : Config 3 N) (hfree : CollisionFree X)
    (hstat : GeneralRigidityUniqueness.Stationary (ljEnergy 3 N) X) :
    (∑ p ∈ unorderedPairs N, ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) = 0 := by
  let virial (p : Fin N × Fin N) : ℝ := (sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3
  have hterm (p : Fin N × Fin N) (hp : p ∈ unorderedPairs N) :
      HasDerivAt (fun t : ℝ => ljPair (sqDist (X + t • X) p.1 p.2)) (-12 * virial p) 0 := by
    let q := sqDist X p.1 p.2
    have hq : q ≠ 0 := (hfree _ _ (Finset.mem_filter.mp hp).2.ne).ne'
    have hdist (t : ℝ) : sqDist (X + t • X) p.1 p.2 = (1 + t) ^ 2 * q := by
      unfold q sqDist
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hpoly : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * q) (2 * q) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const q)
    have hbase : (1 + (0 : ℝ)) ^ 2 * q = q := by simp
    have hcoeff : (6 * q⁻¹ ^ 4 - 6 * q⁻¹ ^ 7) * (2 * q) = -12 * virial p := by
      change _ = -12 * (q⁻¹ ^ 6 - q⁻¹ ^ 3)
      field_simp [hq]
      ring
    have hcomp := (hasDerivAt_ljPair hq).comp_of_eq 0 hpoly hbase.symm
    rw [hcoeff] at hcomp
    simp_rw [hdist]
    exact hcomp
  have hsum := HasDerivAt.fun_sum (u := unorderedPairs N) hterm
  have hzero := stationary_line_hasDerivAt X X hstat
  have h := hsum.unique (show HasDerivAt _ 0 0 from hzero)
  rw [← Finset.mul_sum] at h
  change _ * (∑ p ∈ unorderedPairs N, virial p) = 0 at h
  change (∑ p ∈ unorderedPairs N, virial p) = 0
  linarith only [h]

theorem stationary_shift (s : ℝ) (X : Config 3 N) (hf : CollisionFree X)
    (hs : Stationary (ljEnergy 3 N) X) : ljEnergy 3 N X = shiftedLjEnergy s X := by
  simp only [shiftedLjEnergy, shiftedLjPair,
    virialTerm, Finset.sum_add_distrib, ← Finset.mul_sum, stationary_virial_zero X hf hs,
    mul_zero, add_zero, ljEnergy]

def factor (s : ℝ) := (2+s)^2 / (4*(1+s))
def dilation (s : ℝ) := ((2+s)/(2*(1+s))) ^ (1/6 : ℝ)

theorem dilation_pair {s : ℝ} (hs : 0 ≤ s) (q : ℝ) :
    shiftedLjPair s q = factor s * ljPair (dilation s ^ 2 * q) := by
  have h : dilation s ^ 6 = (2+s)/(2*(1+s)) := by
    rw [dilation, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : ((dilation s ^ 2 * q)⁻¹)^3 = ((2+s)/(2*(1+s)))⁻¹ * q⁻¹^3 := by
    rw [mul_inv, mul_pow, inv_pow, ← pow_mul, h]
  unfold shiftedLjPair virialTerm ljPair factor
  by_cases hq : q = 0
  · simp [hq]
  rw [show ((dilation s ^ 2 * q)⁻¹)^6 = (((dilation s ^ 2 * q)⁻¹)^3)^2 by ring, h3]
  field_simp
  ring

theorem shifted_floor {s L : ℝ} (hs : 0 ≤ s) (X : Config d N) (hf : CollisionFree X)
    (hL : ∀ Z : Config d N, CollisionFree Z → L ≤ ljEnergy d N Z) :
    shiftedLjEnergy s X = factor s * ljEnergy d N (dilation s • X) ∧
    factor s * L ≤ shiftedLjEnergy s X := by
  have hd : 0 < dilation s := by unfold dilation; positivity
  have hq (i j : Fin N) : sqDist (dilation s • X) i j = dilation s ^ 2 * sqDist X i j := by
    simp only [sqDist, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, Finset.mul_sum]
  have he : shiftedLjEnergy s X = factor s * ljEnergy d N (dilation s • X) := by
    simp only [shiftedLjEnergy, ljEnergy,
      dilation_pair hs, hq, Finset.mul_sum]
  refine ⟨he, he.symm ▸ ?_⟩
  apply mul_le_mul_of_nonneg_left (hL _ ?_) (by unfold factor; positivity)
  intro i j hij
  rw [hq]
  exact mul_pos (sq_pos_of_pos hd) (hf i j hij)

theorem short_root : ljShortSq (1/8) < (8958/10000 : ℝ)^2 := by
  let τ : ℝ := 1/8
  have hb : 0 < 1 + Real.sqrt (1 - τ) := by positivity
  have hend : (ljShortSq τ)⁻¹ ^ 3 = 1 + Real.sqrt (1 - τ) := by
    rw [ljShortSq, ← Real.rpow_neg hb.le, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  have hr : (9353/10000 : ℝ) ≤ Real.sqrt (1 - τ) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num [τ])).2
    norm_num [τ]
  by_contra! h
  have hi := pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (8958/10000 : ℝ)^2) h) 3
  rw [one_div] at hi
  change (ljShortSq τ)⁻¹ ^ 3 ≤ _ at hi
  linarith

theorem weak_long {q : ℝ} (hq : (8958/10000 : ℝ)^2 ≤ q) (hw : -(1/8) ≤ ljPair q) :
    q⁻¹ ^ 3 ≤ 1 - Real.sqrt (7/8) := by
  convert ljPair_eliminates_short_weak (by norm_num) (short_root.trans_le hq) hw using 2
  norm_num

open scoped RealInnerProductSpace
abbrev Vec := EuclideanSpace ℝ (Fin 3)

theorem axial_split (x e : Vec) (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℝ, ∃ y : Vec, x = (z*r) • e + y ∧ ⟪e,y⟫ = 0 := by
  refine ⟨⟪e,x⟫ / r, x - ⟪e,x⟫ • e, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hr.ne', add_sub_cancel]
  · simp [inner_sub_right, real_inner_smul_right, he]

/-- The axis from the first endpoint to the second, with positive physical length. -/
theorem unit_axis (x : Vec) (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ ‖x‖ • (‖x‖⁻¹ • x) = x := by
  simp [norm_smul, smul_smul, norm_ne_zero_iff.mpr hx]

theorem axial_transverse_balance (X : Config 3 N) (hf : CollisionFree X)
    (hs : Stationary (ljEnergy 3 N) X) (i : Fin N)
    (e u : Vec) (he : ‖e‖ = 1) (hu : ⟪e,u⟫ = 0)
    (z : Fin N → ℝ) (r : ℝ) (y : Fin N → Vec)
    (hy : ∀ j, ⟪e,y j⟫ = 0)
    (hx : ∀ j, (WithLp.toLp 2 (X j - X i) : Vec) = (z j*r) • e + y j) :
    (∑ j ∈ Finset.univ.erase i, virialTerm (sqDist X i j) / sqDist X i j * (z j*r)) = 0 ∧
    (∑ j ∈ Finset.univ.erase i, virialTerm (sqDist X i j) / sqDist X i j * ⟪y j,u⟫) = 0 := by
  have h (v : Vec) : ∑ j ∈ Finset.univ.erase i, virialTerm (sqDist X i j) / sqDist X i j *
      ⟪(z j*r) • e + y j,v⟫ = 0 := by
    rw [← neg_zero, ← stationary_force X hf hs i (fun a => v a), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hx, ← mul_neg, coordDot, ← Finset.sum_neg_distrib, PiLp.inner_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp
    ring
  constructor
  · simpa [inner_add_left, real_inner_smul_left, he,
      show ∀ j, ⟪y j,e⟫ = 0 from fun j => by rw [real_inner_comm, hy]] using h e
  · simpa [inner_add_left, real_inner_smul_left, hu] using h u

theorem transverse_projection (y u : Vec) (hu : ‖u‖ = 1) :
    -‖y‖ ≤ ⟪y,u⟫ ∧ ⟪y,u⟫ ≤ ‖y‖ := by
  apply abs_le.mp
  simpa [hu] using abs_real_inner_le_norm y u

theorem contact_direction (e y : Vec) (hy : ⟪e,y⟫ = 0)
    (u₀ : Vec) (h₀ : ‖u₀‖ = 1) (hp : ⟪e,u₀⟫ = 0) :
    ∃ u : Vec, ‖u‖ = 1 ∧ ⟪e,u⟫ = 0 ∧ ⟪y,u⟫ = ‖y‖ ∧
      ∀ v : Vec, -‖v‖ ≤ ⟪v,u⟫ ∧ ⟪v,u⟫ ≤ ‖v‖ := by
  by_cases h : y = 0
  · exact ⟨u₀,h₀,hp,by simp [h],fun v => transverse_projection v u₀ h₀⟩
  have hn := norm_ne_zero_iff.mpr h
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by simp [norm_smul, hn]
  refine ⟨_,hu,by simp [real_inner_smul_right,hy],?_,fun v => transverse_projection v _ hu⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

theorem schur_distance (e y w : Vec) (he : ‖e‖ = 1) (hy : ⟪e,y⟫ = 0)
    (hw : ⟪e,w⟫ = 0) (r z t : ℝ) :
    ‖((z*r) • e + y) - ((t*r) • e + w)‖^2 = r^2*(z-t)^2 + ‖y-w‖^2 ∧
    r^2*(z-t)^2 + (‖y‖-‖w‖)^2 ≤ ‖((z*r) • e + y) - ((t*r) • e + w)‖^2 := by
  rw [add_sub_add_comm, ← sub_smul, norm_add_sq_real, real_inner_smul_left,
    inner_sub_right, hy, hw, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le y w) 2
  rw [sq_abs] at h
  constructor <;> linarith

/- Induced energies use half the ordered sum. Self terms vanish. -/
abbrev Group9 := Finset (Fin 9)
variable (s : ℝ) (X : Config 3 9)

def bond (i j : Fin 9) := shiftedLjPair s (sqDist X i j)
def crossSum (A B : Group9) := ∑ i ∈ A, ∑ j ∈ B, bond s X i j
def block (A : Group9) := (1/2 : ℝ) * crossSum s X A A

private theorem bond_symm (i j : Fin 9) : bond s X i j = bond s X j i := by
  unfold bond
  rw [sqDist_comm]

private theorem bond_self (i : Fin 9) : bond s X i i = 0 := by
  simp [bond, sqDist, shiftedLjPair, ljPair, virialTerm]

theorem block_energy {k : ℕ} (A : Group9) (e : Fin k ≃ ↥A) :
    block s X A = shiftedLjEnergy s (fun i => X (e i)) := by
  unfold shiftedLjEnergy
  rw [energy_half_sum (shiftedLjPair s) (fun i : Fin k => X (e i))]
  unfold block crossSum GeneralRigidityUniqueness.pairEnergy
  congr 1
  rw [← Finset.sum_attach, show A.attach = Finset.univ by rfl, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_attach, show A.attach = Finset.univ by rfl, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [bond_self]
  · rw [ite_eq_right h]
    rfl

theorem block_floor {k : ℕ} (A : Group9) (hc : A.card = k) {L : ℝ} (hs : 0 ≤ s)
    (hf : CollisionFree X) (hL : ∀ Z : Config 3 k, CollisionFree Z → L ≤ ljEnergy 3 k Z) :
    factor s * L ≤ block s X A := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = k by simpa)).symm
  rw [block_energy s X A e]
  exact (shifted_floor hs (fun i : Fin k => X (e i)) (fun i j h => hf (e i) (e j) fun he =>
    h (e.injective (Subtype.ext he))) hL).2

private theorem split_block {A B : Group9} (h : Disjoint A B) :
    block s X (A ∪ B) = block s X A + block s X B + crossSum s X A B := by
  have hc : crossSum s X B A = crossSum s X A B := by
    unfold crossSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => bond_symm s X j i
  unfold block crossSum at *
  simp only [Finset.sum_union h, Finset.sum_add_distrib]
  rw [hc]
  ring

private theorem pair_block (a b : Fin 9) (h : a ≠ b) :
    block s X {a,b} = bond s X a b := by
  simp [block, crossSum, h, bond_self, bond_symm s X b a]
  ring

theorem dual_seven (a b : Fin 9) (P : Group9) (hab : a ≠ b)
    (hAK : Disjoint ({0,1} : Group9) {a,b}) (hAP : Disjoint ({0,1} : Group9) P)
    (hKP : Disjoint ({a,b} : Group9) P)
    (hall : ({0,1} : Group9) ∪ ({a,b} ∪ P) = Finset.univ) (m : ℝ) :
    shiftedLjEnergy s X =
      (1-m)*block s X ({a,b} ∪ P) + m*block s X ({0,1} ∪ P) +
      (1-m)*bond s X 0 1 + crossSum s X {0,1} {a,b} +
      (1-m)*crossSum s X {0,1} P + m*bond s X a b + m*crossSum s X {a,b} P := by
  have he : shiftedLjEnergy s X = block s X Finset.univ := by
    let e : Fin 9 ≃ ↥(Finset.univ : Group9) :=
      ⟨fun i => ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    rw [block_energy s X _ e]
    rfl
  have hc : crossSum s X {0,1} ({a,b} ∪ P) =
      crossSum s X {0,1} {a,b} + crossSum s X {0,1} P := by
    simp only [crossSum, Finset.sum_union hKP, Finset.sum_add_distrib]
  rw [he, ← hall, split_block s X (Finset.disjoint_union_right.mpr ⟨hAK,hAP⟩),
    split_block s X hKP, split_block s X hAP, hc, pair_block s X a b hab,
    pair_block s X 0 1 (by decide)]
  ring

theorem seven_bounds (a b : Fin 9) (P : Group9) (hab : a ≠ b)
    (hd : Disjoint ({a,b} : Group9) P) {L₅ L₆ L₇ : ℝ}
    (h₅ : L₅ ≤ block s X P) (ha : L₆ ≤ block s X ({a} ∪ P))
    (hb : L₆ ≤ block s X ({b} ∪ P)) (h₇ : L₇ ≤ block s X ({a,b} ∪ P)) :
    max L₇ (max (L₅ + bond s X a b + crossSum s X {a,b} P)
      (L₆ + bond s X a b + crossSum s X {a,b} P / 2)) ≤ block s X ({a,b} ∪ P) := by
  refine max_le h₇ ?_
  rw [split_block s X hd, pair_block s X a b hab]
  have da : Disjoint ({a} : Group9) P := hd.mono_left (by simp)
  have db : Disjoint ({b} : Group9) P := hd.mono_left (by simp)
  rw [split_block s X da] at ha
  rw [split_block s X db] at hb
  have hz (i : Fin 9) : block s X {i} = 0 := by simp [block,crossSum,bond_self]
  rw [hz] at ha hb
  simp [crossSum, hab] at ha hb ⊢
  constructor <;> linarith

end
end LJ9GlobalMin
