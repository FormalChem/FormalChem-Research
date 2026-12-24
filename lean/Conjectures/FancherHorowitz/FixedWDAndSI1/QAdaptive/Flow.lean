import Conjectures.FancherHorowitz.AdjointDualityC

/-! The circulation cone, its mass-one section and the adjoint gap at fixed potential. -/

open Relation Filter Topology

namespace FancherHorowitz.FixedWDAndSI1

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- Off-graph coordinates vanish. The zero flow belongs to the cone. -/
structure Circulation (G : Fin N → Fin N → Prop) (q : Fin N → Fin N → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ q a b
  support : ∀ a b, ¬ G a b → q a b = 0
  balance : ∀ a, ∑ b, q a b = ∑ b, q b a

def CirculationSimplex (G : Fin N → Fin N → Prop) : Set (Fin N → Fin N → ℝ) :=
  {q | Circulation G q ∧ (∑ a, ∑ b, q a b) = 1}

variable {q p : Fin N → Fin N → ℝ}

theorem Circulation.add (hq : Circulation G q) (hp : Circulation G p) :
    Circulation G (q + p) := by
  refine ⟨fun a b => add_nonneg (hq.nonneg a b) (hp.nonneg a b), fun a b he => ?_, fun a => ?_⟩
  · simp [hq.support a b he, hp.support a b he]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hq.balance a, hp.balance a]

theorem Circulation.smul (hq : Circulation G q) {t : ℝ} (ht : 0 ≤ t) :
    Circulation G (t • q) := by
  refine ⟨fun a b => mul_nonneg ht (hq.nonneg a b), fun a b he => ?_, fun a => ?_⟩
  · simp [hq.support a b he]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq.balance a]

theorem Circulation.mass_pos (hq : Circulation G q) (hne : q ≠ 0) :
    0 < ∑ a, ∑ b, q a b := by
  have hex : ∃ a b, 0 < q a b := by
    by_contra! h
    exact hne (funext fun a => funext fun b => le_antisymm (h a b) (hq.nonneg a b))
  obtain ⟨a, b, hb⟩ := hex
  exact hb.trans_le ((Finset.single_le_sum (fun j _ => hq.nonneg a j)
    (Finset.mem_univ b)).trans (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => hq.nonneg i j) (Finset.mem_univ a)))

theorem Circulation.normalize (hq : Circulation G q) (hne : q ≠ 0) :
    (∑ a, ∑ b, q a b)⁻¹ • q ∈ CirculationSimplex G := by
  have hm := hq.mass_pos hne
  exact ⟨hq.smul (inv_nonneg.mpr hm.le), by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hm.ne']⟩

/-- The trilinear gap, linear in the (possibly unnormalized) circulation. -/
def circulationEnergy (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (d : Fin N × Fin N → ℝ) (α : TreeFamily G) : ℝ :=
  ∑ a, ∑ b, q a b * ((v a - v b) * (G_factor d α a + d (a,b)))

variable (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)

theorem circulationEnergy_smul (α : TreeFamily G) (t : ℝ) (q : Fin N → Fin N → ℝ) :
    circulationEnergy (t • q) v d α = t * circulationEnergy q v d α := by
  simp only [circulationEnergy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem circulationEnergy_add (α : TreeFamily G) (q p : Fin N → Fin N → ℝ) :
    circulationEnergy (q + p) v d α = circulationEnergy q v d α + circulationEnergy p v d α := by
  simp only [circulationEnergy, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The winning family may depend on the entire circulation. -/
def AdaptiveBound (G : Fin N → Fin N → Prop) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) : Prop :=
  ∀ q ∈ CirculationSimplex G, ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
    0 ≤ circulationEnergy q v d α

variable (G) [DecidableRel G]

/-- The fixed-potential slice of the universal positive-rate adjoint bound. -/
def GlobalAdjointBound (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) : Prop :=
  ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
      (∑ r, adjObs G W v r * F_vec G W d r) ≤ ∑ r, adjObs G W v r * G_factor d α r

/-- The tree sums are constant by the maximum principle applied to incoming flux.
The multiplier is a single positive scalar, including for off-graph coordinates. -/
theorem balFlux_eq_of_circulation (hN : 2 ≤ N) (hConn : ∀ a b, ReflTransGen G a b)
    (hq : Circulation G q) (hpos : ∀ a b, G a b → 0 < q a b) :
    ∃ c : ℝ, 0 < c ∧ (∀ r, treeSum G q r = c) ∧ balFlux G q = c • q := by
  let t := treeSum G q
  have hflux (a b) : balFlux G q a b = t a * q a b := by
    by_cases he : G a b
    · simp [balFlux, he, t]
    · simp [balFlux, he, hq.support a b he]
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ t
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstep (a b) (he : G a b) (hb : t b = t r) : t a = t r := by
    have hz : (∑ j, (t b - t j) * q j b) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hq.balance b,
        ← hflux, sub_eq_zero]
      simpa only [hflux, ← Finset.mul_sum] using (balFlux_stationary G q b).symm
    have hn (j) : 0 ≤ (t b - t j) * q j b :=
      mul_nonneg (sub_nonneg.mpr (hb.symm ▸ hr j (Finset.mem_univ _))) (hq.nonneg j b)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz a (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (hpos a b he).ne')).symm.trans hb
  have ht (a) : t a = t r := by
    have hp := hConn a r
    induction hp using ReflTransGen.head_induction_on with
    | refl => rfl
    | head he _ ih => exact hstep _ _ he ih
  exact ⟨t r, treeSum_pos_of_connected G q hConn hpos r, ht,
    funext fun a => funext fun b => by rw [hflux, ht a]; rfl⟩

/-- A strictly positive point of the normalized polytope, constructed at unit rates. -/
theorem exists_positive_circulation (hN : 2 ≤ N) (hConn : ∀ a b, ReflTransGen G a b) :
    ∃ q ∈ CirculationSimplex G, ∀ a b, G a b → 0 < q a b := by
  let w : Fin N → Fin N → ℝ := fun _ _ => 1
  let z := balFlux G w
  have hp (a b) (he : G a b) : 0 < z a b := by
    rw [show z a b = treeSum G w a * w a b by simp [z, balFlux, he]]
    exact mul_pos (treeSum_pos_of_connected G w hConn (fun _ _ _ => one_pos) a) one_pos
  have hs (a b) (he : ¬ G a b) : z a b = 0 := by simp [z, balFlux, he]
  have hz : Circulation G z := by
    refine ⟨fun a b => ?_, hs, fun a => (balFlux_stationary G w a).symm⟩
    by_cases he : G a b
    · exact (hp a b he).le
    · exact (hs a b he).ge
  have hne : z ≠ 0 := by
    let a : Fin N := ⟨0, by omega⟩
    let b : Fin N := ⟨1, by omega⟩
    obtain ⟨T⟩ := trees_of_strongly_connected hConn b
    have h := hp a _ (T.valid_edge a (by simp [a, b]))
    intro hzero
    simp [hzero] at h
  exact ⟨_, hz.normalize hne, fun a b he => mul_pos (inv_pos.mpr (hz.mass_pos hne)) (hp a b he)⟩

/-- If every family loses at a boundary point, the finitely many strict losses
persist simultaneously along the segment to a positive circulation. -/
theorem adaptiveBound_of_globalAdjointBound (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) (h : GlobalAdjointBound G v d) :
    AdaptiveBound G v d := by
  classical
  intro q hq
  obtain ⟨p, hp, hpos⟩ := exists_positive_circulation G hN hConn
  let z (t : ℝ) := (1 - t) • q + t • p
  by_contra! hlose
  have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ α : {α // IsUniquelyConstructable G α},
      circulationEnergy (z t) v d α.val < 0 := by
    apply eventually_all.mpr
    intro α
    have hc : Continuous (fun t => circulationEnergy (z t) v d α.val) := by
      simp only [z, circulationEnergy_add, circulationEnergy_smul]
      fun_prop
    have h0 : circulationEnergy (z 0) v d α.val < 0 := by
      simpa [z] using hlose α.val α.property
    exact (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds h0))
  obtain ⟨t, ht, ht1, hneg⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and hl)).exists
  have hz := (hq.1.smul (sub_nonneg.mpr ht1.le)).add (hp.1.smul (le_of_lt ht))
  have hzpos (a b) (he : G a b) : 0 < z t a b :=
    add_pos_of_nonneg_of_pos ((hq.1.smul (sub_nonneg.mpr ht1.le)).nonneg a b)
      (mul_pos ht (hpos a b he))
  obtain ⟨c, hc, _, hflux⟩ := balFlux_eq_of_circulation G hN hConn hz hzpos
  obtain ⟨α, hu, ha⟩ := h (z t) hzpos
  have hgap : 0 ≤ ∑ r, adjObs G (z t) v r * (G_factor d α r - F_vec G (z t) d r) := by
    simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using ha
  rw [adjoint_trilinear_gap_all_N G _ (fun a b he => (hzpos a b he).le)] at hgap
  change balFlux G (z t) = c • z t at hflux
  rw [hflux] at hgap
  have he : 0 ≤ circulationEnergy (c • z t) v d α := by
    simpa only [circulationEnergy, mul_assoc] using hgap
  rw [circulationEnergy_smul] at he
  exact (mul_neg_of_pos_of_neg hc (hneg ⟨α, hu⟩)).not_ge he

end

end FancherHorowitz.FixedWDAndSI1
