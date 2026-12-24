import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive.Reduction

/-!
For each fixed potential, the global adjoint bound is equivalent both to a
single winning family per normalized circulation and to one common mixture
with a Bellman–Ford potential. Quantifying over potentials recovers Conjecture C.
-/

open Relation Finset

namespace FancherHorowitz.FixedWDAndSI1

noncomputable section

/-- Finite-dimensional alternative for a convex set containing the origin.
Separating the open losing orthant avoids any closed-image assumption. -/
private theorem separate_losses {ι : Type} [Fintype ι] (U : ι → Prop)
    (S : Set (ι → ℝ)) (hc : Convex ℝ S) (hz : 0 ∈ S)
    (win : ∀ x ∈ S, ∃ i, U i ∧ 0 ≤ x i) :
    ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ (∀ i, ¬ U i → θ i = 0) ∧
      (∑ i, θ i = 1) ∧ ∀ x ∈ S, 0 ≤ ∑ i, θ i * x i := by
  classical
  let L : Set (ι → ℝ) := {x | ∀ i, U i → x i < 0}
  have hl : Convex ℝ L := by
    intro x hx y hy a b ha hb hab i hi
    have h₁ := hx i hi
    have h₂ := hy i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_add] at hab
      simpa [← h, hab] using h₂
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h h₁) (mul_nonpos_of_nonneg_of_nonpos hb h₂.le)
  have hop : IsOpen L := by
    have heq : L = ⋂ i : {i // U i}, {x : ι → ℝ | x i.val < 0} := by
      ext x
      simp [L]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply _) continuous_const
  have hd : Disjoint L S := Set.disjoint_left.mpr fun {x} hx hs => by
    obtain ⟨i, hi, hw⟩ := win x hs
    exact (hx i hi).not_ge hw
  obtain ⟨f, u, hL, hS⟩ := geometric_hahn_banach_open hl hop hc hd
  have hu : u ≤ 0 := by simpa using hS _ hz
  have hf : 0 < f 1 := by
    have hn : -(1 : ι → ℝ) ∈ L := fun _ _ => by simp
    simpa using (hL _ hn).trans_le hu
  have hu' : 0 ≤ u := by
    by_contra! h
    have hn : (u / f 1) • (1 : ι → ℝ) ∈ L := fun i _ => by
      simpa using div_neg_of_neg_of_pos h hf
    have ht := hL _ hn
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hf.ne'] at ht
    exact (lt_irrefl _ ht)
  have hpos (x : ι → ℝ) (hx : ∀ i, U i → 0 ≤ x i) : 0 ≤ f x := by
    by_contra! h
    have hn : (f x / f 1) • (1 : ι → ℝ) - x ∈ L := by
      intro i hi
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact sub_neg.mpr ((div_neg_of_neg_of_pos h hf).trans_le (hx i hi))
    have ht := (hL _ hn).trans_le hu
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf.ne', sub_self] at ht
    exact lt_irrefl _ ht
  let θ (i : ι) := f (Pi.single i 1) / f 1
  have hrepr (x : ι → ℝ) : ∑ i, θ i * x i = f x / f 1 := by
    conv_rhs =>
      rw [show x = ∑ i, x i • Pi.single i (1 : ℝ) by
        simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_div, θ, div_mul_eq_mul_div]
    exact sum_congr rfl fun i _ => by rw [mul_comm]
  refine ⟨θ, fun i => div_nonneg (hpos _ ?_) hf.le, fun i hi => ?_, ?_, fun x hx => ?_⟩
  · intro j _
    by_cases h : j = i <;> simp [h]
  · have hneg := hpos (-Pi.single i 1) (fun j hj => by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp [hji])
    rw [map_neg, neg_nonneg] at hneg
    have hn := hpos (Pi.single i 1) (fun j _ => by by_cases h : j = i <;> simp [h])
    simp [θ, le_antisymm hneg hn]
  · simpa only [Pi.one_apply, mul_one, div_self hf.ne'] using hrepr 1
  · rw [hrepr]
    exact div_nonneg (hu'.trans (hS x hx)) hf.le

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)

/-- A single mixture is nonnegative on the entire cone, including zero. -/
theorem mixed_energy_of_forall_circulation (hConn : ∀ a b, ReflTransGen G a b)
    (h : AdaptiveBound G v d) :
    ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
      ∀ q, Circulation G q → 0 ≤ ∑ α, θ α * circulationEnergy q v d α := by
  let S := (fun q (α : TreeFamily G) => circulationEnergy q v d α) '' {q | Circulation G q}
  have hc : Convex ℝ S := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩ a b ha hb _
    refine ⟨a • q + b • p, ((Circulation.smul hq ha).add (Circulation.smul hp hb)), ?_⟩
    funext α
    simp only [circulationEnergy_add, circulationEnergy_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hz : 0 ∈ S := ⟨0, ⟨by simp, by simp, by simp⟩, by ext; simp [circulationEnergy]⟩
  have hw : ∀ x ∈ S, ∃ α, IsUniquelyConstructable G α ∧ 0 ≤ x α := by
    rintro _ ⟨q, hq, rfl⟩
    change Circulation G q at hq
    by_cases hn : q = 0
    · obtain ⟨α, hα⟩ := (uniqueFamilies_finite_nonempty G hConn).2
      exact ⟨α, hα, by simp [hn, circulationEnergy]⟩
    obtain ⟨α, hα, he⟩ := h _ (hq.normalize hn)
    rw [circulationEnergy_smul] at he
    exact ⟨α, hα, nonneg_of_mul_nonneg_right he (inv_pos.mpr (hq.mass_pos hn))⟩
  obtain ⟨θ, hn, hs, hm, hw'⟩ := separate_losses _ S hc hz hw
  exact ⟨θ, ⟨hn, hs, hm⟩, fun q hq => hw' _ ⟨q, hq, rfl⟩⟩

/-- The normalized circulation test implies one common dual certificate. No
connectivity assumption beyond strong connectivity or restriction on levels is used. -/
theorem minimax_theta_phi_of_forall_circulation (hConn : ∀ a b, ReflTransGen G a b)
    (h : AdaptiveBound G v d) :
    ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤
        (v a - v b) * ((∑ α, θ α * G_factor d α a) + d (a,b)) := by
  obtain ⟨θ, hθ, hmix⟩ := mixed_energy_of_forall_circulation G v d hConn h
  let c (e : Fin N × Fin N) :=
    (v e.1 - v e.2) * ((∑ α, θ α * G_factor d α e.1) + d e)
  refine ⟨θ, hθ, exists_potential_of_cycle_nonneg G c (fun C => ?_)⟩
  rw [← cycleCirculation_sum C (fun a b => c (a,b))]
  refine (hmix _ (cycleCirculation_mem C)).trans_eq ?_
  simp only [circulationEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = cycleCirculation C a b * ((v a - v b) *
        ((∑ α, θ α * G_factor d α a) + (∑ α, θ α) * d (a,b))) := by
      simp only [Finset.sum_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun α _ => by ring
    _ = _ := by rw [hθ.2.2, one_mul]

/-- Fixed potential. Rates are chosen after the potential and before the family. -/
theorem globalAdjointBound_iff_forall_circulation_single_family
    (hN : 2 ≤ N) (hConn : ∀ a b, ReflTransGen G a b) :
    GlobalAdjointBound G v d ↔ AdaptiveBound G v d := by
  refine ⟨adaptiveBound_of_globalAdjointBound G v d hN hConn, fun h W hW => ?_⟩
  obtain ⟨θ, hθ, φ, hφ⟩ := minimax_theta_phi_of_forall_circulation G v d hConn h
  exact (globalW_potential_implies_adjObs_bound G v d θ hθ φ hφ W
    (fun a b he => (hW a b he).le)).2

theorem adaptiveBound_iff_mixed_potential (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) :
    AdaptiveBound G v d ↔ ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤
        (v a - v b) * ((∑ α, θ α * G_factor d α a) + d (a,b)) := by
  refine ⟨minimax_theta_phi_of_forall_circulation G v d hConn, ?_⟩
  rintro ⟨θ, hθ, φ, hφ⟩
  apply (globalAdjointBound_iff_forall_circulation_single_family G v d hN hConn).mp
  exact fun W hW => (globalW_potential_implies_adjObs_bound G v d θ hθ φ hφ W
    (fun a b he => (hW a b he).le)).2

/-- The same fixed-potential test also covers vanishing rates for the adjoint
inequality, without assigning a positive stationary distribution at those rates. -/
theorem nonnegativeRates_iff_forall_circulation_single_family (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) :
    (∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 ≤ W a b) →
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
        (∑ r, adjObs G W v r * F_vec G W d r) ≤ ∑ r, adjObs G W v r * G_factor d α r) ↔
      AdaptiveBound G v d := by
  constructor
  · intro h
    exact adaptiveBound_of_globalAdjointBound G v d hN hConn fun W hw =>
      h W fun a b he => (hw a b he).le
  · intro h W hw
    obtain ⟨θ, hθ, φ, hφ⟩ := minimax_theta_phi_of_forall_circulation G v d hConn h
    exact (globalW_potential_implies_adjObs_bound G v d θ hθ φ hφ W hw).2

/-- Full fixed-data Conjecture C over all strictly positive rates. The outer
universal potential is essential. The circulation may lie on the boundary. -/
theorem conjectureC_iff_forall_circulation_single_family (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) :
    (∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) → ConjectureC G W d) ↔
      ∀ v, AdaptiveBound G v d := by
  have : NeZero N := ⟨by omega⟩
  constructor
  · intro h v
    apply (globalAdjointBound_iff_forall_circulation_single_family G v d hN hConn).mp
    exact fun W hw => (conjectureC_iff_forall_adjObs_bound G W hConn hw d).mp (h W hw) v
  · intro h W hw
    apply (conjectureC_iff_forall_adjObs_bound G W hConn hw d).mpr
    exact fun v => (globalAdjointBound_iff_forall_circulation_single_family G v d hN hConn).mpr
      (h v) W hw

/-- Sparse reduction for fixed edge data. The support is that of the tested
circulation. The family set is always that of the original graph. -/
theorem conjectureC_iff_sparse_circulations (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) :
    (∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) → ConjectureC G W d) ↔
      ∀ v, ∀ q ∈ CirculationSimplex G, IndependentFlowSupport v q →
        (flowSupport q).card ≤ 2 * N - 2 →
        ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧ 0 ≤ circulationEnergy q v d α := by
  rw [conjectureC_iff_forall_circulation_single_family G d hN hConn]
  exact forall_congr' fun v => adaptiveBound_iff_sparse hN hConn v d

/-- Coefficient of an individual edge perturbation at fixed flow and potential. -/
def arcResidual (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    {G : Fin N → Fin N → Prop} (α : TreeFamily G) (e : Fin N × Fin N) : ℝ :=
  (∑ r, (∑ b, q r b * (v r - v b)) * M_mat α r e) + q e.1 e.2 * (v e.1 - v e.2)

omit [DecidableRel G] in
theorem circulationEnergy_eq_residual_sum (q : Fin N → Fin N → ℝ) (α : TreeFamily G) :
    circulationEnergy q v d α = ∑ e, arcResidual q v α e * d e := by
  simp only [arcResidual, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type (fun e : Fin N × Fin N => q e.1 e.2 * (v e.1 - v e.2) * d e)]
  simp only [circulationEnergy, G_factor, mul_add, Finset.sum_add_distrib, mul_assoc,
    Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun a _ => by rw [Finset.sum_comm]

/-- A certificate for all edge data, at a *single* flow and potential.
Its weights may vary with both variables. -/
def ArcMixture (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧ ∀ e, ∑ α, θ α * arcResidual q v α e = 0

/-- Eliminating the perturbation by the same separation argument gives an
equality on each arc, with no optimization over perturbation directions left. -/
theorem forall_data_iff_arcMixture (q : Fin N → Fin N → ℝ) :
    (∀ d, ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
      0 ≤ circulationEnergy q v d α) ↔ ArcMixture G q v := by
  let E (d : Fin N × Fin N → ℝ) (α : TreeFamily G) := ∑ e, arcResidual q v α e * d e
  simp_rw [circulationEnergy_eq_residual_sum]
  constructor
  · intro h
    have hc : Convex ℝ (Set.range E) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b _ _ _
      refine ⟨a • x + b • y, ?_⟩
      funext α
      simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hz : 0 ∈ Set.range E := ⟨0, by ext; simp [E]⟩
    obtain ⟨θ, hn, hs, hm, hmix⟩ := separate_losses (IsUniquelyConstructable G) _ hc hz
      (by rintro _ ⟨x, rfl⟩; exact h x)
    refine ⟨θ, ⟨hn, hs, hm⟩, fun e => ?_⟩
    have htest (t : ℝ) := hmix _ ⟨Pi.single e t, rfl⟩
    have hp := htest 1
    have hm' := htest (-1)
    simp [E, Pi.single_apply, mul_ite] at hp hm'
    exact le_antisymm hm' hp
  · rintro ⟨θ, hθ, hz⟩ d
    have hsum : ∑ α, θ α * E d α = 0 := by
      simp only [E, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero]
    by_contra! hneg
    have hex : ∃ α, 0 < θ α := by
      by_contra! hle
      exact (show (1 : ℝ) ≤ 0 from hθ.2.2 ▸ (sum_nonpos (s := univ) fun α _ => hle α)).not_gt
        one_pos
    obtain ⟨α, ha⟩ := hex
    have hu (β) (hb : 0 < θ β) : IsUniquelyConstructable G β :=
      by_contra fun h => hb.ne' (hθ.2.1 β h)
    have hlt : ∑ β, θ β * E d β < ∑ _β : TreeFamily G, (0 : ℝ) := by
      refine sum_lt_sum (fun β _ => ?_) ⟨α, mem_univ _, mul_neg_of_pos_of_neg ha (hneg α (hu α ha))⟩
      rcases (hθ.1 β).eq_or_lt with he | he
      · rw [← he, zero_mul]
      · exact (mul_neg_of_pos_of_neg he (hneg β (hu β he))).le
    simp [hsum] at hlt

/-- Equivalent all-data target for a fixed graph. -/
theorem forall_conjectureC_iff_forall_arcMixture (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) :
    (∀ d, ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) → ConjectureC G W d) ↔
      ∀ q ∈ CirculationSimplex G, ∀ v, ArcMixture G q v := by
  constructor
  · intro h q hq v
    exact (forall_data_iff_arcMixture G v q).mp fun d =>
      (conjectureC_iff_forall_circulation_single_family G d hN hConn).mp (h d) v q hq
  · intro h d
    exact (conjectureC_iff_forall_circulation_single_family G d hN hConn).mpr fun v q hq =>
      (forall_data_iff_arcMixture G v q).mpr (h q hq v) d

/-- Simultaneously eliminate the perturbation and restrict to independent
supports. Here the mixture may depend on both the potential and the circulation. -/
theorem forall_conjectureC_iff_sparse_arcMixture (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) :
    (∀ d, ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) → ConjectureC G W d) ↔
      ∀ v, ∀ q ∈ CirculationSimplex G, IndependentFlowSupport v q →
        (flowSupport q).card ≤ 2 * N - 2 → ArcMixture G q v := by
  constructor
  · intro h v q hq _ _
    exact (forall_conjectureC_iff_forall_arcMixture G hN hConn).mp h q hq v
  · intro h d
    exact (conjectureC_iff_sparse_circulations G d hN hConn).mpr fun v q hq hi hc =>
      (forall_data_iff_arcMixture G v q).mpr (h v q hq hi hc) d

end

end FancherHorowitz.FixedWDAndSI1
