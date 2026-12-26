module

public import FormalChemResearch.LJ8GlobalMin.Assembly
public import FormalChemResearch.LJ8GlobalMin.SubclusterFloors

/-!
# Part II — LJ9 conditional assembly and discharge of the L8 floor

The nine-particle layer is a **conditional soundness assembly**: its main
theorem takes an explicit `Replay Y R K basis` hypothesis (bounds, sliced-Hessian
strict-growth certificate, weak-graph partition, non-candidate exclusion,
candidate gluing) and constructs no `Replay` term in the kernel.  The dense
109,176-certificate replay of the published archive is the separate trust tier.

The upstream `L8` floor `L8 ≥ -19821489193 / 10⁹` is discharged directly from
Part I's LJ8 assembly theorem via `lj8_floor_of_assembly`.

The v4 `Replay` interface accepts the `StrictGrowth` conclusion directly; the
migrated legacy layer `Unconditional/LJ9/` retains the full
`SlicedHessianCertificate` interface (`Replay.cert`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ9GlobalMin

open FormalChemResearch.LJ8GlobalMin

/-- The LJ9 energy ceiling `U9 = -24113360433 / 10⁹`. -/
def U9 : ℝ := -(24113360433 : ℝ) / 10 ^ 9

/-- The rational `C_{2v}` witness configuration. -/
def c2vConfig : Config 3 9 :=
  let p : Config 3 9 :=
    ![![0, 0, 0],
      ![1109305, 5039231, 8413859], ![1109305, 5039231, -8413859],
      ![1109305, -5039231, 8413859], ![1109305, -5039231, -8413859],
      ![8894396, 0, 4917730], ![8894396, 0, -4917730],
      ![5689482, 8063334, 0], ![5689482, -8063334, 0]]
  fun i a => p i a / 10000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem c2v_witness : CollisionFree c2vConfig ∧ energy 9 c2vConfig < U9 := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      norm_num [sqDist, dotProduct, c2vConfig, Fin.sum_univ_three]
  · rw [energy_eq_sum_unordered]
    simp only [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [U9, ljPair_eq, sqDist, dotProduct, c2vConfig, Fin.sum_univ_three, Fin.lt_def]

/-! ### Sublevel compactness and attainment -/

/-- Origin-pinned sublevel set of the LJ9 energy. -/
def sublevel : Set (Config 3 9) :=
  {X | X 0 = 0 ∧ CollisionFree X ∧ energy 9 X ≤ U9}

/-- Separation and diameter bounds on the sublevel set. -/
structure Bounds where
  r : ℝ
  D : ℝ
  positive : 0 < r
  separation : ∀ X ∈ sublevel, ∀ i j, i ≠ j → r ^ 2 ≤ sqDist X i j
  diameter : ∀ X ∈ sublevel, ∀ i j, sqDist X i j ≤ D ^ 2

theorem sublevel_nonempty : sublevel.Nonempty := by
  refine ⟨c2vConfig, ?_, c2v_witness.1, c2v_witness.2.le⟩
  funext a
  fin_cases a <;> simp [c2vConfig]

theorem continuous_sqDist {N : ℕ} (i j : Fin N) :
    Continuous (fun X : Config 3 N => sqDist X i j) := by
  simp only [sqDist, dotProduct, Pi.sub_apply]
  fun_prop

theorem sublevel_compact (b : Bounds) : IsCompact sublevel := by
  let safe : Set (Config 3 9) :=
    {X | X 0 = 0 ∧ ∀ i j, i ≠ j → b.r ^ 2 ≤ sqDist X i j}
  have hs : IsClosed safe := by
    have he : safe = {X : Config 3 9 | X 0 = 0} ∩
        ⋂ i, ⋂ j : {j : Fin 9 // i ≠ j}, {X : Config 3 9 | b.r ^ 2 ≤ sqDist X i j.val} := by
      ext X
      exact ⟨fun h => ⟨h.1, Set.mem_iInter₂.mpr fun i j => h.2 i j.val j.property⟩,
        fun h => ⟨h.1, fun i j hn => Set.mem_iInter₂.mp h.2 i ⟨j, hn⟩⟩⟩
    rw [he]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_sqDist i j.val))
  have hf (X : Config 3 9) (hx : X ∈ safe) : CollisionFree X :=
    fun i j hn => (sq_pos_of_pos b.positive).trans_le (hx.2 i j hn)
  have hc : ContinuousOn (energy 9) safe :=
    fun X hx => (differentiableAt_energy X (hf X hx)).continuousAt.continuousWithinAt
  have hclosed : IsClosed sublevel := by
    have he : sublevel = safe ∩ energy 9 ⁻¹' Set.Iic U9 :=
      Set.ext fun X => ⟨fun h => ⟨⟨h.1, b.separation X h⟩, h.2.2⟩,
        fun h => ⟨h.1.1, hf X h.1, h.2⟩⟩
    rw [he]
    exact hc.preimage_isClosed_of_isClosed hs isClosed_Iic
  let box : Set (Config 3 9) := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Set.Icc (-|b.D|) |b.D|
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset hclosed ?_
  intro X hx i _ a _
  have ht := b.diameter X hx i 0
  have hg : X 0 = 0 := hx.1
  simp only [sqDist, dotProduct, hg, sub_zero, ← pow_two] at ht
  have h : X i a ^ 2 ≤ b.D ^ 2 := le_trans
    (Finset.single_le_sum (f := fun k => X i k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ a)) ht
  exact abs_le.mp (sq_le_sq.mp h)

theorem attain (b : Bounds) : ∃ X : Config 3 9, GlobalMinimizer 9 X := by
  obtain ⟨X, hx, hmin⟩ := (sublevel_compact b).exists_isMinOn sublevel_nonempty
    (show ContinuousOn (energy 9) sublevel from fun Z hz =>
      (differentiableAt_energy Z hz.2.1).continuousAt.continuousWithinAt)
  refine ⟨X, hx.2.1, ?_⟩
  intro Z hz
  by_cases hu : energy 9 Z ≤ U9
  · let W : Config 3 9 := fun i a => Z i a - Z 0 a
    have hd (i j : Fin 9) : sqDist W i j = sqDist Z i j := by
      simp [sqDist, dotProduct, W]
    have he : energy 9 W = energy 9 Z := by
      rw [energy_eq_sum_unordered, energy_eq_sum_unordered]
      apply Finset.sum_congr rfl
      intro p _
      rw [hd p.1 p.2]
    have hw : W ∈ sublevel := by
      refine ⟨by funext a; simp [W], ?_, he.trans_le hu⟩
      intro i j hij
      rw [hd]
      exact hz i j hij
    exact (hmin hw).trans_eq he
  · exact hx.2.2.trans (le_of_not_ge hu)

/-! ### Weak-graph partition and canonicalisation -/

/-- Weak graphs on nine particles, represented as sets of ordered pairs with `i < j`. -/
abbrev WeakGraph9 := Finset (Fin 9 × Fin 9)

/-- The weak-edge graph at threshold `τ`. -/
def tauWeakGraph (τ : ℝ) (X : Config 3 9) : WeakGraph9 :=
  Finset.univ.filter fun e : Fin 9 × Fin 9 =>
    e.1 < e.2 ∧ -τ ≤ ljPair (sqDist X e.1 e.2)

/-- The labelling orbit of a configuration at threshold `1/8`. -/
def orbit (X : Config 3 9) : Set WeakGraph9 :=
  Set.range fun σ : Equiv.Perm (Fin 9) => tauWeakGraph (1/8) (permute X σ)

theorem orbit_relabel (σ : Equiv.Perm (Fin 9)) (X : Config 3 9) :
    orbit (permute X σ) = orbit X := by
  ext g
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨π.trans σ, ?_⟩
    simp only
    have h : permute (permute X σ) π = permute X (π.trans σ) := by
      funext i a
      simp [permute]
    rw [h]
  · rintro ⟨π, rfl⟩
    refine ⟨π.trans σ.symm, ?_⟩
    simp only
    have h : permute (permute X σ) (π.trans σ.symm) = permute X π := by
      funext i a
      simp [permute]
    rw [h]

/-- Canonical (orbit-representative) weak graph of a configuration. -/
def canonical (X : Config 3 9) : WeakGraph9 :=
  Classical.choose (show (orbit X).Nonempty from ⟨_, 1, rfl⟩)

theorem canonical_relabel (σ : Equiv.Perm (Fin 9)) (X : Config 3 9) :
    canonical (permute X σ) = canonical X := by
  unfold canonical
  congr 1
  rw [orbit_relabel]

/-! ### The `Replay` interface and conditional assembly -/

/-- Conditional replay interface for the LJ9 theorem. -/
structure Replay (Y : Config 3 9) (R : ℝ) (K : ℕ) (basis : Fin 21 → Config 3 9) where
  bounds : Bounds
  slices : 0 < K
  strict : StrictGrowth (energy 9) Y R
  stationary : StationaryF (energy 9) Y
  free : CollisionFree Y
  upper : energy 9 Y ≤ U9
  excluded : Set WeakGraph9
  partition : ∀ X : Config 3 9, CollisionFree X → energy 9 X ≤ U9 →
    canonical X ∈ excluded ∨ canonical X = canonical Y
  exclude : ∀ X : Config 3 9, CollisionFree X → StationaryF (energy 9) X →
    energy 9 X ≤ U9 → canonical X ∈ excluded → False
  glue : ∀ X : Config 3 9, CollisionFree X → energy 9 X ≤ U9 →
    canonical X = canonical Y → StationaryF (energy 9) X →
    ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R

/-- The LJ9 conditional theorem: under `Replay Y R K basis`, the global minimisers
of the nine-particle energy are exactly the orbit of `Y`. -/
theorem lj9_global_optimality_and_uniqueness {Y : Config 3 9} {R : ℝ} {K : ℕ}
    {basis : Fin 21 → Config 3 9} (h : Replay Y R K basis) :
    GlobalMinimizer 9 Y ∧ ∀ X : Config 3 9, GlobalMinimizer 9 X ↔ congruent X Y := by
  exact global_optimality_and_uniqueness_of_stationary_gluing
    (E := energy 9) (Y := Y) (U := U9) (R := R)
    h.strict h.stationary h.free (fun A B hAB => energy_congruent hAB) h.upper
    (fun X hx _ => differentiableAt_energy X hx)
    canonical (canonical Y) h.excluded h.partition h.exclude (attain h.bounds) h.glue

/-! ### Vertex-deletion bound and discharge of the L8 floor -/

theorem energy_cast {m n : ℕ} (h : m = n) (Z : Config 3 n) :
    energy m (h ▸ Z) = energy n Z := by
  cases h
  rfl

theorem collisionFree_cast {m n : ℕ} (h : m = n) (Z : Config 3 n) :
    CollisionFree (h ▸ Z) ↔ CollisionFree Z := by
  cases h
  rfl

/-- Subcluster energy floors used by the LJ9 deletion filter. -/
def deletionFloor (k : ℕ) : ℝ :=
  if k = 1 then -(19821489193 : ℝ) / 10 ^ 9
  else if k = 2 then -(165053841681 : ℝ) / 10 ^ 10
  else -(3267 : ℝ) / 257

/-- Energy of the complement subcluster equals the energy of a configuration on
`N - |S|` particles. -/
theorem inducedEnergy_compl_eq {N : ℕ} (X : Config 3 N) (hf : CollisionFree X)
    (S : Finset (Fin N)) {L : ℝ}
    (hl : ∀ Z : Config 3 (N - S.card), CollisionFree Z → L ≤ energy (N - S.card) Z) :
    L ≤ inducedEnergy X Sᶜ := by
  let A := Sᶜ
  have hc : A.card = N - S.card := by simp [A, Finset.card_compl]
  let e := A.orderIsoOfFin hc
  let f : Fin (N - S.card) → Fin N := fun i => (e i).val
  have ht (i j : Fin (N - S.card)) : f i < f j ↔ i < j := e.lt_iff_lt
  have hn (i : Fin (N - S.card)) : f i ∈ Sᶜ := (e i).property
  have hi : Function.Injective f := fun a b hab => e.injective (Subtype.ext hab)
  have hE : energy (N - S.card) (fun i => X (f i)) = inducedEnergy X Sᶜ := by
    rw [energy_eq_sum_unordered, inducedEnergy]
    refine Finset.sum_nbij (fun p : Fin (N - S.card) × Fin (N - S.card) => (f p.1, f p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨?_, ⟨hn p.1, hn p.2⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht p.1 p.2).mpr hlt⟩
    · intro p _ q _ hpq
      exact Prod.ext (hi (congrArg Prod.fst hpq)) (hi (congrArg Prod.snd hpq))
    · rintro ⟨i, j⟩ hp
      obtain ⟨hu, hi', hj'⟩ := Finset.mem_filter.mp hp
      have hlt : i < j := (Finset.mem_filter.mp hu).2
      obtain ⟨a, ha⟩ := e.surjective ⟨i, hi'⟩
      obtain ⟨b, hb⟩ := e.surjective ⟨j, hj'⟩
      have h1 : f a = i := congrArg Subtype.val ha
      have h2 : f b = j := congrArg Subtype.val hb
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h1 h2⟩
      rw [← ht a b, h1, h2]
      exact hlt
    · intro p _
      rfl
  rw [← hE]
  exact hl _ (fun i j h => hf (f i) (f j) (hi.ne h))

/-- Deletion filter bound, given the subcluster floors `hl`. -/
theorem deletion_bound {X : Config 3 9} (hf : CollisionFree X) (hu : energy 9 X ≤ U9)
    (S : Finset (Fin 9)) (hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3)
    (hl : ∀ Z : Config 3 (9 - S.card), CollisionFree Z →
      deletionFloor S.card ≤ energy (9 - S.card) Z) :
    ((incidentPairs Sᶜ).filter fun p => -(1 / 8 : ℝ) ≤ ljPair (sqDist X p.1 p.2)).card ≤
      if S.card = 1 then 4 else if S.card = 2 then 8 else 10 := by
  by_contra! h
  have hL : deletionFloor S.card ≤ inducedEnergy X Sᶜ :=
    inducedEnergy_compl_eq X hf S hl
  have hb := weak_incident_count_lower_bound X Sᶜ (1 / 8) (deletionFloor S.card)
    (by norm_num) hL _ (Nat.succ_le_of_lt h)
  have hcard : (incidentPairs Sᶜ).card = Nat.choose 9 2 - Sᶜ.card.choose 2 :=
    incident_pairs_card Sᶜ
  have hcard' : Sᶜ.card = 9 - S.card := by simp [Finset.card_compl]
  rw [hcard, hcard'] at hb
  unfold U9 at hu
  have hc9 : Nat.choose 9 2 = 36 := by decide
  have hc8 : Nat.choose 8 2 = 28 := by decide
  have hc7 : Nat.choose 7 2 = 21 := by decide
  have hc6 : Nat.choose 6 2 = 15 := by decide
  rcases hk with h1 | h2 | h3
  · rw [h1, hc9, hc8] at hb
    norm_num [deletionFloor] at hb hu
    linarith only [hb, hu]
  · rw [h2, hc9, hc7] at hb
    norm_num [deletionFloor] at hb hu
    linarith only [hb, hu]
  · rw [h3, hc9, hc6] at hb
    norm_num [deletionFloor] at hb hu
    linarith only [hb, hu]

/-- L8 floor discharged from Part I. -/
theorem lj9_l8_floor
    (hLJ8 : ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper) :
    ∀ Z : Config 3 8, CollisionFree Z → -(19821489193 : ℝ) / 10 ^ 9 ≤ energy 8 Z :=
  lj8_floor_of_assembly hLJ8

/-- Deletion filter bound: `L7` and `L6` are discharged unconditionally from
the migrated Part I subcluster bounds (`lj7_energy_lower_bound`,
`lj6_energy_lower_bound`); `L8` is supplied by the caller as the Part I
assembly conclusion `hLJ8` (proved unconditionally in the external replay
root).  The global LJ9 theorem itself remains conditional on the explicit
`Replay` interface. -/
theorem deletion_bound_with_lj8
    (hLJ8 : ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper)
    {X : Config 3 9} (hf : CollisionFree X) (hu : energy 9 X ≤ U9)
    (S : Finset (Fin 9)) (hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3) :
    ((incidentPairs Sᶜ).filter fun p => -(1 / 8 : ℝ) ≤ ljPair (sqDist X p.1 p.2)).card ≤
      if S.card = 1 then 4 else if S.card = 2 then 8 else 10 := by
  refine deletion_bound hf hu S hk ?_
  intro Z hZ
  rcases hk with h1 | h2 | h3
  · have hc : 8 = 9 - S.card := by rw [h1]
    have hZ' : CollisionFree (hc ▸ Z) := (collisionFree_cast hc Z).mpr hZ
    have h := lj8_floor_of_assembly hLJ8 (hc ▸ Z) hZ'
    rw [energy_cast hc Z] at h
    have hfloor : deletionFloor S.card = -(19821489193 : ℝ) / 10 ^ 9 := by
      simp [deletionFloor, h1]
    rw [hfloor]; exact h
  · have hc : 7 = 9 - S.card := by rw [h2]
    have hZ' : CollisionFree (hc ▸ Z) := (collisionFree_cast hc Z).mpr hZ
    have h := lj7_energy_lower_bound (hc ▸ Z) hZ'
    rw [energy_cast hc Z] at h
    have hfloor : deletionFloor S.card = -(165053841681 : ℝ) / 10 ^ 10 := by
      simp [deletionFloor, h2]
    rw [hfloor]; exact h
  · have hc : 6 = 9 - S.card := by rw [h3]
    have hZ' : CollisionFree (hc ▸ Z) := (collisionFree_cast hc Z).mpr hZ
    have h := lj6_energy_lower_bound (hc ▸ Z) hZ'
    rw [energy_cast hc Z] at h
    have hfloor : deletionFloor S.card = -(3267 : ℝ) / 257 := by
      simp [deletionFloor, h3]
    rw [hfloor]; exact h

end FormalChemResearch.LJ9GlobalMin
