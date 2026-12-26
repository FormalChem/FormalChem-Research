module

public import FormalChemResearch.Morse8GlobalMin.SlicedHessian
public import FormalChemResearch.Morse8GlobalMin.Localization

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open Matrix
open scoped BigOperators

/-! ### Congruence invariance, localization transport, and conditional assembly -/

theorem relabel_eq_relabelP (σ : Equiv.Perm (Fin 8)) (X : Config) :
    relabel σ X = relabelP σ X := by
  funext i a
  rfl

theorem energy_relabelP (σ : Equiv.Perm (Fin 8)) (X : Config) :
    energy (relabelP σ X) = energy X := by
  rw [← relabel_eq_relabelP]
  exact energy_relabel σ X

theorem energy_act (g : RigidMotion 3) (X : Config) : energy (g.act X) = energy X := by
  let Xp : Points 3 8 := X
  have hX : X = (Xp : Config) := rfl
  rw [hX]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := g.orthogonal
  have hQ : Q ∈ orthogonalGroup (Fin 3) ℝ := g.orthogonal.property
  have hQT : Qᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ
    simpa [transpose_transpose] using h
  have h1 : g.act Xp = Common.rigid (Xp * Q) 1 g.translation := by
    funext i a
    simp [Q, RigidMotion.act, translate, Common.rigid, one_mulVec]
  rw [h1, energy_rigid 1 g.translation (one_mem _) (Xp * Q)]
  have h2 : ((Xp * Q : Matrix (Fin 8) (Fin 3) ℝ) : Config) = Common.rigid Xp Qᵀ 0 := by
    funext i a
    simp [Common.rigid, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  rw [h2, energy_rigid Qᵀ 0 hQT Xp]

theorem energy_congruent {X Y : Config} (h : congruent X Y) : energy X = energy Y := by
  obtain ⟨σ, g, rfl⟩ := h
  rw [energy_act g (relabelP σ X), energy_relabelP σ X]

theorem congruent_globalMinimizer {X Y : Config} (h : congruent X Y) :
    GlobalMinimizer (energyN (n := 8)) X ↔ GlobalMinimizer (energyN (n := 8)) Y := by
  have hE : energyN (n := 8) X = energyN (n := 8) Y := by
    simpa [energy, energyN] using energy_congruent h
  have hF := congruent_collisionFree h
  unfold GlobalMinimizer
  rw [hF, hE]

theorem global_minimizer_stationary {X : Config} (hmin : GlobalMinimizer (energyN (n := 8)) X)
    (hdiff : DifferentiableAt ℝ (energyN (n := 8)) X) :
    Stationary (energyN (n := 8)) X := by
  have hminOn : IsMinOn (energyN (n := 8)) {Z : Config | CollisionFree Z} X :=
    isMinOn_iff.mpr hmin.2
  exact ⟨hdiff, (hminOn.isLocalMin (isOpen_collisionFree.mem_nhds hmin.1)).fderiv_eq_zero⟩

theorem frobNorm_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : frobSq A = 0 := by
      have := congrArg (fun x => x ^ 2) h
      simpa [frobNorm, Real.sq_sqrt (frobSq_nonneg A)] using this
    ext i j
    have hterm : A i j ^ 2 = 0 := by
      have hle : A i j ^ 2 ≤ 0 := by
        have h1 := Finset.single_le_sum (f := fun b => A i b ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 := Finset.single_le_sum (f := fun a => ∑ b, A a b ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i)
        have hsum : ∑ a, ∑ b, A a b ^ 2 = 0 := by simpa [frobSq] using hsq
        linarith only [h1, h2, hsum]
      exact le_antisymm hle (sq_nonneg _)
    exact sq_eq_zero_iff.mp hterm
  · intro h
    simp [frobNorm, h, frobSq]

def Localized (X Y : Config) (D : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 8), distanceError (relabel σ X) Y ≤ D

def Replay (Excluded : Config → Prop) (catalogue : ℕ → Layer) (Y : Config) (D : ℝ) : Prop :=
  ∀ (X : Config), CollisionFree X → Stationary (energyN (n := 8)) X →
    energyN X ≤ (target : ℝ) → Separated X →
    ∀ (p : Equiv.Perm (Fin 8)) (row : ℕ × ℕ), row ∈ catalogue (weak X).card →
      (weak X).image (rename p) = graph row.1 →
      Excluded X ∨ (row.1 = 390 ∧ Localized X Y D)

/-- Conditional global optimality and uniqueness from a complete replay hypothesis. -/
theorem unique_of_replay
    {Y : Points 3 8} {D R lam : ℝ} {K : ℕ} {m : ℕ} {basis : Fin m → Points 3 8}
    (catalogue : ℕ → Layer)
    (cover : ∀ n, n ≤ 8 → Covered n (catalogue n))
    (separation : ∀ X, CollisionFree X → Stationary (energyN (n := 8)) X →
      energyN X ≤ (target : ℝ) → Separated X)
    (Excluded : Config → Prop) (hexcl : ∀ X, Excluded X → (target : ℝ) < energyN X)
    (replay : Replay Excluded catalogue Y (2 * D ^ 2))
    (hY : CollisionFree Y) (hstat : Stationary (energyN (n := 8)) Y) (hK : 0 < K)
    (cert : SlicedHessianCertificate (energyN (n := 8)) Y R K basis)
    (hc : centered Y) (hg : gramLower lam (Yᵀ * Y))
    (hD : 0 ≤ D) (hgap : D < lam) (hR : 0 ≤ R)
    (hrad : D ^ 2 ≤ 2 * R ^ 2 * (lam - D)) :
    GlobalMinimizer (energyN (n := 8)) Y ∧
      ∀ X, GlobalMinimizer (energyN (n := 8)) X ↔ congruent X Y := by
  obtain ⟨X0, hX0free, hX0min⟩ := exists_global_minimizer
  have hX0cap : energyN (n := 8) X0 < (target : ℝ) := by
    have hle : energyN (n := 8) X0 ≤ energy (witnessPoint witnessGrid) := hX0min _ witness_collisionFree
    have hcap : energy (witnessPoint witnessGrid) < (target : ℝ) := witness_upper.2
    simpa [energy, energyN] using hle.trans_lt hcap
  have same (X : Config) (hX : GlobalMinimizer (energyN (n := 8)) X) : congruent X Y := by
    have hu : energyN (n := 8) X ≤ (target : ℝ) := (hX.2 X0 hX0free).trans hX0cap.le
    have hs : Stationary (energyN (n := 8)) X :=
      global_minimizer_stationary hX (differentiable_energy X hX.1)
    have hsep : Separated X := separation X hX.1 hs hu
    have hcard : (weak X).card ≤ 8 := by
      have := weak_budget X hX.1 (by simpa [energy, energyN] using hu)
      exact this
    obtain ⟨p, row, hr, heq⟩ := cover (weak X).card hcard (weak X)
      (Finset.filter_subset _ _) rfl
    have hweak : (weak X).image (rename p) = graph row.1 := heq
    rcases replay X hX.1 hs hu hsep p row hr hweak with hex | ⟨_, hloc⟩
    · exact absurd hu (not_le_of_gt (hexcl X hex))
    · obtain ⟨σ, hσ⟩ := hloc
      have hσ' : distanceError (relabelP σ X) Y ≤ 2 * D ^ 2 := by
        have hrel : relabelP σ X = relabel σ X := (relabel_eq_relabelP σ X).symm
        simpa [hrel] using hσ
      obtain ⟨Z, hZcong, hslice, hnorm⟩ :=
        procrustes_glue_of_distance_bound X Y σ hc hg hσ' hD hgap hR hrad
      have hZY : Z = Y := by
        by_contra hne
        have hpos : 0 < frobNorm (Z - Y) := by
          by_contra hle
          have h0 : frobNorm (Z - Y) = 0 :=
            le_antisymm (le_of_not_gt hle) (Real.sqrt_nonneg _)
          have hzero : Z - Y = 0 := (frobNorm_eq_zero_iff _).mp h0
          exact hne (sub_eq_zero.mp hzero)
        have hstrict := sliced_hessian_strict_minimum hK cert hstat hslice hpos hnorm
        have hZY' : Y + (Z - Y) = Z := by abel
        rw [hZY'] at hstrict
        have hcongE : energyN (n := 8) X = energyN (n := 8) Z := by
          simpa [energy, energyN] using energy_congruent hZcong
        have hle : energyN (n := 8) X ≤ energyN (n := 8) Y := hX.2 Y hY
        linarith only [hstrict, hle, hcongE]
      exact hZY ▸ hZcong
  have hmin : GlobalMinimizer (energyN (n := 8)) Y := by
    have hc0 : congruent X0 Y := same X0 ⟨hX0free, fun Z hZ => hX0min Z hZ⟩
    exact (congruent_globalMinimizer hc0).mp ⟨hX0free, fun Z hZ => hX0min Z hZ⟩
  exact ⟨hmin, fun X => ⟨fun hX => same X hX,
    fun hXY => (congruent_globalMinimizer hXY).mpr hmin⟩⟩

end FormalChemResearch.Morse8GlobalMin
