module

public import FormalChemResearch.CoupledCluster.Exterior.Chart
public import FormalChemResearch.CoupledCluster.Exterior.Cone

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Chart
open Cartan Certificates
noncomputable section
theorem krullDim_zero_singleton : krullDim ({0} : Set Z412Alpha) = 0 := by
  let I := vanishingIdeal ℂ ({0} : Set Z412Alpha)
  let := Ideal.Quotient.field I
  apply Nat.eq_zero_of_le_zero
  rw [krullDim_le_iff, Nat.cast_zero]
  exact (ringKrullDim_eq_zero_of_field (MvPolynomial (Fin 70) ℂ ⧸ I)).le
theorem krullDim_finite_cover (X : Set Z412Alpha) (U : Fin 94 → Set Z412Alpha) (n : ℕ)
    (hc : ∀ x ∈ X, x = 0 ∨ ∃ i, x ∈ U i)
    (hb : ∀ i, (X ∩ U i).Nonempty → krullDim (U i) ≤ n) : krullDim X ≤ n := by
  classical
  let s := Finset.univ.filter (fun i => (X ∩ U i).Nonempty)
  have aux (t : Finset (Fin 94)) (ht : t ⊆ s) :
      krullDim ({0} ∪ ⋃ i ∈ t, U i) ≤ n := by
    induction t using Finset.induction_on with
    | empty => simp [krullDim_zero_singleton]
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert, ← Set.union_assoc, Set.union_right_comm]
      exact krullDim_union_le (ih (Finset.insert_subset_iff.mp ht).2)
        (hb i (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ht).1).2)
  apply (krullDim_mono _).trans (aux s le_rfl)
  intro x hx
  rcases hc x hx with h | ⟨i,hi⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x,hx,hi⟩, hi⟩)

theorem z412ZeroLocus_krullDim_ge_98 : 98 ≤ zeroDim z412ZeroLocus := by
  rw [← z412_dimension_transport]
  exact expected 4 8

/-- Use minors after arbitrary left and right changes of basis. If the rank
exceeds k, the normal form supplies a minor equal to one. -/
theorem rank_le_iff_minors {K : Type*} [Field K] (M : Matrix (Fin 28) (Fin 28) K) (k : ℕ) :
    M.rank ≤ k ↔ ∀ (A B : Matrix (Fin 28) (Fin 28) K) (r : Fin (k+1) → Fin 28),
      ((A * M * B).submatrix r r).det = 0 := by
  constructor
  · intro h A B r
    by_contra hn
    have hl := ((A * M * B).rank_submatrix_le r r).trans
      ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans h))
    rw [Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hn),
      Fintype.card_fin] at hl
    omega
  · intro h
    by_contra! hk
    obtain ⟨A,B,e,_,_,he⟩ := M.exists_rank_normal_form
    let r (i : Fin (k+1)) := e.symm (Sum.inl (i.castLE hk))
    have hm : (A * M * B).submatrix r r = 1 := by
      rw [he]
      ext i j
      simp [r, Matrix.one_apply]
    have hz := h A B r
    rw [hm, Matrix.det_one] at hz
    exact one_ne_zero hz

def rankMinor (k : Fin 29) (A B : Matrix (Fin 28) (Fin 28) ℂ)
    (r : Fin (k.val + 1) → Fin 28) : MvPolynomial (Fin 70) ℂ :=
  (((A.map C * wedgeMatrix48 X) * B.map C).submatrix r r).det

theorem eval_rankMinor (k : Fin 29) (A B : Matrix (Fin 28) (Fin 28) ℂ)
    (r : Fin (k.val + 1) → Fin 28) (x : Z412Alpha) :
    aeval x (rankMinor k A B r) = ((A * wedgeMatrix48 x * B).submatrix r r).det := by
  have hm (D : Matrix (Fin 28) (Fin 28) ℂ) :
      (D.map C).map (eval x) = D := by ext; simp
  have hw : (wedgeMatrix48 (X : Fin 70 → MvPolynomial (Fin 70) ℂ)).map (eval x) =
      wedgeMatrix48 x := by
    ext i j
    simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, Certificates.coefficient]
    split_ifs <;> simp
  rw [rankMinor, aeval_eq_eval, RingHom.map_det]
  change ((((A.map C * wedgeMatrix48 X) * B.map C).submatrix r r).map (eval x)).det = _
  rw [← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul, hw, hm, hm]

/-- Zariski closedness, expressed by equality with the vanishing set of
the ideal of all functions vanishing on the rank locus. -/
theorem z412RankLocus_isClosed (k : Fin 29) :
    zeroLocus ℂ (vanishingIdeal ℂ (z412RankLocus ℂ k)) = z412RankLocus ℂ k := by
  refine le_antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  apply (rank_le_iff_minors _ _).mpr
  intro A B r
  rw [← eval_rankMinor k]
  apply hx
  intro y hy
  rw [eval_rankMinor]
  exact (rank_le_iff_minors _ _).mp hy A B r

def component (k : Fin 29) (S : Set Z412Alpha) : Prop :=
  ∃ P ∈ (vanishingIdeal ℂ (z412RankLocus ℂ k)).minimalPrimes, S = zeroLocus ℂ P

theorem component_subset (k : Fin 29) (S : Set Z412Alpha) (h : component k S) :
    S ⊆ z412RankLocus ℂ k := by
  obtain ⟨P,hP,rfl⟩ := h
  exact (zeroLocus_anti_mono hP.1.2).trans (z412RankLocus_isClosed k).le

theorem components_finite (k : Fin 29) : Set.Finite {S | component k S} := by
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (vanishingIdeal ℂ (z412RankLocus ℂ k))).image (zeroLocus ℂ) |>.subset
      (by rintro S ⟨P,hP,rfl⟩; exact ⟨P,hP,rfl⟩)

theorem krullDim_by_components (k : Fin 29) (n : ℕ)
    (h : ∀ S, component k S → krullDim S ≤ n) :
    krullDim (z412RankLocus ℂ k) ≤ n := by
  rw [krullDim_le_iff, quotientDim_eq_iSup_minimalPrimes]
  refine iSup₂_le fun P hP => ?_
  have hp := h (zeroLocus ℂ P) ⟨P,hP,rfl⟩
  have : P.IsPrime := hP.1.1
  rwa [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hp

/-! ## Geometric hypotheses that remain after fixing the coordinate rings -/

structure Z412CoreAGPremises where
  π : Z412Alpha → (Fin 7 → ℂ)
  chevalley_image : ∀ k, π '' z412RankLocus ℂ k = π '' z412CartanSlice k
  image_finite_cover : ∀ (X : Set Z412Alpha) (V : Finset (Fin 28) → Submodule ℂ (Fin 7 → ℂ))
    (n : ℕ), (∀ x ∈ X, ∃ S, ∃ c ∈ V S, cartanEmbed c = x) →
      (∀ S, Module.finrank ℂ (V S) ≤ n) → krullDim (π '' X) ≤ n
  git_slice : ∀ k C, component k C → krullDim C ≤ krullDim (π '' C) + krullDim (C ∩ π ⁻¹' {0})
  orbit : Fin 94 → Set Z412Alpha
  nullcone_classification : ∀ x, π x = 0 → x = 0 ∨ ∃ i, x ∈ orbit i
  orbit_dimension : ∀ i, krullDim (orbit i) =
    ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).rank
  component_invariant : ∀ k C i, component k C → (C ∩ orbit i).Nonempty → z412Rep i ∈ C
  bordered_minors : ∀ C, component 14 C → z412Rep orbit17Idx ∈ C →
    (wedgeMatrix48 (z412Rep orbit17Idx)).rank = 14 →
    wedgeMatrix48 (z412Rep orbit17Idx) * z412Orbit17Kernel.map (Int.cast : ℤ → ℂ) = 0 →
    14 ≤ (z412Orbit17Kernel.map (Int.cast : ℤ → ℂ)).rank →
    krullDim C ≤ Module.finrank ℂ (LinearMap.ker (orbit17TangentMap ℂ))
  incidenceDim : ℕ
  corankBaseDim : Fin 71 → ℕ
  incidence_over_alpha : incidenceDim ≤ z412IncidenceBound (fun k => krullDim (z412RankLocus ℂ k))
  incidence_over_base : ∀ c : Fin 71, 1 ≤ c.val → corankBaseDim c + (c.val - 1) ≤ incidenceDim
  projection : zeroDim z412ZeroLocus ≤ max 98
    (Finset.univ.sup fun c : Fin 71 => if c.val = 0 then 0 else corankBaseDim c + (14 + c.val))

def Z412CoreAGPremises.toZ412GeometricPremises (P : Z412CoreAGPremises) :
    Z412GeometricPremises where
  dim := krullDim
  dimZero := krullDim_zero_singleton
  ambient := krullDim_le_ambient 70
  component := component
  component_subset := component_subset
  dimension_by_components := krullDim_by_components
  π := P.π
  imageDim := krullDim
  image_mono := fun _ _ h => krullDim_mono h
  chevalley_image := P.chevalley_image
  image_finite_cover := P.image_finite_cover
  git_slice := P.git_slice
  orbit := P.orbit
  nullcone_classification := P.nullcone_classification
  orbit_dimension := P.orbit_dimension
  component_invariant := P.component_invariant
  dimension_finite_cover := krullDim_finite_cover
  bordered_minors := P.bordered_minors
  incidenceDim := P.incidenceDim
  corankBaseDim := P.corankBaseDim
  incidence_over_alpha := P.incidence_over_alpha
  incidence_over_base := P.incidence_over_base
  zeroDim := zeroDim
  projection := P.projection
  equations_lower := z412ZeroLocus_krullDim_ge_98

theorem z412_complete_intersection_of_core_ag (P : Z412CoreAGPremises) :
    (∀ k : Fin 29, krullDim (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
    P.incidenceDim ≤ 83 ∧ zeroDim z412ZeroLocus = 98 :=
  z412_complete_intersection_of_git_premises P.toZ412GeometricPremises

end

end FormalChemResearch.CoupledCluster.Exterior.Chart
