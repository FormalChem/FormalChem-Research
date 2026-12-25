module

public import FormalChemResearch.CoupledCluster.Numbering
public import Mathlib.RingTheory.Regular.IsSMulRegular

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Projective
open Ordered MvPolynomial

variable {A : Type*} [CommRing A] {m s : ℕ} {ι : Type*}

def baseIdeal (z : Fin (m+1) → A) (γ : ι → A) :=
  Ideal.span (Set.range (fun i => z 0 * z i) ∪ Set.range γ : Set A)

def centerIdeal (z₀ : A) (γ : ι → A) :=
  Ideal.span (insert z₀ (Set.range γ))

def quadricIdeal (z : A) (P y : ι → A) :=
  Ideal.span (Set.range (fun j : ι => P j - z * y j))
/-- Equality on every standard chart, including the zeroth chart. -/
theorem baseIdeal_map_away (z : Fin (m+1) → A) (γ : ι → A) (i : Fin (m+1)) :
    (baseIdeal z γ).map (algebraMap A (Localization.Away (z i))) =
    (centerIdeal (z 0) γ).map (algebraMap A (Localization.Away (z i))) := by
  let φ := algebraMap A (Localization.Away (z i))
  apply le_antisymm
  · apply Ideal.map_mono
    apply Ideal.span_le.mpr
    rintro _ (⟨j, rfl⟩ | h)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ h)
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro x (rfl | h)
    · change φ (z 0) ∈ (baseIdeal z γ).map φ
      have hu : IsUnit (φ (z i)) := IsLocalization.Away.algebraMap_isUnit _
      apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
      rw [mul_comm, ← map_mul]
      exact Ideal.mem_map_of_mem φ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    · exact Ideal.mem_map_of_mem φ (Ideal.subset_span (Or.inr h))

theorem regular_pow_mem_iff (I : Ideal A) {z₀ : A} (h : IsSMulRegular (A ⧸ I) z₀)
    (f : A) (k : ℕ) : z₀ ^ k * f ∈ I ↔ f ∈ I := by
  refine ⟨fun hf => ?_, I.mul_mem_left _⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h.pow k
  change z₀ ^ k • Ideal.Quotient.mk I f = z₀ ^ k • (0 : A ⧸ I)
  rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

/-- Adding the hyperplane equation eliminates the homogenizing terms
scheme-theoretically, as needed for the height comparison. -/
theorem center_quadric_eq (z₀ : A) (P y : ι → A) :
    centerIdeal z₀ (fun j => P j - z₀ * y j) = centerIdeal z₀ P := by
  have hz (q : ι → A) : z₀ ∈ centerIdeal z₀ q := Ideal.subset_span (Set.mem_insert _ _)
  have hq (q : ι → A) (j : ι) : q j ∈ centerIdeal z₀ q :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ (rfl | ⟨j, rfl⟩)
  · exact hz _
  · exact Ideal.sub_mem _ (hq P j) (Ideal.mul_mem_right _ _ (hz P))
  · exact hz _
  · have h := Ideal.add_mem _ (hq (fun j => P j - z₀ * y j) j)
      (Ideal.mul_mem_right (y j) _ (hz _))
    simp only [sub_add_cancel] at h
    exact h

/-- The projective saturation step for the homogenized graph equations. -/
theorem quadric_saturation (z₀ : A) (P y : ι → A)
    (h : IsSMulRegular (A ⧸ quadricIdeal z₀ P y) z₀) :
    {f : A | ∃ k : ℕ, z₀ ^ k * f ∈ quadricIdeal z₀ P y} =
      (quadricIdeal z₀ P y : Set A) := by
  ext f
  exact ⟨fun ⟨k, hk⟩ => (regular_pow_mem_iff _ h f k).mp hk,
    fun hf => ⟨0, (regular_pow_mem_iff _ h f 0).mpr hf⟩⟩



def liftQuadrics (P : Fin s → Ordered.Poly m) : Fin s → Ordered.Poly (m+1) :=
  fun i => rename Fin.succ (P i)

abbrev GraphRing (m s : ℕ) := MvPolynomial (Sum (Fin (m+1)) (Fin s)) ℂ

def graphIdeal (P : Fin s → Ordered.Poly m) : Ideal (GraphRing m s) :=
  quadricIdeal (X (Sum.inl 0)) (fun i => rename Sum.inl (liftQuadrics P i))
    (fun i => X (Sum.inr i))

def ProjectivelySaturated (P : Fin s → Ordered.Poly m) :=
  {g : GraphRing m s | ∃ n : ℕ, X (Sum.inl 0) ^ n * g ∈ graphIdeal P} = (graphIdeal P : Set (GraphRing m s))
theorem projective_bridge (P : Fin s → Ordered.Poly m)
    (h : IsSMulRegular (GraphRing m s ⧸ graphIdeal P) (X (.inl 0) : GraphRing m s)) :
    ProjectivelySaturated P :=
  quadric_saturation (X (.inl 0) : GraphRing m s)
    (fun j => rename Sum.inl (liftQuadrics P j)) (fun j => X (.inr j)) h

def RegularityBridge (P : Fin s → Ordered.Poly m) :=
  s < m → (∀ i, (P i).IsHomogeneous 2) →
  CCSD.krullDim (zeroLocus ℂ (Ideal.span (Set.range P))) = m - s →
    IsRegularSeq (Fin.cons (X 0) (liftQuadrics P)) ∧
    IsSMulRegular (GraphRing m s ⧸ graphIdeal P) (X (Sum.inl 0) : GraphRing m s)
private theorem mem_coeff_extension {A σ : Type} [CommRing A] (I : Ideal A)
    (p : MvPolynomial σ A) : p ∈ I.map C ↔ ∀ k, p.coeff k ∈ I := by
  constructor
  · intro hp k
    have h : I.map C ≤ RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I) (σ := σ)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have e := congrArg (fun p : MvPolynomial σ (A ⧸ I) => p.coeff k) (RingHom.mem_ker.mp (h hp))
    rw [coeff_map] at e
    exact Ideal.Quotient.eq_zero_iff_mem.mp e
  · intro h
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro k _
    simpa only [C_mul_monomial, mul_one] using
      Ideal.mul_mem_right (monomial k (1 : A)) _ (Ideal.mem_map_of_mem C (h k))

/-- Adding the graph variables preserves each regularity test, coefficient by coefficient. -/
private theorem extend_regular (I : Ideal (Ordered.Poly (m+1))) (q : Ordered.Poly (m+1))
    (hr : ∀ p, p * q ∈ I → p ∈ I) (f : GraphRing m s)
    (hf : f * rename Sum.inl q ∈ I.map (rename Sum.inl)) :
    f ∈ I.map (rename Sum.inl) := by
  let e := ((renameEquiv ℂ (Equiv.sumComm (Fin (m+1)) (Fin s))).trans
    (sumAlgEquiv ℂ (Fin s) (Fin (m+1)))).toRingEquiv
  let r : Ordered.Poly (m+1) →+* GraphRing m s := (rename Sum.inl).toRingHom
  have ec : e.toRingHom.comp r = C := by
    ext i <;> simp [r, e, renameEquiv_apply]
  have he (p : GraphRing m s) : p ∈ I.map (rename Sum.inl) ↔ e p ∈ I.map C := by
    change p ∈ I.map r ↔ _
    rw [← Ideal.apply_mem_of_equiv_iff (f := e)]
    change _ ∈ Ideal.map e.toRingHom (I.map r) ↔ _
    rw [Ideal.map_map, ec]
  rw [he, mem_coeff_extension] at hf ⊢
  intro k
  apply hr
  have hq : e (rename Sum.inl q) = C q := DFunLike.congr_fun ec q
  specialize hf k
  rw [map_mul, hq, mul_comm, coeff_C_mul, mul_comm] at hf
  exact hf

private theorem swap_regular {A : Type} [CommRing A] (S : Set A) (z q : A)
    (hz : ∀ p, z * p ∈ Ideal.span S → p ∈ Ideal.span S)
    (hq : ∀ p, p * q ∈ Ideal.span (insert z S) → p ∈ Ideal.span (insert z S)) :
    ∀ p, z * p ∈ Ideal.span (insert q S) → p ∈ Ideal.span (insert q S) := by
  intro p hp
  obtain ⟨a, b, hb, he⟩ := Ideal.mem_span_insert.mp hp
  have ha := hq a (Ideal.mem_span_insert.mpr ⟨p, -b, (Ideal.span S).neg_mem hb, by
    rw [mul_comm p, he]; ring⟩)
  obtain ⟨c, d, hd, rfl⟩ := Ideal.mem_span_insert.mp ha
  refine Ideal.mem_span_insert.mpr ⟨c, p - c * q, hz _ ?_, by ring⟩
  rw [mul_sub, he, show (c * z + d) * q + b - z * (c * q) = d * q + b by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right q _ hd) hb

private theorem previous_center (P : Fin s → Ordered.Poly m) (j : Fin s)
    (hr : IsRegularSeq (Fin.cons (X 0) (liftQuadrics P))) :
    ∀ f : GraphRing m s, f * rename Sum.inl (liftQuadrics P j) ∈
      centerIdeal (X (.inl 0)) (fun i : {i : Fin s // i < j} =>
        rename Sum.inl (liftQuadrics P i.val)) →
      f ∈ centerIdeal (X (.inl 0)) (fun i : {i : Fin s // i < j} =>
        rename Sum.inl (liftQuadrics P i.val)) := by
  let L : Fin (s+1) → Ordered.Poly (m+1) := Fin.cons (X 0) (liftQuadrics P)
  let I := Ideal.span (Set.range fun i : {i : Fin (s+1) // i < j.succ} => L i.val)
  have he : I.map (rename (Sum.inl : Fin (m+1) → Fin (m+1) ⊕ Fin s)) =
      centerIdeal (X (.inl 0)) (fun i : {i : Fin s // i < j} =>
        rename Sum.inl (liftQuadrics P i.val)) := by
    unfold I
    rw [Ideal.map_span, centerIdeal]
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl (by simp [L])
      | succ i => exact Or.inr ⟨⟨i, Fin.succ_lt_succ_iff.mp hi⟩, by simp [L]⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨_, ⟨⟨0, Fin.succ_pos _⟩, rfl⟩, by simp [L]⟩
      · exact ⟨_, ⟨⟨i.val.succ, Fin.succ_lt_succ_iff.mpr i.property⟩, rfl⟩, by simp [L]⟩
  rw [← he]
  apply extend_regular I
  intro p hp
  apply hr j.succ p
  rwa [Fin.cons_succ]

/-- A regular center suffices for saturation of the homogenized equations.
At each step reduce modulo z₀, use the next regular quadric, then exchange
the two cancellation tests. No height or dimension hypothesis is used here. -/
theorem graph_regular_of_center (P : Fin s → Ordered.Poly m)
    (hr : IsRegularSeq (Fin.cons (X 0) (liftQuadrics P))) :
    IsSMulRegular (GraphRing m s ⧸ graphIdeal P) (X (.inl 0) : GraphRing m s) := by
  let z : GraphRing m s := X (.inl 0)
  let Q : Fin s → GraphRing m s := fun i => rename Sum.inl (liftQuadrics P i)
  let y : Fin s → GraphRing m s := fun i => X (.inr i)
  let S (n : ℕ) := Set.range fun i : {i : Fin s // i.val < n} => Q i.val - z * y i.val
  have step (n : ℕ) (hn : n ≤ s) : ∀ f, z * f ∈ Ideal.span (S n) → f ∈ Ideal.span (S n) := by
    induction n with
    | zero =>
      have h : S 0 = ∅ := Set.eq_empty_of_forall_notMem (by
        rintro _ ⟨i, _⟩; exact Nat.not_lt_zero _ i.property)
      simp [h, z, X_ne_zero]
    | succ n ih =>
      let j : Fin s := ⟨n, hn⟩
      have hi : S (n+1) = insert (Q j - z * y j) (S n) := by
        ext p
        constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩
          by_cases he : i = j
          · exact Or.inl (by subst i; rfl)
          · have hn' : i.val ≠ n := fun h => he (Fin.ext h)
            exact Or.inr ⟨⟨i, by omega⟩, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨⟨j, Nat.lt_succ_self _⟩, rfl⟩
          · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.property⟩, rfl⟩
      rw [hi]
      apply swap_regular _ _ _ (ih (by omega))
      intro f hf
      have hc : Ideal.span (insert z (S n)) =
          centerIdeal z (fun i : {i : Fin s // i < j} => Q i.val) :=
        center_quadric_eq z (fun i : {i : Fin s // i < j} => Q i.val)
          (fun i => y i.val)
      have hz : z ∈ Ideal.span (insert z (S n)) := Ideal.subset_span (Set.mem_insert _ _)
      have hp : f * Q j ∈ Ideal.span (insert z (S n)) := by
        rw [show f * Q j = f * (Q j - z * y j) + (f * y j) * z by ring]
        exact Ideal.add_mem _ hf (Ideal.mul_mem_left _ _ hz)
      rw [hc] at hp ⊢
      exact previous_center P j hr f hp
  have hs : graphIdeal P = Ideal.span (S s) := by
    unfold graphIdeal quadricIdeal
    apply congrArg Ideal.span
    exact Set.ext fun _ => ⟨by rintro ⟨i, rfl⟩; exact ⟨⟨i, i.isLt⟩, rfl⟩,
      by rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩⟩
  rw [hs]
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr (step s le_rfl)

theorem regularity_of_center (P : Fin s → Ordered.Poly m)
    (hr : IsRegularSeq (Fin.cons (X 0) (liftQuadrics P))) : RegularityBridge P :=
  fun _ _ _ => ⟨hr, graph_regular_of_center P hr⟩

private theorem first_regular {r : ℕ} (P : Fin (r+1) → Ordered.Poly (m+1))
    (hp : P 0 = X 0) (p : Ordered.Poly (m+1)) :
    p * P 0 ∈ Ideal.span (Set.range fun j : {j : Fin (r+1) // j < 0} => P j.val) →
    p ∈ Ideal.span (Set.range fun j : {j : Fin (r+1) // j < 0} => P j.val) := by
  have he : Set.range (fun j : {j : Fin (r+1) // j < 0} => P j.val) = ∅ := by
    exact Set.eq_empty_of_forall_notMem (by rintro _ ⟨j, _⟩; exact Fin.not_lt_zero j.1 j.2)
  simp [he, hp, X_ne_zero]

/-- Reducing modulo the first variable recovers precisely the original
amplitude polynomial ring, including all preceding equations. -/
private theorem center_prefix (P : Fin s → Ordered.Poly m) (j : Fin s) :
    Ideal.span (Set.range fun i : {i : Fin (s+1) // i < j.succ} =>
      (Fin.cons (α := fun _ => Ordered.Poly (m+1)) (X 0) (liftQuadrics P)) i.val) =
      (Ideal.span (Set.range fun i : {i : Fin s // i < j} => P i.val)).comap
        (aeval (R := ℂ) (Fin.cons (α := fun _ => Ordered.Poly m) 0 X)) := by
  let π : Ordered.Poly (m+1) →ₐ[ℂ] Ordered.Poly m := aeval (Fin.cons (α := fun _ => Ordered.Poly m) 0 X)
  let ι : Ordered.Poly m →ₐ[ℂ] Ordered.Poly (m+1) := rename Fin.succ
  let L : Fin (s+1) → Ordered.Poly (m+1) := Fin.cons (X 0) (liftQuadrics P)
  let I := Ideal.span (Set.range fun i : {i : Fin (s+1) // i < j.succ} => L i.val)
  let J := Ideal.span (Set.range fun i : {i : Fin s // i < j} => P i.val)
  have hπι : π.comp ι = AlgHom.id ℂ (Ordered.Poly m) := by ext; simp [π, ι]
  have hz : (X 0 : Ordered.Poly (m+1)) ∈ I := Ideal.subset_span ⟨⟨0, Fin.succ_pos _⟩, rfl⟩
  change I = J.comap π
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    cases i using Fin.cases with
    | zero => simp [L, π]
    | succ i =>
      change π.comp ι (P i) ∈ J
      rw [hπι, AlgHom.id_apply]
      exact Ideal.subset_span ⟨⟨i, Fin.succ_lt_succ_iff.mp hi⟩, rfl⟩
  · have hι : J ≤ I.comap ι := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨⟨i.val.succ, Fin.succ_lt_succ_iff.mpr i.property⟩,
        by simp [L, liftQuadrics, ι]⟩
    let φ := Ideal.Quotient.mkₐ ℂ I
    have he : (φ.comp ι).comp π = φ := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [AlgHom.comp_apply, π, aeval_X, Fin.cons_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hz).symm
      | succ i => simp [π, ι]
    intro f hf
    have hf' : ι (π f) ∈ I := hι (Ideal.mem_comap.mp hf)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ f = 0
    rw [← he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf'

theorem center_regular_of_family (P : Fin s → Ordered.Poly m) (hr : IsRegularSeq P) :
    IsRegularSeq (Fin.cons (X 0) (liftQuadrics P)) := by
  intro i p
  cases i using Fin.cases with
  | zero => exact first_regular _ (Fin.cons_zero _ _) p
  | succ j =>
    dsimp only
    rw [center_prefix, Ideal.mem_comap, Ideal.mem_comap, map_mul, Fin.cons_succ,
      liftQuadrics, aeval_rename]
    have e : (Fin.cons (α := fun _ => Ordered.Poly m) 0 X ∘ Fin.succ) = X := by funext i; simp
    rw [e, aeval_X_left_apply]
    exact hr j _

theorem saturated_of_family (P : Fin s → Ordered.Poly m) (hr : IsRegularSeq P) :
    ProjectivelySaturated P :=
  projective_bridge _ (graph_regular_of_center _ (center_regular_of_family _ hr))

theorem regularity_of_family (P : Fin s → Ordered.Poly m) (hr : IsRegularSeq P) :
    RegularityBridge P :=
  regularity_of_center _ (center_regular_of_family _ hr)

theorem linear_regularity (P : Fin 0 → Ordered.Poly m) : RegularityBridge P :=
  regularity_of_family P (fun i => Fin.elim0 i)

theorem linear_dimension (P : Fin 0 → Ordered.Poly m) :
    CCSD.krullDim (zeroLocus ℂ (Ideal.span (Set.range P))) = m - 0 := by
  have lo := CCSD.krullDim_zeroLocus_lower P (fun i => Fin.elim0 i)
  rw [Fintype.card_fin, Fintype.card_fin, add_zero] at lo
  rw [Nat.sub_zero]
  refine le_antisymm ((CCSD.krullDim_le_iff _ _).mpr ?_) lo
  simpa using CCSD.ambient_bound (vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span (Set.range P))))
private theorem one_quadric_witness (P : Fin 1 → Ordered.Poly m) (hm : 1 < m)
    (hd : CCSD.krullDim (zeroLocus ℂ (Ideal.span (Set.range P))) = m - 1) :
    ∃ t, eval t (P 0) ≠ 0 := by
  by_contra! h
  let F : Fin 0 → Ordered.Poly m := Fin.elim0
  have he : zeroLocus ℂ (Ideal.span (Set.range P)) =
      zeroLocus ℂ (Ideal.span (Set.range F)) := by
    ext t
    simp [zeroLocus_span, aeval_eq_eval, h]
  rw [he, linear_dimension] at hd
  omega

/-- In codimension one the dimension drop alone guarantees regularity:
if the quadric vanished identically, the zero locus would be the whole space. -/
theorem single_regularity (P : Fin 1 → Ordered.Poly m) : RegularityBridge P := by
  intro hm hq hd
  obtain ⟨t, ht⟩ := one_quadric_witness P hm hd
  have hn : P 0 ≠ 0 := fun h => ht (by rw [h, map_zero])
  refine regularity_of_family P ?_ hm hq hd
  intro i p
  rw [show i = 0 from Subsingleton.elim _ _]
  have he : Set.range (fun j : {j : Fin 1 // j < 0} => P j.val) = ∅ :=
    Set.eq_empty_of_forall_notMem (by rintro _ ⟨j, _⟩; exact Fin.not_lt_zero j.1 j.2)
  simp [he, hn]

def conePoint (P : Fin s → Ordered.Poly m) (z : Fin (m+1) → ℂ) : Fin (m+1) ⊕ Fin s → ℂ :=
  fun i => Sum.elim z (fun j => eval z (liftQuadrics P j) / z 0) i

def chartCone (P : Fin s → Ordered.Poly m) :=
  {x : Fin (m+1) ⊕ Fin s → ℂ | ∃ z, z 0 ≠ 0 ∧ x = conePoint P z}

/-- Clear denominators in the graph quotient. For every polynomial in
source and target variables a power of z₀ reduces it to source variables. -/
private theorem clear_graph (P : Fin s → Ordered.Poly m) (f : GraphRing m s) :
    ∃ k : ℕ, ∃ g : Ordered.Poly (m+1),
      X (.inl 0) ^ k * f - rename Sum.inl g ∈ graphIdeal P := by
  let φ := Ideal.Quotient.mk (graphIdeal P)
  let z := φ (X (.inl 0))
  let r : Ordered.Poly (m+1) →+* (GraphRing m s ⧸ graphIdeal P) :=
    φ.comp (rename Sum.inl).toRingHom
  have hz : r (X 0) = z := by simp [r, z]
  suffices ∃ k : ℕ, ∃ g, z ^ k * φ f = r g by
    obtain ⟨k, g, h⟩ := this
    refine ⟨k, g, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    exact h
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp [r]⟩
  | add p q hp hq =>
    obtain ⟨k, g, hk⟩ := hp
    obtain ⟨l, h, hl⟩ := hq
    refine ⟨k+l, X 0 ^ l * g + X 0 ^ k * h, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hz, ← hk, ← hl, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨k, g, hk⟩ := hp
    cases i with
    | inl i =>
      refine ⟨k, g * X i, ?_⟩
      rw [map_mul, ← mul_assoc, hk, map_mul]
      simp [r]
    | inr j =>
      have h : rename Sum.inl (liftQuadrics P j) - (X (.inl 0) : GraphRing m s) * X (.inr j)
          ∈ graphIdeal P := Ideal.subset_span ⟨j, rfl⟩
      have he : r (liftQuadrics P j) = z * φ (X (.inr j)) := by
        have h' := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [map_sub, map_mul, sub_eq_zero] at h'
        exact h'
      refine ⟨k+1, g * liftQuadrics P j, ?_⟩
      rw [map_mul, map_mul, he, ← hk, pow_succ]
      ring

theorem chartCone_subset (P : Fin s → Ordered.Poly m) :
    chartCone P ⊆ zeroLocus ℂ (graphIdeal P) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [graphIdeal, quadricIdeal, zeroLocus_span]
  rintro _ ⟨j, rfl⟩
  rw [aeval_eq_eval, map_sub, eval_rename, map_mul, eval_X, eval_X,
    show conePoint P z ∘ Sum.inl = z from rfl]
  change eval z (liftQuadrics P j) - z 0 * (eval z (liftQuadrics P j) / z 0) = 0
  field_simp
  ring

/-- The scheme equations after saturation give exactly the vanishing
ideal of the cone over the reference chart, for any family. -/
theorem graph_saturation_eq_vanishing (P : Fin s → Ordered.Poly m) :
    {f : GraphRing m s | ∃ k : ℕ, X (.inl 0) ^ k * f ∈ graphIdeal P} =
      (vanishingIdeal ℂ (chartCone P) : Set _) := by
  ext f
  constructor
  · rintro ⟨k, hk⟩
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    have h := mem_zeroLocus_iff.mp (chartCone_subset P ⟨z, hz, rfl⟩) _ hk
    rw [map_mul, map_pow, aeval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  · intro hf
    obtain ⟨k, g, hg⟩ := clear_graph P f
    have he : (X 0 : Ordered.Poly (m+1)) * g = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_mul, eval_X, map_zero]
      by_cases hz : z 0 = 0
      · rw [hz, zero_mul]
      have hx : conePoint P z ∈ chartCone P := ⟨z, hz, rfl⟩
      have h0 := chartCone_subset P hx
      have hf' := mem_vanishingIdeal_iff.mp hf _ hx
      have hg' := mem_zeroLocus_iff.mp h0 _ hg
      rw [map_sub, map_mul, hf', mul_zero, zero_sub, neg_eq_zero, aeval_rename,
        show conePoint P z ∘ Sum.inl = z from rfl, aeval_eq_eval] at hg'
      rw [hg', mul_zero]
    have hz := (mul_eq_zero.mp he).resolve_left (X_ne_zero _)
    rw [hz, map_zero, sub_zero] at hg
    exact ⟨k, hg⟩

theorem graph_ideal_of_saturated (P : Fin s → Ordered.Poly m) (hs : ProjectivelySaturated P) :
    graphIdeal P = vanishingIdeal ℂ (chartCone P) :=
  SetLike.coe_injective (hs.symm.trans (graph_saturation_eq_vanishing P))

end FormalChemResearch.CoupledCluster.Projective
