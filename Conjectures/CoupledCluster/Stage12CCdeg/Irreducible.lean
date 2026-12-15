import Conjectures.CoupledCluster.Stage12CCdeg.Components
import Conjectures.CoupledCluster.Stage12CCdeg.Fibres
import Conjectures.CoupledCluster.Stage12CCdeg.Motion

/-! Move two nonempty principal opens to the same fibre, preserving nonvanishing
by avoiding the zeros of a single nonzero univariate polynomial. -/
noncomputable section

namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD W4_CoupledCluster.Stage11CCSD.GL MvPolynomial

variable {d v : ℕ} {K : Type} [Field K]

private theorem reach (A B : Matrix (Fin d) (Fin v) K) (h : A.rank = d) :
    ∃ R : Matrix (Fin v) (Fin v) K, A * R = B := by
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (h.trans (Fintype.card_fin d).symm)
  choose r hr using fun j => hs (B.col j)
  exact ⟨Matrix.of fun i j => r j i,by ext i j; exact congrFun (hr j) i⟩

private def interpolate (A B : Matrix (Fin v) (Fin v) K) : Pencil K v :=
  Matrix.of fun i j =>
    (1 - Polynomial.X) * Polynomial.C (A j i) + Polynomial.X * Polynomial.C (B j i)

private theorem at_interpolate (A B : Matrix (Fin v) (Fin v) K) (t : K) :
    matrixAt (interpolate A B) t = ((1-t) • A + t • B).transpose := by
  ext i j
  simp [matrixAt,interpolate]
  exact mul_comm _ _

private theorem at_unit (A : Pencil K v) (t : K) :
    IsUnit (matrixAt A t) ↔ A.det.eval t ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, matrixAt, ← RingHom.map_det]
  rfl

private theorem nonvanishing (A : Pencil K v) (t : K) (h : matrixAt A t = 1)
    (x : Var d v → K) (f : Poly K d v) (hf : aeval x f ≠ 0) :
    ∃ P : Polynomial K, P ≠ 0 ∧ ∀ z, P.eval z ≠ 0 →
      ∃ h : IsUnit (matrixAt A z), aeval (moved (byMatrix _ h) x) f ≠ 0 := by
  obtain ⟨p,hp⟩ := motion_poly A x f
  have hu : IsUnit (matrixAt A t) := by rw [h]; exact isUnit_one
  have ht := hp t hu
  have he : moved (byMatrix _ hu) x = x := by
    generalize matrixAt A t = M at hu h ⊢
    subst M
    exact moved_id x _
  rw [he] at ht
  refine ⟨p*A.det,mul_ne_zero (fun h => hf (by rw [← ht,h,Polynomial.eval_zero]))
    (fun h => (at_unit A t).mp hu (by rw [h,Polynomial.eval_zero])),?_⟩
  intro z hz
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at hz
  have h' := (at_unit A z).mpr hz.2
  exact ⟨h', by rw [← hp z h']; exact hz.1⟩

variable [CharZero K]

private theorem move_together (x y : Var d v → K)
    (hx : x ∈ rankStratum K d v d) (hy : y ∈ rankStratum K d v d)
    (f g : Poly K d v) (hf : aeval x f ≠ 0) (hg : aeval y g ≠ 0) :
    ∃ s : Exc d v 1 → K, (singleMatrix s).rank = d ∧
      f ∉ vanishingIdeal K (fixedSingles s) ∧ g ∉ vanishingIdeal K (fixedSingles s) := by
  let U := raw (x ∘ Sum.inl)
  let V := raw (y ∘ Sum.inl)
  have hx' : U.rank = d := (raw_rank _).trans hx.2
  have hy' : V.rank = d := (raw_rank _).trans hy.2
  obtain ⟨R,hR⟩ := reach U V hx'
  obtain ⟨T,hT⟩ := reach V U hy'
  obtain ⟨p,hp,ep⟩ := nonvanishing (interpolate 1 R) 0 (by simp [at_interpolate]) x f hf
  obtain ⟨q,hq,eq⟩ := nonvanishing (interpolate T 1) 1 (by simp [at_interpolate]) y g hg
  obtain ⟨z,hz⟩ : ∃ z, (p*q).eval z ≠ 0 := by
    by_contra! hn
    exact (mul_ne_zero hp hq) (Polynomial.funext (by simp [hn]))
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at hz
  obtain ⟨hr,fr⟩ := ep z hz.1
  obtain ⟨ht,gt⟩ := eq z hz.2
  let a := moved (byMatrix _ hr) x
  let b := moved (byMatrix _ ht) y
  have he : b ∘ Sum.inl = a ∘ Sum.inl := by
    apply raw_injective
    unfold b a
    rw [moved_raw, moved_raw, at_interpolate, at_interpolate, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one]
    change (1-z) • (V*T) + z • V = (1-z) • U + z • (U*R)
    rw [hT,hR]
  refine ⟨a ∘ Sum.inl,?_,fun h => fr (h a ⟨moved_mem _ hx.1 _,rfl⟩),
    fun h => gt (h b ⟨moved_mem _ hy.1 _,he⟩)⟩
  unfold a
  rw [← raw_rank, moved_raw, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by
    rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hr)]
  exact hx'

private theorem full_prime (hn : (rankStratum K d v d).Nonempty)
    (h : ∀ s : Exc d v 1 → K, (vanishingIdeal K (fixedSingles s)).IsPrime) :
    (vanishingIdeal K (rankStratum K d v d)).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro he
    obtain ⟨x,hx⟩ := hn
    have hm : (1 : Poly K d v) ∈ vanishingIdeal K (rankStratum K d v d) := he ▸ Submodule.mem_top
    exact one_ne_zero ((map_one _).symm.trans (hm x hx))
  · intro f g hfg
    by_contra! h'
    obtain ⟨hf,hg⟩ := h'
    rw [mem_vanishingIdeal_iff] at hf hg
    push Not at hf hg
    obtain ⟨x,hx,hfx⟩ := hf
    obtain ⟨y,hy,hgy⟩ := hg
    obtain ⟨s,hs,h₁,h₂⟩ := move_together x y hx hy f g hfx hgy
    apply h₂
    apply Or.resolve_left ((h s).mem_or_mem ?_) h₁
    intro z hz
    exact hfg z ⟨hz.1, by rw [hz.2, hs]⟩

variable [IsAlgClosed K]

theorem ccsd_34_irreducible (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (vanishingIdeal K (ccsdZeroLocus K 3 4)).IsPrime :=
  three_irreducible 4 (.inl rfl) (full_prime (stratum3_nonempty K le_rfl (by decide))
    three_fibre_prime)

theorem ccsd_35_irreducible (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (vanishingIdeal K (ccsdZeroLocus K 3 5)).IsPrime :=
  three_irreducible 5 (.inr rfl) (full_prime (stratum3_nonempty K le_rfl (by decide))
    three_fibre_prime)

theorem singles_off_stratum (K : Type) [Field K] :
    rankStratum K 4 4 0 = fixedSingles (0 : Four.Singles K) := by
  ext x
  refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩
  · let M := singleMatrix (x ∘ Sum.inl)
    have hm : Submodule.span K (Set.range M.col) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, ← Matrix.rank_eq_finrank_span_cols]
      exact h
    funext a
    have hz : M.col a.2 ∈ Submodule.span K (Set.range M.col) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [hm, Submodule.mem_bot] at hz
    exact congrFun hz a.1
  · rw [h, show singleMatrix (0 : Four.Singles K) = 0 by rfl, Matrix.rank_zero]

/-- Exactly the two distinct prime ideals of the closures of the indicated strata. -/
theorem ccsd_44_two_components (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (ccsdIdeal K 4 4).minimalPrimes = {stratumIdeal44 K 0, stratumIdeal44 K 4} ∧
    stratumIdeal44 K 0 ≠ stratumIdeal44 K 4 ∧
    ∀ P ∈ (ccsdIdeal K 4 4).minimalPrimes, krullDim (zeroLocus K P) = 35 := by
  have h0 : (stratumIdeal44 K 0).IsPrime := by
    rw [stratumIdeal44, singles_off_stratum]
    exact four_fibre_prime _
  have h4 : (stratumIdeal44 K 4).IsPrime := full_prime (stratum4_nonempty K le_rfl)
    four_fibre_prime
  exact ⟨(two_components_of_prime h0 h4).1,(two_components_of_prime h0 h4).2,
    fun P hp => ccsd_44_equidimensional P hp⟩

end W4_CoupledCluster.Stage12CCdeg
