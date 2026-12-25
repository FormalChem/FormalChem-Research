module

public import Mathlib

@[expose] public section


/-! The coordinate-ring convention of CCZ412CoordBridge, with arbitrary finite
coordinates and algebraically closed base field. -/
noncomputable section

open MvPolynomial

namespace FormalChemResearch.CCSD

variable {K : Type*} [Field K] {ι : Type} [Fintype ι]

def krullDim (S : Set (ι → K)) : ℕ :=
  ENat.toNat (WithBot.unbotD 0 (ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S)))

theorem ambient_bound (I : Ideal (MvPolynomial ι K)) :
    ringKrullDim (MvPolynomial ι K ⧸ I) ≤ (Fintype.card ι : WithBot ℕ∞) := by
  apply (ringKrullDim_quotient_le I).trans
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]

theorem krullDim_le_iff (S : Set (ι → K)) (d : ℕ) :
    krullDim S ≤ d ↔
      ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S) ≤ (d : WithBot ℕ∞) := by
  unfold krullDim
  have h := ambient_bound (vanishingIdeal K S)
  generalize ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S) = a at h ⊢
  rw [← WithBot.coe_natCast, ← WithBot.unbotD_le_iff (a := (0 : ℕ∞)) (fun _ => bot_le)]
  rw [← WithBot.coe_natCast, ← WithBot.unbotD_le_iff (a := (0 : ℕ∞)) (fun _ => bot_le)] at h
  have hf := ne_of_lt (lt_of_le_of_lt h (ENat.natCast_lt_top _))
  rw [← ENat.natCast_toNat hf, Nat.cast_le]
  simp

theorem krullDim_mono {S T : Set (ι → K)} (h : S ⊆ T) :
    krullDim S ≤ krullDim T := by
  apply (krullDim_le_iff _ _).mpr
  refine le_trans ?_ ((krullDim_le_iff T _).mp le_rfl)
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (fun p => ⟨p.val, show vanishingIdeal K T ≤ p.val.asIdeal from
      (vanishingIdeal_anti_mono h).trans p.property⟩) (fun _ _ hlt => hlt)

theorem quotientDim_le_of_primes {R : Type*} [CommRing R] (I : Ideal R) (d : WithBot ℕ∞)
    (h : ∀ P : Ideal R, P.IsPrime → I ≤ P → ringKrullDim (R ⧸ P) ≤ d) :
    ringKrullDim (R ⧸ I) ≤ d := by
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l => ?_
  have hb := h l.head.val.asIdeal l.head.val.isPrime l.head.property
  rw [ringKrullDim_quotient, Order.krullDim] at hb
  let s : LTSeries (PrimeSpectrum.zeroLocus (R := R) l.head.val.asIdeal) :=
    LTSeries.mk l.length (fun i => ⟨(l i).val, l.head_le i⟩) (fun _ _ hi => l.strictMono hi)
  exact (le_iSup (fun p : LTSeries (PrimeSpectrum.zeroLocus (R := R) l.head.val.asIdeal) =>
    (p.length : WithBot ℕ∞)) s).trans hb

theorem exists_excess_component [IsAlgClosed K] (I : Ideal (MvPolynomial ι K)) (d : ℕ)
    (h : d < krullDim (zeroLocus K I)) :
    ∃ P ∈ I.minimalPrimes, d < krullDim (zeroLocus K P) := by
  by_contra! hn
  apply h.not_ge
  rw [krullDim_le_iff, vanishingIdeal_zeroLocus_eq_radical,
    ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical, ← ringKrullDim_quotient]
  apply quotientDim_le_of_primes
  intro P hp hP
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le hP
  have : Q.IsPrime := hQ.1.1
  have hh := (krullDim_le_iff _ _).mp (hn Q hQ)
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hh
  refine le_trans ?_ hh
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (fun p => ⟨p.val, show Q ≤ p.val.asIdeal from hQP.trans p.property⟩) (fun _ _ hlt => hlt)

private def truncateVars (K : Type*) [Field K] (ι : Type) [Fintype ι] (k : ℕ) :
    MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun j => if (Fintype.equivFin ι j).val < k then (0 : MvPolynomial ι K) else X j)

private theorem trunc_lt (k : ℕ) (hk : k < Fintype.card ι) :
    RingHom.ker (truncateVars K ι k) < RingHom.ker (truncateVars K ι (k+1)) := by
  have hc : (truncateVars K ι (k+1)).comp (truncateVars K ι k) = truncateVars K ι (k+1) := by
    ext j
    simp only [AlgHom.comp_apply, truncateVars, aeval_X]
    by_cases hj : (Fintype.equivFin ι j).val < k
    · rw [ite_eq_left hj, map_zero, ite_eq_left (by omega : (Fintype.equivFin ι j).val < k+1)]
    · rw [ite_eq_right hj, aeval_X]
  constructor
  · intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    exact (DFunLike.congr_fun hc p).symm.trans (by rw [AlgHom.comp_apply, hp, map_zero])
  · intro h
    let j := (Fintype.equivFin ι).symm ⟨k,hk⟩
    have hx : X j ∈ RingHom.ker (truncateVars K ι (k+1)) := by
      simp [RingHom.mem_ker, truncateVars, j]
    have hz := h hx
    simp [RingHom.mem_ker, truncateVars, j] at hz

theorem origin_height_ge (K : Type*) [Field K] (ι : Type) [Fintype ι] :
    Fintype.card ι ≤ (vanishingIdeal K ({0} : Set (ι → K))).height := by
  have aux (k : ℕ) (hk : k ≤ Fintype.card ι) :
      (k : ℕ∞) ≤ (RingHom.ker (truncateVars K ι k)).height := by
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      have hp : (RingHom.ker (truncateVars K ι k)).IsPrime := RingHom.ker_isPrime _
      have hq : (RingHom.ker (truncateVars K ι (k+1))).IsPrime := RingHom.ker_isPrime _
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (trunc_lt k hk))
  apply (aux _ le_rfl).trans
  apply Ideal.height_mono
  have hc : (aeval (R := K) (0 : ι → K)).comp (truncateVars K ι (Fintype.card ι)) =
      aeval (0 : ι → K) := by
    ext j
    simp [truncateVars]
  intro p hp
  rw [mem_vanishingIdeal_singleton_iff, ← hc, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

theorem krullDim_zeroLocus_lower [IsAlgClosed K] {α : Type} [Fintype α]
    (f : α → MvPolynomial ι K) (hf : ∀ i, eval (0 : ι → K) (f i) = 0) :
    Fintype.card ι ≤ krullDim (zeroLocus K (Ideal.span (Set.range f))) + Fintype.card α := by
  let S := zeroLocus K (Ideal.span (Set.range f))
  have h₀ : Set.range f ⊆ vanishingIdeal K ({0} : Set (ι → K)) := by
    rintro _ ⟨i,rfl⟩
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr (by rw [aeval_eq_eval, hf])
  have hh := Ideal.height_le_ringKrullDim_quotient_add_encard (Set.range f) h₀
  have he : (Set.range f).encard ≤ (Fintype.card α : ℕ∞) := by
    simpa using Set.encard_image_le f Set.univ
  have hq : ringKrullDim (MvPolynomial ι K ⧸ Ideal.span (Set.range f)) ≤
      (krullDim S : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical,
      ← ringKrullDim_quotient, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    exact (krullDim_le_iff S _).mp le_rfl
  have hn : (Fintype.card ι : WithBot ℕ∞) ≤ (krullDim S : WithBot ℕ∞) + Fintype.card α := by
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast (Fintype.card α)]
    exact (WithBot.coe_le_coe.mpr (origin_height_ge K ι)).trans
      (hh.trans (add_le_add hq (WithBot.coe_le_coe.mpr he)))
  exact_mod_cast hn

end FormalChemResearch.CCSD
