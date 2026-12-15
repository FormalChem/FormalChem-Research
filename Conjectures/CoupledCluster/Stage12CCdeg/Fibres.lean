import Conjectures.CoupledCluster.Stage12CCdeg.FibrePrime

noncomputable section
open MvPolynomial Module

namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD Stage11CCSD.Four

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] {d v : ℕ}

def fixedSingles (s : Exc d v 1 → K) : Set (Var d v → K) :=
  {x ∈ ccsdZeroLocus K d v | x ∘ Sum.inl = s}

def centre (s : Exc d v 1 → K) : Exc d v 2 → K :=
  (3:K)⁻¹ • ((2:K)⁻¹ • wedge rfl s s)

omit [CharZero K] in
private theorem image_prime [Fintype ι] (s : Exc d v 1 → K)
    (b : Basis ι K (multiplySingle s).ker)
    (I : Ideal (MvPolynomial ι K)) (hi : I.IsPrime)
    (he : ∀ y : Exc d v 2 → K,
      Sum.elim s (centre s - y) ∈ ccsdZeroLocus K d v ↔
        ∃ z ∈ zeroLocus K I, (b.equivFun.symm z).val = y) :
    (vanishingIdeal K (fixedSingles s)).IsPrime := by
  let m : Var d v → MvPolynomial ι K := Sum.elim (C ∘ s)
    (fun a => C (centre s a) - ∑ i, X i * C ((b i).val a))
  let F (z : ι → K) := Sum.elim s (centre s - (b.equivFun.symm z).val)
  have hf (z) : (aeval (R := K) z).comp (aeval m) = aeval (F z) := by
    ext a : 1
    cases a with
    | inl a => simp [m, F]
    | inr a =>
      simp [m, F, Basis.equivFun_symm_apply, Finset.sum_apply]
  have hr : fixedSingles s = F '' zeroLocus K I := by
    ext x
    constructor
    · rintro ⟨hx,hxs⟩
      let y := centre s - x ∘ Sum.inr
      have hu : Sum.elim s (centre s - y) = x := by
        rw [show centre s - y = x ∘ Sum.inr from sub_sub_cancel _ _]
        funext a
        cases a with
        | inl a => exact congrFun hxs.symm a
        | inr _ => rfl
      obtain ⟨z,hz,hzy⟩ := (he y).mp (hu.symm ▸ hx)
      exact ⟨z,hz,by unfold F; rw [hzy,hu]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(he _).mpr ⟨z,hz,rfl⟩,rfl⟩
  have hI : vanishingIdeal K (fixedSingles s) = Ideal.comap (aeval m) I := by
    rw [hr]
    ext p
    rw [Ideal.mem_comap]
    conv_rhs => rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I]
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image]
    apply forall_congr'
    intro z
    rw [← AlgHom.comp_apply, hf]
  rw [hI]
  exact Ideal.IsPrime.comap _

theorem three_fibre_prime (s : Exc 3 v 1 → K) :
    (vanishingIdeal K (fixedSingles s)).IsPrime := by
  let b := Module.finBasis K (multiplySingle s).ker
  apply image_prime s b ⊥ (by infer_instance)
  intro y
  let x := Sum.elim s (centre s - y)
  have hc : eval x ∘ centered K = y := by
    have hs : eval x ∘ S K = s := by funext; simp [x,S]
    funext a
    rw [Function.comp_apply,centered,map_sub,map_mul,eval_C,dividedSquare,map_mul,eval_C,
      map_wedge,hs,D,eval_X]
    exact sub_sub_cancel _ _
  have he (z : Exc 3 v 3) : eval x (exterior K 3 v 3 z) = multiplySingle s y z := by
    rw [ev_inc, hc, incMatrix, LinearMap.toMatrix'_mulVec]
    rfl
  constructor
  · intro hx
    have hy : y ∈ (multiplySingle s).ker := by
      apply LinearMap.mem_ker.mpr
      funext z
      rw [← he]
      exact (mem_iff_exterior K x).mp hx 3 le_rfl z
    exact ⟨b.equivFun ⟨y,hy⟩,by rw [zeroLocus_bot]; trivial,
      congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨y,hy⟩)⟩
  · rintro ⟨z,_,rfl⟩
    rw [mem_iff_exterior]
    intro k hk a
    have hh := Finset.card_le_univ a.1.val
    rw [a.1.property, Fintype.card_fin] at hh
    obtain rfl : k = 3 := by omega
    exact (he a).trans (congrFun (LinearMap.mem_ker.mp (b.equivFun.symm z).property) a)

theorem four_fibre_prime (s : Singles K) :
    (vanishingIdeal K (fixedSingles s)).IsPrime := by
  let b := Module.finBasis K (multiplySingle s).ker
  let c := 2 * pairing K (halfSquare s) (halfSquare s) / 9
  let q := quadLevel (restrictedHessian s) b c
  have hir : Irreducible q := quadLevel_irreducible (restrictedHessian s)
    (fun u v => pairing_symm u.val v.val) (le_trans (by decide) (ccsd_44_fibre_ranks s).2) b c
  apply image_prime s b (Ideal.span {q}) ((Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime)
  intro y
  change pt s ((3:K)⁻¹ • halfSquare s - y) ∈ _ ↔ _
  have he := fibre44 s ((3:K)⁻¹ • halfSquare s - y)
  dsimp only at he
  rw [he]
  rw [sub_sub_cancel]
  have hz (z) : z ∈ zeroLocus K (Ideal.span {q}) ↔
      9 * pairing K (b.equivFun.symm z).val (b.equivFun.symm z).val =
        2 * pairing K (halfSquare s) (halfSquare s) := by
    rw [zeroLocus_span]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, aeval_eq_eval, q,
      quadLevel_eval, sub_eq_zero, c, eq_div_iff (by norm_num : (9:K) ≠ 0), mul_comm _ (9:K)]
    rfl
  constructor
  · rintro ⟨hy,he⟩
    refine ⟨b.equivFun ⟨y,hy⟩,(hz _).mpr ?_,?_⟩ <;>
      rw [b.equivFun.symm_apply_apply]
    · exact he
  · rintro ⟨z,h,rfl⟩
    exact ⟨(b.equivFun.symm z).property,(hz z).mp h⟩

end W4_CoupledCluster.Stage12CCdeg
