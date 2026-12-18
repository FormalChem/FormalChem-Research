import Conjectures.CoupledCluster.CCGlobalCIAndExcess
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

open scoped BigOperators
open MvPolynomial
open W4_CoupledCluster.CCResolventDegree

namespace W4_CoupledCluster.CCRegularHilbert

noncomputable section

section RegularBridge

variable {R σ : Type*} [CommRing R] {r : ℕ}

theorem ofList_take_ofFn (f : Fin r → MvPolynomial σ R) (i : Fin r) :
    Ideal.ofList ((List.ofFn f).take i) =
      Ideal.span (Set.range fun j : {j : Fin r // j < i} => f j.val) := by
  unfold Ideal.ofList
  congr 1
  ext p
  change p ∈ (List.ofFn f).take i ↔ ∃ j : {j : Fin r // j < i}, f j.val = p
  rw [← Fin.ofFn_take_eq_take_ofFn (Nat.le_of_lt i.isLt) f]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨⟨j.val, lt_trans j.isLt i.isLt⟩, j.isLt⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j.val.val, j.property⟩, rfl⟩

theorem colon_to_weaklyRegular (f : Fin r → MvPolynomial σ R)
    (h : IsRegularSeq f) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) (List.ofFn f) := by
  constructor
  intro i hi
  have hir : i < r := by simpa using hi
  rw [Ideal.smul_eq_mul, Ideal.mul_top,
    ofList_take_ofFn f ⟨i, hir⟩,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  apply h ⟨i, hir⟩ p
  simpa [smul_eq_mul, mul_comm] using hp

theorem ofList_ne_top_of_constantCoeff_zero [Nontrivial R]
    (f : Fin r → MvPolynomial σ R)
    (h : ∀ i, constantCoeff (f i) = 0) :
    Ideal.ofList (List.ofFn f) ≠ ⊤ := by
  have hle : Ideal.ofList (List.ofFn f) ≤ RingHom.ker constantCoeff := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact h i
  intro ht
  have hz := hle (ht ▸ (show (1 : MvPolynomial σ R) ∈ (⊤ : Ideal _) from trivial))
  change constantCoeff (1 : MvPolynomial σ R) = 0 at hz
  exact one_ne_zero ((map_one constantCoeff).symm.trans hz)

theorem quotient_nontrivial_of_constantCoeff_zero [Nontrivial R]
    (f : Fin r → MvPolynomial σ R)
    (h : ∀ i, constantCoeff (f i) = 0) :
    Nontrivial (MvPolynomial σ R ⧸ Ideal.ofList (List.ofFn f)) := by
  exact Ideal.Quotient.nontrivial_iff.mpr (ofList_ne_top_of_constantCoeff_zero f h)

theorem colon_to_regular [Nontrivial R] (f : Fin r → MvPolynomial σ R)
    (h : IsRegularSeq f) (hzero : ∀ i, constantCoeff (f i) = 0) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ R) (List.ofFn f) := by
  refine ⟨colon_to_weaklyRegular f h, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact (ofList_ne_top_of_constantCoeff_zero f hzero).symm

theorem disjoint_monomials_colon_regular (m : Fin r → σ →₀ ℕ)
    (hdisjoint : ∀ i j, i ≠ j → ∀ x, m i x = 0 ∨ m j x = 0) :
    IsRegularSeq (fun i => (monomial (m i) 1 : MvPolynomial σ R)) := by
  classical
  intro i p hp
  let s := Set.range (fun j : {j : Fin r // j < i} => m j.val)
  have hs : (fun t => monomial t (1 : R)) '' s =
      Set.range (fun j : {j : Fin r // j < i} => monomial (m j.val) 1) :=
    (Set.range_comp _ _).symm
  rw [← hs, mem_ideal_span_monomial_image] at hp ⊢
  intro e he
  have he' : e + m i ∈ (p * monomial (m i) 1).support := by
    simpa only [mem_support_iff, coeff_mul_monomial, mul_one] using he
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hp _ he'
  refine ⟨_, ⟨j, rfl⟩, fun x => ?_⟩
  rcases hdisjoint i j.val (ne_of_gt j.property) x with hx | hx
  · simpa only [Finsupp.add_apply, hx, add_zero] using hj x
  · simp only [hx, zero_le]

theorem disjoint_monomials_isRegular [Nontrivial R] (m : Fin r → σ →₀ ℕ)
    (hdisjoint : ∀ i j, i ≠ j → ∀ x, m i x = 0 ∨ m j x = 0)
    (hpos : ∀ i, m i ≠ 0) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ R)
      (List.ofFn fun i => (monomial (m i) 1 : MvPolynomial σ R)) := by
  classical
  apply colon_to_regular _ (disjoint_monomials_colon_regular m hdisjoint)
  intro i
  simp [constantCoeff_monomial, hpos i]

end RegularBridge

section Homogeneous

variable {K σ : Type*} [Field K]

theorem constantCoeff_eq_zero_of_homogeneous {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (hd : 0 < d) : constantCoeff f = 0 := by
  exact hf.coeff_eq_zero (by simpa using hd.ne)

theorem homogeneous_colon_to_regular {r : ℕ} (f : Fin r → MvPolynomial σ K)
    (d : Fin r → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hd : ∀ i, 0 < d i) (h : IsRegularSeq f) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ K) (List.ofFn f) :=
  colon_to_regular f h fun i => constantCoeff_eq_zero_of_homogeneous (hf i) (hd i)

theorem homogeneousComponent_mul_homogeneous {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (p : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent (n + d) (p * f) = homogeneousComponent n p * f := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial c rfl).mul hf),
      homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]

theorem homogeneousComponent_mul_eq_zero_of_lt {f : MvPolynomial σ K} {d n : ℕ}
    (hf : f.IsHomogeneous d) (hn : n < d) (p : MvPolynomial σ K) :
    homogeneousComponent n (p * f) = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial c rfl).mul hf),
      ite_eq_right (by omega)]
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_zero]

theorem homogeneous_mem_span_representation {r n : ℕ}
    (f : Fin r → MvPolynomial σ K) (d : Fin r → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous n) (hmem : p ∈ Ideal.span (Set.range f)) :
    ∃ c : Fin r → MvPolynomial σ K,
      (∀ i, (c i).IsHomogeneous (n - d i)) ∧
      (∀ i, n < d i → c i = 0) ∧ ∑ i, c i * f i = p := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let c' : Fin r → MvPolynomial σ K :=
    fun i => if d i ≤ n then homogeneousComponent (n - d i) (c i) else 0
  refine ⟨c', ?_, ?_, ?_⟩
  · intro i
    dsimp only [c']
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero σ K _
  · intro i hi
    exact ite_eq_right (by omega)
  · have h := congrArg (homogeneousComponent n : MvPolynomial σ K → MvPolynomial σ K) hc
    rw [map_sum, homogeneousComponent_eq_self hp] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c']
    split_ifs with hi
    · have ht := homogeneousComponent_mul_homogeneous (hf i) (c i) (n - d i)
      simpa only [Nat.sub_add_cancel hi] using ht.symm
    · rw [zero_mul, homogeneousComponent_mul_eq_zero_of_lt (hf i) (by omega)]

/-- Degree `n` elements of an ideal, viewed in the homogeneous polynomial space. -/
abbrev idealPiece (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    Submodule K (homogeneousSubmodule σ K n) :=
  (I.restrictScalars K).comap (homogeneousSubmodule σ K n).subtype

/-- The degree `n` quotient by the homogeneous elements of an ideal. -/
abbrev QuotientPiece (I : Ideal (MvPolynomial σ K)) (n : ℕ) :=
  homogeneousSubmodule σ K n ⧸ idealPiece I n

noncomputable def hilbertFunction (I : Ideal (MvPolynomial σ K)) (n : ℕ) : ℕ :=
  Module.finrank K (QuotientPiece I n)

instance homogeneousPiece_finite [Finite σ] (n : ℕ) :
    Module.Finite K (homogeneousSubmodule σ K n) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)

instance quotientPiece_finite [Finite σ] (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    Module.Finite K (QuotientPiece I n) := inferInstance

theorem idealPiece_add_quotientPiece [Finite σ] (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    hilbertFunction I n + Module.finrank K (idealPiece I n) =
      Module.finrank K (homogeneousSubmodule σ K n) :=
  (idealPiece I n).finrank_quotient_add_finrank

theorem finrank_homogeneousPiece [Fintype σ] (n : ℕ) :
    Module.finrank K (homogeneousSubmodule σ K n) =
      (Fintype.card σ + n - 1).choose n := by
  classical
  let : Fintype {d : σ →₀ ℕ // d.degree = n} :=
    (Finsupp.finite_of_degree_eq (σ := σ) n).fintype
  let e : homogeneousSubmodule σ K n ≃ₗ[K] {d : σ →₀ ℕ // d.degree = n} →₀ K :=
    LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ K n) ≪≫ₗ
      AddMonoidAlgebra.supportedEquivFinsupp _
  rw [e.finrank_eq, Module.finrank_finsupp_self]
  let e' : Sym σ n ≃ {d : σ →₀ ℕ // d.degree = n} := Sym.equivNatSum σ n
  calc
    _ = Fintype.card (Sym σ n) := Fintype.card_congr e'.symm
    _ = _ := Sym.card_sym_eq_choose n

theorem finrank_homogeneousPiece_fin (m n : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (m + 1)) K n) = (n + m).choose m := by
  rw [finrank_homogeneousPiece, Fintype.card_fin]
  have h : m + 1 + n - 1 = n + m := by omega
  rw [h]
  simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (Nat.le_add_right n m)).symm

theorem hilbertFunction_bot [Fintype σ] (n : ℕ) :
    hilbertFunction (⊥ : Ideal (MvPolynomial σ K)) n =
      (Fintype.card σ + n - 1).choose n := by
  have h : idealPiece (⊥ : Ideal (MvPolynomial σ K)) n = ⊥ := by
    change LinearMap.ker (homogeneousSubmodule σ K n).subtype = ⊥
    exact LinearMap.ker_eq_bot.mpr (homogeneousSubmodule σ K n).injective_subtype
  unfold hilbertFunction QuotientPiece
  rw [h, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, finrank_homogeneousPiece]

/-- A linear choice of representatives within the specified homogeneous degree. -/
def quotientSection (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    QuotientPiece I n →ₗ[K] homogeneousSubmodule σ K n :=
  Classical.choose ((idealPiece I n).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _))

theorem quotientSection_spec (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    (idealPiece I n).mkQ.comp (quotientSection I n) = LinearMap.id :=
  Classical.choose_spec ((idealPiece I n).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _))

theorem quotientSection_remainder_mem (I : Ideal (MvPolynomial σ K)) (n : ℕ)
    (p : homogeneousSubmodule σ K n) :
    p.val - (quotientSection I n ((idealPiece I n).mkQ p)).val ∈ I := by
  have h := LinearMap.congr_fun (quotientSection_spec I n) ((idealPiece I n).mkQ p)
  exact (Submodule.Quotient.eq (idealPiece I n)).mp h.symm

theorem homogeneous_reduction {r n : ℕ} (f : Fin r → MvPolynomial σ K) (d : Fin r → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (p : homogeneousSubmodule σ K n) :
    ∃ c : Fin r → MvPolynomial σ K,
      (∀ i, (c i).IsHomogeneous (n - d i)) ∧ (∀ i, n < d i → c i = 0) ∧
      p.val = (quotientSection (Ideal.span (Set.range f)) n
        ((idealPiece (Ideal.span (Set.range f)) n).mkQ p)).val + ∑ i, c i * f i := by
  obtain ⟨c, hc, hz, he⟩ := homogeneous_mem_span_representation f d hf
    (p.property.sub (quotientSection (Ideal.span (Set.range f)) n
      ((idealPiece (Ideal.span (Set.range f)) n).mkQ p)).property)
    (quotientSection_remainder_mem _ n p)
  refine ⟨c, hc, hz, ?_⟩
  rw [he]
  ring

def homogeneousRepresentatives (I : Ideal (MvPolynomial σ K)) : Set (MvPolynomial σ K) :=
  Set.range fun p : (n : ℕ) × QuotientPiece I n => (quotientSection I p.1 p.2).val

theorem homogeneousRepresentatives_span {r : ℕ}
    (f : Fin r → MvPolynomial σ K) (d : Fin r → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i) :
    Submodule.span (Algebra.adjoin K (Set.range f))
      (homogeneousRepresentatives (Ideal.span (Set.range f))) = ⊤ := by
  classical
  let I := Ideal.span (Set.range f)
  let A := Algebra.adjoin K (Set.range f)
  let L : Submodule A (MvPolynomial σ K) := Submodule.span A (homogeneousRepresentatives I)
  have hmem : ∀ n, ∀ p : homogeneousSubmodule σ K n, p.val ∈ L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p
      obtain ⟨c, hc, hz, he⟩ := homogeneous_reduction f d hf p
      rw [he]
      apply L.add_mem
      · exact Submodule.subset_span ⟨⟨n, (idealPiece I n).mkQ p⟩, rfl⟩
      · apply L.sum_mem
        intro i _
        by_cases hni : n < d i
        · rw [hz i hni, zero_mul]
          exact L.zero_mem
        · have hci := ih (n - d i) (by have := hd i; omega) ⟨c i, hc i⟩
          have hfi : f i ∈ A := Algebra.subset_adjoin ⟨i, rfl⟩
          have hmul : f i * c i ∈ L := L.smul_mem ⟨f i, hfi⟩ hci
          simpa only [mul_comm] using hmul
  apply top_unique
  intro p _
  change p ∈ L
  rw [← sum_homogeneousComponent p]
  exact L.sum_mem fun n _ => hmem n ⟨_, homogeneousComponent_mem n p⟩

def homogeneousMul {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (n : ℕ) :
    homogeneousSubmodule σ K n →ₗ[K] homogeneousSubmodule σ K (n + d) where
  toFun p := ⟨p.val * f, p.property.mul hf⟩
  map_add' p q := Subtype.ext (add_mul p.val q.val f)
  map_smul' c p := Subtype.ext (smul_mul_assoc c p.val f)

def quotientMul (I : Ideal (MvPolynomial σ K)) {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (n : ℕ) :
    QuotientPiece I n →ₗ[K] QuotientPiece I (n + d) :=
  (idealPiece I n).mapQ (idealPiece I (n + d)) (homogeneousMul hf n)
    (fun _ hp => I.mul_mem_right f hp)

def quotientTransition (I J : Ideal (MvPolynomial σ K)) (hIJ : I ≤ J) (n : ℕ) :
    QuotientPiece I n →ₗ[K] QuotientPiece J n :=
  (idealPiece I n).mapQ (idealPiece J n) LinearMap.id (fun _ hp => hIJ hp)

theorem quotientTransition_surjective (I J : Ideal (MvPolynomial σ K))
    (hIJ : I ≤ J) (n : ℕ) : Function.Surjective (quotientTransition I J hIJ n) := by
  intro x
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (idealPiece J n) x
  exact ⟨Submodule.Quotient.mk p, rfl⟩

theorem quotientMul_injective (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    (hreg : IsSMulRegular (MvPolynomial σ K ⧸ I) f) (n : ℕ) :
    Function.Injective (quotientMul I hf n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (idealPiece I n) x
  change Submodule.Quotient.mk (homogeneousMul hf n p) = 0 at hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hp : p.val * f ∈ I := (Submodule.Quotient.mk_eq_zero (idealPiece I (n + d))).mp hx
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem I f).mp hreg p.val
    (by simpa only [smul_eq_mul, mul_comm] using hp)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem quotientMul_range_eq_ker (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    LinearMap.range (quotientMul I hf n) =
      LinearMap.ker (quotientTransition I (I ⊔ Ideal.span {f}) le_sup_left (n + d)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (idealPiece I n) y
    change Submodule.Quotient.mk (homogeneousMul hf n p) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right)
      (Ideal.mem_span_singleton'.mpr ⟨p.val, rfl⟩)
  · intro hx
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (idealPiece I (n + d)) x
    change Submodule.Quotient.mk p = 0 at hx
    have hp : p.val ∈ I ⊔ Ideal.span {f} :=
      (Submodule.Quotient.mk_eq_zero (idealPiece (I ⊔ Ideal.span {f}) (n + d))).mp hx
    rw [sup_comm, Ideal.mem_span_singleton_sup] at hp
    obtain ⟨u, v, hv, huv⟩ := hp
    have he := congrArg (homogeneousComponent (n + d) : MvPolynomial σ K → MvPolynomial σ K) huv
    rw [map_add, homogeneousComponent_mul_homogeneous hf,
      homogeneousComponent_eq_self p.property] at he
    refine ⟨Submodule.Quotient.mk ⟨homogeneousComponent n u,
      homogeneousComponent_mem n u⟩, ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    change homogeneousComponent n u * f - p.val ∈ I
    rw [← he]
    simpa only [sub_add_cancel_left] using
      I.neg_mem (homogeneousComponent_mem_of_mem hI hv (n + d))

theorem idealPiece_sup_eq_of_lt (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d n : ℕ} (hf : f.IsHomogeneous d) (hn : n < d) :
    idealPiece (I ⊔ Ideal.span {f}) n = idealPiece I n := by
  apply le_antisymm
  · intro p hp
    change p.val ∈ I ⊔ Ideal.span {f} at hp
    rw [sup_comm, Ideal.mem_span_singleton_sup] at hp
    obtain ⟨u, v, hv, huv⟩ := hp
    have he := congrArg (homogeneousComponent n : MvPolynomial σ K → MvPolynomial σ K) huv
    rw [map_add, homogeneousComponent_mul_eq_zero_of_lt hf hn, zero_add,
      homogeneousComponent_eq_self p.property] at he
    change p.val ∈ I
    rw [← he]
    exact homogeneousComponent_mem_of_mem hI hv n
  · intro p hp
    exact (show I ≤ I ⊔ Ideal.span {f} from le_sup_left) hp

theorem hilbertFunction_regular_step_add [Finite σ] (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    (hreg : IsSMulRegular (MvPolynomial σ K ⧸ I) f) (n : ℕ) :
    hilbertFunction (I ⊔ Ideal.span {f}) (n + d) + hilbertFunction I n =
      hilbertFunction I (n + d) := by
  have h := (quotientTransition I (I ⊔ Ideal.span {f}) le_sup_left (n + d)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (quotientTransition_surjective _ _ _ _),
    finrank_top, ← quotientMul_range_eq_ker I hI hf n,
    LinearMap.finrank_range_of_inj (quotientMul_injective I hf hreg n)] at h
  exact h

theorem hilbertFunction_regular_step [Finite σ] (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    (hreg : IsSMulRegular (MvPolynomial σ K ⧸ I) f) (n : ℕ) :
    hilbertFunction (I ⊔ Ideal.span {f}) n +
      (if d ≤ n then hilbertFunction I (n - d) else 0) = hilbertFunction I n := by
  by_cases hn : d ≤ n
  · simpa only [ite_eq_left hn, Nat.sub_add_cancel hn] using
      hilbertFunction_regular_step_add I hI hf hreg (n - d)
  · simp only [ite_eq_right hn, add_zero, hilbertFunction, QuotientPiece]
    rw [idealPiece_sup_eq_of_lt I hI hf (Nat.lt_of_not_ge hn)]

def hilbertSeries (I : Ideal (MvPolynomial σ K)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (hilbertFunction I n : ℤ)

theorem hilbertSeries_regular_step [Finite σ] (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    (hreg : IsSMulRegular (MvPolynomial σ K ⧸ I) f) :
    hilbertSeries (I ⊔ Ideal.span {f}) = hilbertSeries I * (1 - PowerSeries.X ^ d) := by
  ext n
  simp only [hilbertSeries, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul_X_pow']
  have h := hilbertFunction_regular_step I hI hf hreg n
  by_cases hn : d ≤ n
  · simp only [ite_eq_left hn] at h ⊢
    omega
  · simp only [ite_eq_right hn, add_zero] at h ⊢
    simp only [h, sub_zero]

theorem hilbertSeries_bot (m : ℕ) :
    hilbertSeries (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) =
      (PowerSeries.invOneSubPow ℤ (m + 1)).val := by
  ext n
  simp only [hilbertSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, hilbertFunction_bot, Fintype.card_fin]
  congr 1
  have h : m + 1 + n - 1 = m + n := by omega
  rw [h]
  simpa only [Nat.add_sub_cancel_right] using (Nat.choose_symm (Nat.le_add_left n m)).symm

theorem ofList_isHomogeneous (fs : List (MvPolynomial σ K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2) :
    (Ideal.ofList (fs.map Prod.fst)).IsHomogeneous (homogeneousSubmodule σ K) := by
  apply Ideal.homogeneous_span
  intro f hfmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfmem
  exact ⟨p.2, hf p hp⟩

theorem completeIntersection_hilbertSeries (m : ℕ)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst)) :
    hilbertSeries (Ideal.ofList (fs.map Prod.fst)) =
      (fs.map fun p => (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod *
        (PowerSeries.invOneSubPow ℤ (m + 1)).val := by
  suffices h : ∀ (gs : List (MvPolynomial (Fin (m + 1)) K × ℕ)),
      (∀ p ∈ gs, p.1.IsHomogeneous p.2) →
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (m + 1)) K) (gs.map Prod.fst) →
      hilbertSeries (Ideal.ofList (gs.map Prod.fst)) =
        (gs.map fun p => (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod *
          (PowerSeries.invOneSubPow ℤ (m + 1)).val from h fs hf hreg.toIsWeaklyRegular
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _
    simpa only [List.map_nil, Ideal.ofList_nil, List.prod_nil, one_mul] using hilbertSeries_bot (K := K) m
  | append_singleton gs p ih =>
    intro hh hr
    have hhgs : ∀ x ∈ gs, x.1.IsHomogeneous x.2 :=
      fun x hx => hh x (List.mem_append_left _ hx)
    have hhp : p.1.IsHomogeneous p.2 := hh p (by simp)
    have hrgs : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (m + 1)) K)
        (gs.map Prod.fst) :=
      ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).mp
        (by simpa only [List.map_append, List.map_singleton] using hr)).1
    have hrp := hr.regular_mod_prev gs.length (by simp)
    have ht : ((gs ++ [p]).map Prod.fst).take gs.length = gs.map Prod.fst := by simp
    rw [ht, Ideal.smul_eq_mul, Ideal.mul_top] at hrp
    have hg : ((gs ++ [p]).map Prod.fst)[gs.length] = p.1 := by simp
    rw [hg] at hrp
    simp only [List.map_append, List.map_singleton, Ideal.ofList_append, Ideal.ofList_singleton,
      List.prod_append, List.prod_singleton]
    rw [hilbertSeries_regular_step _ (ofList_isHomogeneous gs hhgs) hhp hrp, ih hhgs hrgs]
    ring

theorem completeIntersection_hilbertFunction (m n : ℕ)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst)) :
    (hilbertFunction (Ideal.ofList (fs.map Prod.fst)) n : ℤ) =
      PowerSeries.coeff n ((fs.map fun p => (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod *
        (PowerSeries.invOneSubPow ℤ (m + 1)).val) := by
  rw [← completeIntersection_hilbertSeries m fs hf hreg]
  simp only [hilbertSeries, PowerSeries.coeff_mk]

theorem linear_quadratic_hilbertSeries (m r : ℕ)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate r 2) :
    hilbertSeries (Ideal.ofList (fs.map Prod.fst)) =
      (1 - PowerSeries.X ^ 2) ^ r * (PowerSeries.invOneSubPow ℤ m).val := by
  rw [completeIntersection_hilbertSeries m fs hf hreg]
  have he : fs.map (fun p => (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)) =
      (fs.map Prod.snd).map (fun d => (1 - PowerSeries.X ^ d : PowerSeries ℤ)) := by
    rw [List.map_map]
    rfl
  rw [he, hdeg]
  simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, pow_one]
  calc
    _ = (1 - PowerSeries.X ^ 2) ^ r *
        ((1 - PowerSeries.X) ^ 1 * (PowerSeries.invOneSubPow ℤ (m + 1)).val) := by ring
    _ = _ := by rw [PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val]

theorem quadratic_series_coefficient (m r n : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ r *
      (PowerSeries.invOneSubPow ℤ m).val) =
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (r.choose j : ℤ) *
      (if 2 * j ≤ n then ((n - 2 * j + m - 1).choose (m - 1) : ℤ) else 0) := by
  classical
  rw [show (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ r =
    (-(PowerSeries.X ^ 2) + 1 : PowerSeries ℤ) ^ r by congr 1; ring, add_pow]
  simp only [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (-(PowerSeries.X ^ 2) : PowerSeries ℤ) ^ j * 1 ^ (r - j) *
      (r.choose j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ m).val =
      PowerSeries.C ((-1 : ℤ) ^ j * (r.choose j : ℤ)) *
        ((PowerSeries.invOneSubPow ℤ m).val * PowerSeries.X ^ (2 * j)) := by
    rw [neg_pow]
    simp only [one_pow, mul_one, pow_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [he, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ m hm,
    PowerSeries.coeff_mk]
  rw [show m - 1 + (n - 2 * j) = n - 2 * j + m - 1 by omega]

theorem linear_quadratic_hilbertFunction (m r n : ℕ) (hm : 1 ≤ m)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate r 2) :
    (hilbertFunction (Ideal.ofList (fs.map Prod.fst)) n : ℤ) =
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (r.choose j : ℤ) *
      (if 2 * j ≤ n then ((n - 2 * j + m - 1).choose (m - 1) : ℤ) else 0) := by
  have h := congrArg (PowerSeries.coeff n) (linear_quadratic_hilbertSeries m r fs hf hreg hdeg)
  simp only [hilbertSeries, PowerSeries.coeff_mk] at h
  exact h.trans (quadratic_series_coefficient m r n hm)

theorem quadratic_series_factor (m r : ℕ) (hr : r ≤ m) :
    (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ r * (PowerSeries.invOneSubPow ℤ m).val =
      (1 + PowerSeries.X) ^ r * (PowerSeries.invOneSubPow ℤ (m - r)).val := by
  rw [show (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) =
    (1 + PowerSeries.X) * (1 - PowerSeries.X) by ring, mul_pow, mul_assoc]
  have h := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ (m - r) r
  rw [Nat.sub_add_cancel hr] at h
  rw [h]

theorem linear_quadratic_hilbertSeries_reduced (m r : ℕ) (hr : r ≤ m)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate r 2) :
    hilbertSeries (Ideal.ofList (fs.map Prod.fst)) =
      (1 + PowerSeries.X) ^ r * (PowerSeries.invOneSubPow ℤ (m - r)).val := by
  rw [linear_quadratic_hilbertSeries m r fs hf hreg hdeg, quadratic_series_factor m r hr]

theorem linear_quadratic_hilbertFunction_artinian (m n : ℕ)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate m 2) :
    hilbertFunction (Ideal.ofList (fs.map Prod.fst)) n = m.choose n := by
  have h := congrArg (PowerSeries.coeff n)
    (linear_quadratic_hilbertSeries_reduced m m le_rfl fs hf hreg hdeg)
  simp only [hilbertSeries, PowerSeries.coeff_mk, Nat.sub_self,
    PowerSeries.invOneSubPow_zero, Units.val_one, mul_one] at h
  have hp : (1 + PowerSeries.X : PowerSeries ℤ) ^ m =
      (((1 + Polynomial.X) ^ m : Polynomial ℤ) : PowerSeries ℤ) := by simp
  rw [hp, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow] at h
  exact_mod_cast h

theorem positive_quadratic_series_coefficient (m r n : ℕ) (hr : r < m) :
    PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℤ) ^ r *
      (PowerSeries.invOneSubPow ℤ (m - r)).val) =
    ∑ j ∈ Finset.range (r + 1), (r.choose j : ℤ) *
      (if j ≤ n then ((n - j + (m - r - 1)).choose (m - r - 1) : ℤ) else 0) := by
  rw [add_comm (1 : PowerSeries ℤ), add_pow]
  simp only [Finset.sum_mul, map_sum, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (PowerSeries.X ^ j), mul_assoc, PowerSeries.coeff_natCast_mul,
    PowerSeries.coeff_X_pow_mul',
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ (m - r) (by omega),
    PowerSeries.coeff_mk, show m - r - 1 + (n - j) = n - j + (m - r - 1) by omega]

theorem linear_quadratic_hilbertFunction_positive (m r n : ℕ) (hr : r < m)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate r 2) :
    hilbertFunction (Ideal.ofList (fs.map Prod.fst)) n =
    ∑ j ∈ Finset.range (r + 1), r.choose j *
      (if j ≤ n then (n - j + (m - r - 1)).choose (m - r - 1) else 0) := by
  have h := congrArg (PowerSeries.coeff n)
    (linear_quadratic_hilbertSeries_reduced m r hr.le fs hf hreg hdeg)
  simp only [hilbertSeries, PowerSeries.coeff_mk] at h
  rw [positive_quadratic_series_coefficient m r n hr] at h
  exact_mod_cast h

def completeIntersectionHilbertPolynomial (m r : ℕ) : Polynomial ℚ :=
  Polynomial.hilbertPoly ((1 + Polynomial.X) ^ r) (m - r)

theorem completeIntersectionHilbertPolynomial_degree (m r : ℕ) (hr : r < m) :
    (completeIntersectionHilbertPolynomial m r).natDegree = m - r - 1 := by
  have hroot : ((1 + Polynomial.X : Polynomial ℚ) ^ r).rootMultiplicity 1 = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X]
    norm_num
  have hp : (1 + Polynomial.X : Polynomial ℚ) ^ r ≠ 0 :=
    pow_ne_zero _ (by
      intro h
      have he := congrArg (Polynomial.eval 1) h
      norm_num at he)
  unfold completeIntersectionHilbertPolynomial
  rw [Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hp (by omega),
    hroot, Nat.sub_zero]

private theorem map_invOneSubPow_int_rat (d : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOneSubPow ℤ d).val =
      (PowerSeries.invOneSubPow ℚ d).val := by
  cases d with
  | zero => simp only [PowerSeries.invOneSubPow_zero, Units.val_one, map_one]
  | succ d =>
    ext n
    simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_map, PowerSeries.coeff_mk, Int.coe_castRingHom, Int.cast_natCast]

theorem linear_quadratic_hilbertFunction_stable (m r n : ℕ) (hr : r ≤ m) (hn : r < n)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate r 2) :
    (hilbertFunction (Ideal.ofList (fs.map Prod.fst)) n : ℚ) =
      (completeIntersectionHilbertPolynomial m r).eval (n : ℚ) := by
  have hs := congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (linear_quadratic_hilbertSeries_reduced m r hr fs hf hreg hdeg)
  simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X,
    map_invOneSubPow_int_rat] at hs
  have h := congrArg (PowerSeries.coeff n) hs
  simp only [PowerSeries.coeff_map, hilbertSeries, PowerSeries.coeff_mk,
    Int.coe_castRingHom, Int.cast_natCast] at h
  have hp : (1 + PowerSeries.X : PowerSeries ℚ) ^ r =
      (((1 + Polynomial.X) ^ r : Polynomial ℚ) : PowerSeries ℚ) := by simp
  rw [hp, Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (m - r)] at h
  · exact h
  · have hnumer : ((1 + Polynomial.X : Polynomial ℚ) ^ r).natDegree = r := by
      rw [Polynomial.natDegree_pow]
      simp
    simpa only [hnumer] using hn

def linearQuadraticIdeal {m r : ℕ} (q : Fin r → MvPolynomial (Fin (m + 1)) K) :
    Ideal (MvPolynomial (Fin (m + 1)) K) :=
  Ideal.ofList (X 0 :: List.ofFn q)

private def linearQuadraticData {m r : ℕ} (q : Fin r → MvPolynomial (Fin (m + 1)) K) :
    List (MvPolynomial (Fin (m + 1)) K × ℕ) :=
  (X 0, 1) :: List.ofFn (fun i => (q i, 2))

private theorem linearQuadraticData_fst {m r : ℕ}
    (q : Fin r → MvPolynomial (Fin (m + 1)) K) :
    (linearQuadraticData q).map Prod.fst = X 0 :: List.ofFn q := by
  simp [linearQuadraticData, List.map_ofFn, Function.comp_def]

private theorem linearQuadraticData_snd {m r : ℕ}
    (q : Fin r → MvPolynomial (Fin (m + 1)) K) :
    (linearQuadraticData q).map Prod.snd = 1 :: List.replicate r 2 := by
  simp [linearQuadraticData, List.map_ofFn, Function.comp_def]

private theorem linearQuadraticData_homogeneous {m r : ℕ}
    (q : Fin r → MvPolynomial (Fin (m + 1)) K) (hq : ∀ i, (q i).IsHomogeneous 2) :
    ∀ p ∈ linearQuadraticData q, p.1.IsHomogeneous p.2 := by
  intro p hp
  simp only [linearQuadraticData, List.mem_cons, List.mem_ofFn] at hp
  rcases hp with rfl | ⟨i, rfl⟩
  · exact isHomogeneous_X K 0
  · exact hq i

theorem linearQuadraticIdeal_hilbertFunction {m r : ℕ} (hm : 1 ≤ m)
    (q : Fin r → MvPolynomial (Fin (m + 1)) K) (hq : ∀ i, (q i).IsHomogeneous 2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (X 0 :: List.ofFn q)) (n : ℕ) :
    (hilbertFunction (linearQuadraticIdeal q) n : ℤ) =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (r.choose j : ℤ) *
        (if 2 * j ≤ n then ((n - 2 * j + m - 1).choose (m - 1) : ℤ) else 0) := by
  have h := linear_quadratic_hilbertFunction m r n hm (linearQuadraticData q)
    (linearQuadraticData_homogeneous q hq)
    (by simpa only [linearQuadraticData_fst] using hreg) (linearQuadraticData_snd q)
  simpa only [linearQuadraticData_fst, linearQuadraticIdeal] using h

def mixedOrder {r : ℕ} (α : Fin (r + 1) → ℕ) : ℕ := ∑ i, α i

def mixedDegree {r : ℕ} (α : Fin (r + 1) → ℕ) : ℕ := α 0 + 2 * ∑ i : Fin r, α i.succ

theorem mixedDegree_add_zero {r : ℕ} (α : Fin (r + 1) → ℕ) :
    mixedDegree α + α 0 = 2 * mixedOrder α := by
  simp only [mixedOrder, mixedDegree, Fin.sum_univ_succ]
  omega

theorem mixedDegree_le_twice_order {r : ℕ} (α : Fin (r + 1) → ℕ) :
    mixedDegree α ≤ 2 * mixedOrder α := by
  have := mixedDegree_add_zero α
  omega

theorem mixedDegree_le_target {r a b : ℕ} (α : Fin (r + 1) → ℕ)
    (hα : mixedOrder α < b) : mixedDegree α ≤ a + 2 * b := by
  have := mixedDegree_le_twice_order α
  omega

theorem mixedShift_eq {r a b : ℕ} (α : Fin (r + 1) → ℕ)
    (hα : mixedOrder α < b) :
    a + 2 * b - mixedDegree α = a + 2 * (b - mixedOrder α) + α 0 := by
  have := mixedDegree_add_zero α
  omega

theorem mixedShift_ge {r a b : ℕ} (α : Fin (r + 1) → ℕ)
    (hα : mixedOrder α < b) : a + 2 ≤ a + 2 * b - mixedDegree α := by
  rw [mixedShift_eq α hα]
  omega

theorem mixedShift_stable {r a b : ℕ} (α : Fin (r + 1) → ℕ)
    (hα : mixedOrder α < b) (ha : r ≤ a) : r < a + 2 * b - mixedDegree α := by
  have := mixedShift_ge (a := a) α hα
  omega

def powerExponents (r b : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range b).filter (fun α => mixedOrder α < b)

theorem mem_powerExponents {r b : ℕ} (α : Fin (r + 1) → ℕ) :
    α ∈ powerExponents r b ↔ mixedOrder α < b := by
  classical
  rw [powerExponents, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), h⟩
    exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)) h

/-- The finite sum includes both the power bound and the degree bound. -/
def mixedShiftSum (H : ℕ → ℕ) (r b n : ℕ) : ℕ :=
  ∑ α ∈ powerExponents r b, if mixedDegree α ≤ n then H (n - mixedDegree α) else 0

theorem mixedShiftSum_at_target (H : ℕ → ℕ) (r a b : ℕ) :
    mixedShiftSum H r b (a + 2 * b) =
      ∑ α ∈ powerExponents r b, H (a + 2 * (b - mixedOrder α) + α 0) := by
  apply Finset.sum_congr rfl
  intro α hα
  have h := (mem_powerExponents α).mp hα
  rw [ite_eq_left (mixedDegree_le_target α h), mixedShift_eq α h]

theorem mixedShiftSum_stable (m r a b : ℕ) (hr : r ≤ m) (ha : r ≤ a)
    (fs : List (MvPolynomial (Fin (m + 1)) K × ℕ))
    (hf : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m + 1)) K)
      (fs.map Prod.fst))
    (hdeg : fs.map Prod.snd = 1 :: List.replicate r 2) :
    (mixedShiftSum (hilbertFunction (Ideal.ofList (fs.map Prod.fst))) r b (a + 2 * b) : ℚ) =
      ∑ α ∈ powerExponents r b,
        (completeIntersectionHilbertPolynomial m r).eval
          ((a + 2 * b - mixedDegree α : ℕ) : ℚ) := by
  unfold mixedShiftSum
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have h := (mem_powerExponents α).mp hα
  rw [ite_eq_left (mixedDegree_le_target α h)]
  exact linear_quadratic_hilbertFunction_stable m r _ hr (mixedShift_stable α h ha)
    fs hf hreg hdeg

theorem idealPowerPiece_finrank (m a b : ℕ) (I : Ideal (MvPolynomial (Fin (m + 1)) K)) :
    Module.finrank K (idealPiece (I ^ b) (a + 2 * b)) =
      (a + 2 * b + m).choose m - hilbertFunction (I ^ b) (a + 2 * b) := by
  have h := idealPiece_add_quotientPiece (I ^ b) (a + 2 * b)
  rw [finrank_homogeneousPiece_fin] at h
  omega

theorem hilbertFunction_top (n : ℕ) :
    hilbertFunction (⊤ : Ideal (MvPolynomial σ K)) n = 0 := by
  have h : idealPiece (⊤ : Ideal (MvPolynomial σ K)) n = ⊤ := by
    ext p
    rfl
  unfold hilbertFunction QuotientPiece
  rw [h]
  exact Module.finrank_zero_of_subsingleton

/-- The degree `n` part of the kernel of `S/I^(b+1) → S/I^b`. -/
def idealPowerLayer (I : Ideal (MvPolynomial σ K)) (b n : ℕ) :
    Submodule K (QuotientPiece (I ^ (b + 1)) n) :=
  LinearMap.ker (quotientTransition (I ^ (b + 1)) (I ^ b)
    (Ideal.pow_le_pow_right (Nat.le_succ b)) n)

theorem mem_idealPowerLayer_mk (I : Ideal (MvPolynomial σ K)) (b n : ℕ)
    (p : homogeneousSubmodule σ K n) :
    (Submodule.Quotient.mk p : QuotientPiece (I ^ (b + 1)) n) ∈ idealPowerLayer I b n ↔
      p.val ∈ I ^ b :=
  Submodule.Quotient.mk_eq_zero (idealPiece (I ^ b) n)

theorem hilbertFunction_power_succ [Finite σ] (I : Ideal (MvPolynomial σ K)) (b n : ℕ) :
    hilbertFunction (I ^ (b + 1)) n =
      hilbertFunction (I ^ b) n + Module.finrank K (idealPowerLayer I b n) := by
  have h := (quotientTransition (I ^ (b + 1)) (I ^ b)
    (Ideal.pow_le_pow_right (Nat.le_succ b)) n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (quotientTransition_surjective _ _ _ _), finrank_top] at h
  exact h.symm

theorem hilbertFunction_power_eq_sum_layers [Finite σ] (I : Ideal (MvPolynomial σ K)) (b n : ℕ) :
    hilbertFunction (I ^ b) n =
      ∑ k ∈ Finset.range b, Module.finrank K (idealPowerLayer I k n) := by
  induction b with
  | zero => simp only [pow_zero, Ideal.one_eq_top, hilbertFunction_top,
      Finset.range_zero, Finset.sum_empty]
  | succ b ih => rw [hilbertFunction_power_succ, Finset.sum_range_succ, ih]

theorem binomial_shift_convolution (r l b : ℕ) (hr : 1 ≤ r) :
    ∑ t ∈ Finset.range (b + 1), t.choose l * (b - t + r - 1).choose (r - 1) =
      (b + r).choose (l + r) := by
  let A : PowerSeries ℤ := PowerSeries.X ^ l * (PowerSeries.invOneSubPow ℤ (l + 1)).val
  let B : PowerSeries ℤ := (PowerSeries.invOneSubPow ℤ r).val
  have hA (t : ℕ) : PowerSeries.coeff t A = (t.choose l : ℤ) := by
    dsimp only [A]
    rw [PowerSeries.coeff_X_pow_mul',
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [Nat.add_sub_of_le h]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hB (t : ℕ) : PowerSeries.coeff t B = ((t + r - 1).choose (r - 1) : ℤ) := by
    dsimp only [B]
    rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ r hr,
      PowerSeries.coeff_mk, show r - 1 + t = t + r - 1 by omega]
  have hAB : A * B = PowerSeries.X ^ l * (PowerSeries.invOneSubPow ℤ (l + r + 1)).val := by
    dsimp only [A, B]
    rw [mul_assoc, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]
    congr 3
    omega
  have hcoeff : PowerSeries.coeff b (A * B) = ((b + r).choose (l + r) : ℤ) := by
    rw [hAB, PowerSeries.coeff_X_pow_mul',
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [show l + r + (b - l) = b + r by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [hA, hB] at hcoeff
  exact_mod_cast hcoeff

theorem binomial_convolution_vandermonde (a b m r : ℕ) (hr : 1 ≤ r) :
    ∑ t ∈ Finset.range (b + 1), (a + t + m).choose m *
      (b - t + r - 1).choose (r - 1) =
      ∑ l ∈ Finset.range (m + 1), (a + m).choose (m - l) * (b + r).choose (l + r) := by
  have hv (t : ℕ) : (a + t + m).choose m =
      ∑ l ∈ Finset.range (m + 1), t.choose l * (a + m).choose (m - l) := by
    rw [show a + t + m = t + (a + m) by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = (a + m).choose (m - l) *
        ∑ t ∈ Finset.range (b + 1), t.choose l * (b - t + r - 1).choose (r - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [binomial_shift_convolution r l b hr]

end Homogeneous

section CoprimeLift
open scoped MonomialOrder
variable {σ K ι : Type*} [Field K]
local notation "P" => MvPolynomial σ K

private abbrev gen (f : ι → P) (s : Finset ι) := Ideal.span (f '' (s : Set ι))

private theorem divide (o : MonomialOrder σ) (f : ι → P) (s : Finset ι)
    (hn : ∀ i, f i ≠ 0) (p : P) :
    ∃ t ∈ gen f s, ∃ r, p = t + r ∧
      ∀ j ∈ s, ∀ a ∈ r.support, ¬ o.degree (f j) ≤ a := by
  classical
  let b (j : s) := f j.val
  obtain ⟨q, r, he, _, hr⟩ := o.div (b := b)
    (fun j => isUnit_iff_ne_zero.mpr (o.leadingCoeff_ne_zero_iff.mpr (hn j))) p
  refine ⟨_, ?_, r, he, fun j hj a ha => hr a ha ⟨j,hj⟩⟩
  change Finsupp.linearCombination _ b q ∈ Submodule.span _ _
  have h : Set.range b = f '' (s : Set ι) := Set.range_comp _ _ |>.trans (by simp)
  rw [← h, ← Finsupp.range_linearCombination]
  exact ⟨q, rfl⟩

private theorem no_divisor (o : MonomialOrder σ) (f : ι → P) (s : Finset ι)
    {i : ι} (hi : i ∉ s) (hn : ∀ j, f j ≠ 0)
    (hd : ∀ j k, j ≠ k → ∀ x, o.degree (f j) x = 0 ∨ o.degree (f k) x = 0)
    {r : P} (hr : r ≠ 0)
    (hred : ∀ j ∈ s, ∀ a ∈ r.support, ¬ o.degree (f j) ≤ a) :
    ∀ j ∈ s, ¬ o.degree (f j) ≤ o.degree (r * f i) := by
  intro j hj h
  apply hred j hj _ (o.degree_mem_support hr)
  rw [o.degree_mul hr (hn i)] at h
  intro x
  rcases hd j i (fun he => hi (he ▸ hj)) x with hx | hx
  · simp [hx]
  · simpa [hx] using h x

private theorem leading_span (o : MonomialOrder σ) (f : ι → P)
    (hn : ∀ i, f i ≠ 0)
    (hd : ∀ j k, j ≠ k → ∀ x, o.degree (f j) x = 0 ∨ o.degree (f k) x = 0)
    (s : Finset ι) {p : P} (hp : p ∈ gen f s) (hnp : p ≠ 0) :
    ∃ j ∈ s, o.degree (f j) ≤ o.degree p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [gen] at hp; exact (hnp hp).elim
  | @insert i s hi ih =>
    rw [gen, Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at hp
    obtain ⟨u,t,ht,rfl⟩ := hp
    obtain ⟨v,hv,r,hr,hred⟩ := divide o f s hn u
    let z := v * f i + t
    have hz : z ∈ gen f s := (gen f s).add_mem ((gen f s).mul_mem_right _ hv) ht
    have he : u * f i + t = r * f i + z := by rw [hr]; dsimp [z]; ring
    rw [he] at hnp ⊢
    by_cases hr0 : r = 0
    · simp [hr0] at hnp ⊢
      obtain ⟨j,hj,h⟩ := ih hz hnp
      exact Or.inr ⟨j, hj, h⟩
    have hle : o.degree (f i) ≤ o.degree (r * f i) := by rw [o.degree_mul hr0 (hn i)]; exact le_add_self
    by_cases hz0 : z = 0
    · exact ⟨i, by simp, by simpa [hz0] using hle⟩
    obtain ⟨j,hj,hjz⟩ := ih hz hz0
    have hne : o.toSyn (o.degree z) ≠ o.toSyn (o.degree (r * f i)) := by
      intro h
      exact no_divisor o f s hi hn hd hr0 hred j hj (o.toSyn.injective h ▸ hjz)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, by simp, by rwa [o.degree_add_of_lt h]⟩
    · exact ⟨j, by simp [hj], by rwa [o.degree_add_eq_right_of_lt h]⟩

theorem pairwise_coprime_colon {n : ℕ} (o : MonomialOrder σ) (f : Fin n → P)
    (hn : ∀ i, f i ≠ 0)
    (hd : ∀ j k, j ≠ k → ∀ x, o.degree (f j) x = 0 ∨ o.degree (f k) x = 0) :
    IsRegularSeq f := by
  classical
  intro i p hp
  let s := Finset.Iio i
  have he : Set.range (fun j : {j : Fin n // j < i} => f j.val) = f '' (s : Set _) := by
    ext q
    simp [s]
  rw [he] at hp ⊢
  obtain ⟨t,ht,r,hr,hred⟩ := divide o f s hn p
  suffices h : r = 0 by simpa [hr, h] using ht
  by_contra h
  have hmem : r * f i ∈ gen f s := by
    simpa [hr, add_mul] using (gen f s).sub_mem hp ((gen f s).mul_mem_right (f i) ht)
  obtain ⟨j,hj,hdiv⟩ := leading_span o f hn hd s hmem (mul_ne_zero h (hn i))
  exact no_divisor o f s (by simp [s]) hn hd h hred j hj hdiv

universe u
private theorem exists_weight_order {τ : Type u} (w : τ → ℕ) : ∃ o : MonomialOrder.{u,u} τ,
    ∀ a b, Finsupp.weight w a < Finsupp.weight w b → a ≺[o] b := by
  classical
  let base : LinearOrder τ := WellOrderingRel.isWellOrder.linearOrder
  let : LinearOrder τ := @OrderDual.instLinearOrder τ base
  let : WellFoundedGT τ := WellOrderingRel.isWellOrder.wf
  let m : MonomialOrder.{u,u} τ := MonomialOrder.lex
  let F (a : τ →₀ ℕ) := toLex (Finsupp.weight w a, m.toSyn a)
  let L := LinearOrder.lift' F (fun x y h => m.toSyn.injective (congrArg (fun p => (ofLex p).2) h))
  have H : @IsOrderedAddMonoid (τ →₀ ℕ) _ L.toPartialOrder.toPreorder := by
    apply @IsOrderedAddMonoid.mk _ _ L.toPartialOrder.toPreorder <;> intro a b hab c
    · change F (a+c) ≤ F (b+c)
      change F a ≤ F b at hab
      simpa [F, Prod.Lex.toLex_le_toLex, map_add] using hab
    · change F (c+a) ≤ F (c+b)
      change F a ≤ F b at hab
      simpa [F, Prod.Lex.toLex_le_toLex, map_add] using hab
  let o : MonomialOrder.{u,u} τ := {
    syn := τ →₀ ℕ
    linearOrderSyn := L
    isOrderedAddMonoid_syn := H
    toSyn := AddEquiv.refl _
    toSyn_monotone := by
      intro a b hab
      change F a ≤ F b
      obtain ⟨c,rfl⟩ := exists_add_of_le hab
      simp only [F, map_add, Prod.Lex.toLex_le_toLex]
      rcases Nat.eq_zero_or_pos (Finsupp.weight w c) with h | h
      · exact Or.inr ⟨by simp [h], m.le_add_right _ _⟩
      · exact Or.inl (Nat.lt_add_of_pos_right h)
    wellFoundedLT_syn := InvImage.wf F wellFounded_lt }
  exact ⟨o, fun a b h => (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h) : F a < F b)⟩

theorem weighted_coprime_colon {n : ℕ} (f : Fin n → P) (w : σ → ℕ) (m : Fin n → σ →₀ ℕ)
    (hc : ∀ i, (f i).coeff (m i) ≠ 0)
    (hm : ∀ i, ∀ a ∈ (f i).support, a ≠ m i → Finsupp.weight w a < Finsupp.weight w (m i))
    (hd : ∀ i j, i ≠ j → Disjoint (m i).support (m j).support) : IsRegularSeq f := by
  classical
  obtain ⟨o, ho⟩ := exists_weight_order w
  have hn i : f i ≠ 0 := fun h => hc i (by simp [h])
  have he i : o.degree (f i) = m i := by
    by_contra h
    exact (not_lt_of_ge (o.le_degree (mem_support_iff.mpr (hc i))))
      (ho _ _ (hm i _ (o.degree_mem_support (hn i)) h))
  apply pairwise_coprime_colon o f hn
  intro i j hij x
  simp only [he]
  by_contra! h
  exact (Finset.disjoint_left.mp (hd i j hij)) (Finsupp.mem_support_iff.mpr h.1)
    (Finsupp.mem_support_iff.mpr h.2)

open W4_CoupledCluster.CCGlobalCIAndExcess
private abbrev Orders (d v : ℕ) := (Fin 4 ↪o Fin d) × (Fin 4 ↪o Fin v)
private abbrev Term := Fin 3 × Fin 3 × Bool
private def quadSet {n : ℕ} (e : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.univ.map e.toEmbedding, by simp⟩
private def quadPair {d v} (q : Orders d v) : QuadExc d v := (quadSet q.1, quadSet q.2)
private def factors {d v} (q : Orders d v) (t : Term) := quadFactors q.1 q.2 t.1 t.2.1 t.2.2
private def label {d v} (q : Orders d v) (t : Term) :=
  (excIndex (factors q t).1, excIndex (factors q t).2)
private def expPair {d v} (q : Orders d v) (t : Term) : DoubleExc d v →₀ ℕ :=
  Finsupp.single (factors q t).1 1 + Finsupp.single (factors q t).2 1
private def signTerm (t : Term) (K : Type*) [Field K] : K :=
  if decide (t.1 = 1) ^^ decide (t.2.1 = 1) then -1 else 1

open private quadSumBy threeSum_eq signed from Conjectures.CoupledCluster.CCGlobalCIAndExcess

private theorem quad_terms {d v} (q : Orders d v) :
    ccdQuad K d v (quadPair q) = ∑ t : Term, monomial (expPair q t) (signTerm t K) := by
  classical
  have order {n} (e : Fin 4 ↪o Fin n) : (quadSet e).val.orderEmbOfFin (quadSet e).property = e :=
    (Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm
  rw [ccdQuad_eq_quadSum]
  change quadSumOn ((quadSet q.1).val.orderEmbOfFin _) ((quadSet q.2).val.orderEmbOfFin _) _ = _
  rw [order, order]
  simp only [quadSumOn, quadSumBy, threeSum_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_bool]
  simp only [signed, expPair, factors, signTerm, X, monomial_mul_monomial, mul_one]
  by_cases h : (decide (a = 1) ^^ decide (b = 1)) = true
  · simp only [ite_eq_left h, map_neg, neg_add_rev]
  · simp only [ite_eq_right h]
    exact add_comm _ _

private theorem certified_colon {d v n : ℕ} (q : Fin n → Orders d v) (w : ℕ → ℤ)
    (l : Fin n → ℕ × ℕ) {gap : ℤ} (hc : WeightCertificate q w l gap)
    (hg : 0 < gap) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, Function.Injective (label (q i))) :
    IsRegularSeq (fun i => ccdQuad K d v (quadPair (q i))) := by
  classical
  have hex (i : Fin n) : ∃ t, label (q i) t = l i := by
    obtain ⟨a,b,c,h⟩ := hc.1 i
    exact ⟨(a,b,c),h⟩
  choose t ht using hex
  let W (x : DoubleExc d v) := (w (excIndex x)).toNat
  have weight (i : Fin n) (a : Term) :
      (Finsupp.weight W (expPair (q i) a) : ℤ) = w (label (q i) a).1 + w (label (q i) a).2 := by
    simp [expPair, map_add, Finsupp.weight_single, W, Int.toNat_of_nonneg (hw _), label]
  have ltW (i : Fin n) (a : Term) (ha : a ≠ t i) :
      Finsupp.weight W (expPair (q i) a) < Finsupp.weight W (expPair (q i) (t i)) := by
    have hn : label (q i) a ≠ l i := fun he => ha (hu i (he.trans (ht i).symm))
    have h := (hc.2.1 i a.1 a.2.1 a.2.2).resolve_left hn
    change gap ≤ w (l i).1 + w (l i).2 - (w (label (q i) a).1 + w (label (q i) a).2) at h
    zify
    rw [weight, weight, ht]
    omega
  apply weighted_coprime_colon _ W (fun i => expPair (q i) (t i))
  · intro i
    rw [quad_terms, coeff_sum, Finset.sum_eq_single (t i)]
    · simp only [coeff_monomial, ite_true, signTerm]
      split <;> simp
    · intro j _ hj
      exact (coeff_monomial _ _ _).trans (ite_eq_right (fun he => (ltW i j hj).ne (congrArg _ he)))
    · simp
  · intro i m hm hne
    rw [quad_terms] at hm
    by_contra! h
    apply (mem_support_iff.mp hm)
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right]
    intro he
    by_cases hj : j = t i
    · exact hne (he ▸ congrArg _ hj)
    · exact (not_lt_of_ge h) (he ▸ ltW i j hj)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have pick (k : Fin n) (h : x ∈ (expPair (q k) (t k)).support) :
        excIndex x = (l k).1 ∨ excIndex x = (l k).2 := by
      rw [← ht k]
      by_cases h₁ : (factors (q k) (t k)).1 = x
      · exact Or.inl (congrArg excIndex h₁.symm)
      by_cases h₂ : (factors (q k) (t k)).2 = x
      · exact Or.inr (congrArg excIndex h₂.symm)
      simp [expPair, Finsupp.mem_support_iff, h₁, h₂] at h
    have := pick i hx
    have := pick j hy
    obtain ⟨_,_,_,_⟩ := (hc.2.2.1 i j).resolve_left hij
    grind

private def orders48 (_ : Fin 1) : Orders 4 4 := (RelEmbedding.refl _, RelEmbedding.refl _)
private def orders49 (i : Fin 5) : Orders 4 5 := (RelEmbedding.refl _, Fin.succAboveOrderEmb (Fin.rev i))

def z48Quad (i : Fin 1) : QuadExc 4 4 := quadPair (orders48 i)
def z49Quad (i : Fin 5) : QuadExc 4 5 := quadPair (orders49 i)

theorem z48_colon (K : Type*) [Field K] : IsRegularSeq (fun i => ccdQuad K 4 4 (z48Quad i)) := by
  apply certified_colon orders48 z48Weight _ z48_weight_certificate (by decide)
  · intro n; unfold z48Weight; split <;> decide
  · decide +kernel

theorem z49_colon (K : Type*) [Field K] : IsRegularSeq (fun i => ccdQuad K 4 5 (z49Quad i)) := by
  apply certified_colon orders49 z49Weight _ z49_weight_certificate (by decide)
  · intro n; unfold z49Weight; split <;> decide
  · decide +kernel

theorem z48_regular (K : Type*) [Field K] :
    RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc 4 4) K)
      (List.ofFn fun i => ccdQuad K 4 4 (z48Quad i)) := by
  apply colon_to_regular _ (z48_colon K)
  intro i
  exact (ccdQuad_isHomogeneous_two K _ _ _).coeff_eq_zero (by decide)

theorem z49_regular (K : Type*) [Field K] :
    RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc 4 5) K)
      (List.ofFn fun i => ccdQuad K 4 5 (z49Quad i)) := by
  apply colon_to_regular _ (z49_colon K)
  intro i
  exact (ccdQuad_isHomogeneous_two K _ _ _).coeff_eq_zero (by decide)

private theorem polynomial_weak {A : Type*} [CommRing A] (fs : List A)
    (h : RingTheory.Sequence.IsWeaklyRegular A fs) :
    RingTheory.Sequence.IsWeaklyRegular (Polynomial A) (Polynomial.X :: fs.map Polynomial.C) := by
  constructor
  intro i hi
  cases i with
  | zero =>
    rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro p hp
    change Polynomial.X * p ∈ Ideal.ofList [] at hp
    rw [Ideal.ofList_nil, Ideal.mem_bot] at hp
    simpa only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot] using Polynomial.isRegular_X.left (hp.trans (mul_zero _).symm)
  | succ i =>
    have hi' : i < fs.length := by simpa using hi
    have hr := h.regular_mod_prev i hi'
    rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem] at hr ⊢
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.getElem_map, ← List.map_take,
      Ideal.ofList_cons]
    let J := Ideal.ofList ((fs.take i).map Polynomial.C)
    have he : Ideal.span {Polynomial.X} ⊔ J =
        (Ideal.ofList (fs.take i)).comap Polynomial.constantCoeff := by
      have hm : J.map Polynomial.constantCoeff = Ideal.ofList (fs.take i) := by
        rw [Ideal.map_ofList, List.map_map]
        change Ideal.ofList (((fs.take i).map (fun x => Polynomial.constantCoeff (Polynomial.C x)) )) = _
        simp [Polynomial.constantCoeff_apply]
      rw [← hm, Ideal.comap_map_of_surjective' (Polynomial.constantCoeff : Polynomial A →+* A)
        Polynomial.constantCoeff_surjective, Polynomial.ker_constantCoeff, sup_comm]
    rw [he]
    intro p hp
    apply hr
    simpa [Ideal.mem_comap, smul_eq_mul] using hp

private theorem option_C (p : MvPolynomial σ K) :
    optionEquivLeft K σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,optionEquivLeft_X_some]

theorem prepend_fresh_weak (fs : List (MvPolynomial σ K))
    (h : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) fs) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Option σ) K)
      (X none :: fs.map (rename some)) := by
  let e := optionEquivLeft K σ
  apply (e.toAddEquiv.isWeaklyRegular_congr (bs := Polynomial.X :: fs.map Polynomial.C) _).mpr
    (polynomial_weak _ h)
  apply List.Forall₂.cons
  · intro p
    simp [e,smul_eq_mul,optionEquivLeft_X_none]
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro p _ x
    simp [e,smul_eq_mul,option_C]

theorem prepend_fresh_regular (fs : List (MvPolynomial σ K))
    (h : RingTheory.Sequence.IsRegular (MvPolynomial σ K) fs) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Option σ) K)
      (X none :: fs.map (rename some)) := by
  refine ⟨prepend_fresh_weak fs h.toIsWeaklyRegular, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  let π := Polynomial.constantCoeff.comp (optionEquivLeft K σ).toRingHom
  have hmap : (Ideal.ofList (X none :: fs.map (rename some))).map π = Ideal.ofList fs := by
    rw [Ideal.map_ofList]
    simp [π, optionEquivLeft_X_none, List.map_map, Function.comp_def, option_C,
      Ideal.ofList_cons]
  intro ht
  rw [← ht, Ideal.map_top] at hmap
  exact h.top_ne_smul (by simpa [Ideal.smul_eq_mul] using hmap)

theorem z48_fresh_regular (K : Type*) [Field K] : RingTheory.Sequence.IsRegular (MvPolynomial (Option (DoubleExc 4 4)) K)
    (X none :: (List.ofFn fun i => ccdQuad K 4 4 (z48Quad i)).map (rename some)) :=
  prepend_fresh_regular _ (z48_regular K)

theorem z49_fresh_regular (K : Type*) [Field K] : RingTheory.Sequence.IsRegular (MvPolynomial (Option (DoubleExc 4 5)) K)
    (X none :: (List.ofFn fun i => ccdQuad K 4 5 (z49Quad i)).map (rename some)) :=
  prepend_fresh_regular _ (z49_regular K)

theorem z48Quad_bijective : Function.Bijective z48Quad :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by decide +kernel, by rw [card_quadExc, Fintype.card_fin]; decide⟩

theorem z49Quad_bijective : Function.Bijective z49Quad :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by decide +kernel, by rw [card_quadExc, Fintype.card_fin]; decide⟩

theorem quotient_nontrivial_of_regular {A : Type*} [CommRing A] {fs : List A}
    (h : RingTheory.Sequence.IsRegular A fs) : Nontrivial (A ⧸ Ideal.ofList fs) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using h.top_ne_smul.symm

end CoprimeLift

section ReesIdealPower
open RingTheory.Sequence
variable {R : Type*} [CommRing R]

private theorem colon_step {A : Type*} [CommRing A] (J : Ideal A) (t y : A)
    (ht : ∀ p, t*p ∈ J → p ∈ J)
    (hy : ∀ p, y*p ∈ Ideal.span {t} ⊔ J → p ∈ Ideal.span {t} ⊔ J) :
    ∀ p, t*p ∈ Ideal.span {y} ⊔ J → p ∈ Ideal.span {y} ⊔ J := by
  intro p hp
  obtain ⟨u,v,hv,he⟩ := Ideal.mem_span_singleton_sup.mp hp
  have hu : u ∈ Ideal.span {t} ⊔ J := by
    apply hy
    have he' : y*u = p*t + (-v) := by linear_combination he
    exact Ideal.mem_span_singleton_sup.mpr ⟨p, -v, J.neg_mem hv, he'.symm⟩
  obtain ⟨a,z,hz,ha⟩ := Ideal.mem_span_singleton_sup.mp hu
  have hz' : t*(p-a*y) ∈ J := by
    have h : t*(p-a*y) = z*y+v := by linear_combination -he - y*ha
    rw [h]
    exact J.add_mem (J.mul_mem_right _ hz) hv
  exact Ideal.mem_span_singleton_sup.mpr ⟨a, _, ht _ hz', by ring⟩

private theorem deform_regular (ys : List (Polynomial R))
    (h : IsWeaklyRegular R (ys.map Polynomial.constantCoeff)) :
    ∀ p, Polynomial.X*p ∈ Ideal.ofList ys → p ∈ Ideal.ofList ys := by
  induction ys using List.reverseRecOn with
  | nil =>
    intro p hp
    simp only [Ideal.ofList_nil, Ideal.mem_bot] at *
    exact Polynomial.isRegular_X.left (hp.trans (mul_zero _).symm)
  | append_singleton ys y ih =>
    let J := Ideal.ofList ys
    have he : Ideal.span {Polynomial.X} ⊔ J =
        (Ideal.ofList (ys.map Polynomial.constantCoeff)).comap Polynomial.constantCoeff := by
      rw [← Ideal.map_ofList, Ideal.comap_map_of_surjective' (Polynomial.constantCoeff : Polynomial R →+* R) Polynomial.constantCoeff_surjective,
        Polynomial.ker_constantCoeff, sup_comm]
    have hpre := ((isWeaklyRegular_append_iff R _ _).mp
      (by simpa only [List.map_append, List.map_singleton] using h)).1
    have hy := h.regular_mod_prev ys.length (by simp)
    have hget : ((ys ++ [y]).map Polynomial.constantCoeff)[ys.length] = Polynomial.constantCoeff y := by simp
    have htake : ((ys ++ [y]).map Polynomial.constantCoeff).take ys.length = ys.map Polynomial.constantCoeff := by simp
    rw [hget, htake, Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem] at hy
    rw [Ideal.ofList_append, Ideal.ofList_singleton, sup_comm]
    apply colon_step J _ y (ih hpre)
    intro p hp
    rw [he] at hp ⊢
    apply hy
    simpa only [Ideal.mem_comap, map_mul, smul_eq_mul] using hp

private theorem regular_C {σ : Type*} (fs : List R) (hf : IsWeaklyRegular R fs) :
    IsWeaklyRegular (MvPolynomial σ R) (fs.map (C : R →+* MvPolynomial σ R)) := by
  constructor
  intro i hi
  have hi' : i < fs.length := by simpa using hi
  have h := hf.regular_mod_prev i hi'
  rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem] at h ⊢
  rw [← List.map_take, ← Ideal.map_ofList]
  intro p hp
  apply mem_map_C_iff.mpr
  intro m
  apply h
  simpa [smul_eq_mul, coeff_C_mul] using (mem_map_C_iff.mp hp m)

private abbrev deform {s : ℕ} (f : Fin s → R) (i : Fin s) : Polynomial (MvPolynomial (Fin s) R) :=
  Polynomial.C (C (f i)) - Polynomial.X * Polynomial.C (X i)

private theorem degree_scale {A : Type*} [CommRing A] {s : ℕ}
    (φ : R →+* A) (t : A) (x : Fin s → A) {b : ℕ}
    (F : MvPolynomial (Fin s) R) (hF : F.IsHomogeneous b) :
    eval₂Hom φ (fun i => t * x i) F = t^b * eval₂Hom φ x F := by
  classical
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd := hF (mem_support_iff.mp hm)
  change Finsupp.weight (1 : Fin s → ℕ) m = b at hd
  rw [Finsupp.weight_eq_sum] at hd
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd
  simp only [coe_eval₂Hom, eval₂_monomial]
  rw [Finsupp.prod_pow m (fun i => t * x i), Finsupp.prod_pow m x]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- Matsumura 16.2, coefficient form, via the deformation fᵢ = t Xᵢ. -/
theorem matsumura_coeff {s : ℕ} (f : Fin s → R)
    (hf : IsWeaklyRegular R (List.ofFn f)) {b : ℕ}
    (F : MvPolynomial (Fin s) R) (hF : F.IsHomogeneous b)
    (hval : aeval f F ∈ Ideal.ofList (List.ofFn f) ^ (b+1)) :
    ∀ m, F.coeff m ∈ Ideal.ofList (List.ofFn f) := by
  classical
  let I := Ideal.ofList (List.ofFn f)
  let ys := List.ofFn (deform f)
  let J := Ideal.ofList ys
  let Q := Polynomial (MvPolynomial (Fin s) R) ⧸ J
  let : CommRing Q := Ideal.Quotient.commRing J
  let q : Polynomial (MvPolynomial (Fin s) R) →+* Q := Ideal.Quotient.mk J
  let a := q.comp Polynomial.C
  let c := a.comp C
  let t : Q := q Polynomial.X
  have hy : ys.map Polynomial.constantCoeff = (List.ofFn f).map (C : R →+* MvPolynomial (Fin s) R) := by
    simp [ys, List.map_ofFn, deform, Function.comp_def]
  have ht : IsSMulRegular (_ ⧸ J) (Polynomial.X : Polynomial (MvPolynomial (Fin s) R)) := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem J _).mpr
    apply deform_regular ys
    rw [hy]
    exact regular_C _ hf
  have hgen (i : Fin s) : c (f i) = t * a (X i) := by
    apply sub_eq_zero.mp
    change q _ - q _ * q _ = 0
    rw [← q.map_mul, ← q.map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hle : I.map c ≤ Ideal.span {t} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    change c (f i) ∈ Ideal.span {t}
    exact Ideal.mem_span_singleton.mpr ⟨_, hgen i⟩
  have he : c.comp (eval f) = eval₂Hom c (fun i => t * a (X i)) := by
    apply MvPolynomial.ringHom_ext <;> intro x
    · simp
    · simpa using hgen x
  have he' : eval₂Hom c (fun i => a (X i)) = a := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [c]
  have hval' : c (eval f F) ∈ Ideal.span {t} ^ (b+1) := by
    apply (Ideal.pow_right_mono hle (b+1))
    rw [← Ideal.map_pow c I (b+1)]
    exact Ideal.mem_map_of_mem c hval
  change (c.comp (eval f)) F ∈ _ at hval'
  rw [he, degree_scale c t (fun i => a (X i)) F hF, he', Ideal.span_singleton_pow t, Ideal.mem_span_singleton] at hval'
  obtain ⟨g,hg⟩ := hval'
  have hFg : a F = t*g := by
    apply ht.pow b
    change q (Polynomial.X ^ b) * a F = q (Polynomial.X ^ b) * (t*g)
    rw [map_pow]
    simpa [t, pow_succ, mul_assoc] using hg
  let L : Ideal (MvPolynomial (Fin s) R) := I.map C
  let π := (Ideal.Quotient.mk L).comp Polynomial.constantCoeff
  have hJ : J ≤ RingHom.ker π := by
    apply Ideal.span_le.mpr
    intro p hp
    change Ideal.Quotient.mk L (Polynomial.constantCoeff p) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm : Polynomial.constantCoeff p ∈ ys.map Polynomial.constantCoeff :=
      List.mem_map_of_mem hp
    rw [hy] at hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    rw [← he]
    exact Ideal.mem_map_of_mem C (Ideal.subset_span hx : x ∈ I)
  let ψ := Ideal.Quotient.lift J π hJ
  have hx : ψ t = 0 := by
    change Ideal.Quotient.mk L (Polynomial.constantCoeff Polynomial.X) = 0
    simp
  have h := congrArg ψ hFg
  rw [map_mul,hx,zero_mul] at h
  apply (mem_map_C_iff (I := I)).mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := L)).mp
  change Ideal.Quotient.mk L (Polynomial.constantCoeff (Polynomial.C F)) = 0 at h
  simpa using h

private theorem homogeneous_repr {s : ℕ} (f : Fin s → R) (b : ℕ) {x : R}
    (hx : x ∈ Ideal.ofList (List.ofFn f) ^ b) :
    ∃ F : MvPolynomial (Fin s) R, F.IsHomogeneous b ∧ aeval f F = x := by
  let M (n : ℕ) : Ideal R := (homogeneousSubmodule (Fin s) R n).map (aeval f).toLinearMap
  have h1 : Ideal.ofList (List.ofFn f) ≤ M 1 := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨X i, isHomogeneous_X R i, aeval_X _ _⟩
  suffices h : Ideal.ofList (List.ofFn f) ^ b ≤ M b from h hx
  clear hx x
  induction b with
  | zero => exact fun x _ => ⟨C x, isHomogeneous_C _ _, aeval_C _ _⟩
  | succ b ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨F,hF,rfl⟩ := ih hx
    obtain ⟨G,hG,rfl⟩ := h1 hy
    exact ⟨F*G, hF.mul hG, map_mul (aeval f) _ _⟩

private abbrev monValue {s : ℕ} (f : Fin s → R) (m : Fin s →₀ ℕ) := ∏ i, f i ^ m i

private theorem monValue_mem {s : ℕ} (f : Fin s → R) (m : Fin s →₀ ℕ) :
    monValue f m ∈ Ideal.ofList (List.ofFn f) ^ m.degree := by
  have h := Ideal.prod_mem_prod (s := Finset.univ) (fun i _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩) :
      f i ∈ Ideal.ofList (List.ofFn f)) (m i))
  simpa only [monValue, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum] using h

private theorem homogeneous_coeff_eval_mem {s : ℕ} (f : Fin s → R) (J : Ideal R) {b : ℕ}
    (F : MvPolynomial (Fin s) R) (hF : F.IsHomogeneous b) (hJ : ∀ m, F.coeff m ∈ J) :
    aeval f F ∈ J * Ideal.ofList (List.ofFn f) ^ b := by
  classical
  nth_rw 1 [F.as_sum]
  rw [map_sum]
  apply Ideal.sum_mem
  intro m hm
  rw [aeval_eq_eval, eval_monomial, Finsupp.prod_pow]
  have hd : m.degree = b := by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hF (mem_support_iff.mp hm)
  exact Ideal.mul_mem_mul (hJ m) (hd ▸ monValue_mem f m)

theorem colon_power {s : ℕ} (f : Fin s → R) (hf : IsWeaklyRegular R (List.ofFn f))
    (z : R) (hz : IsSMulRegular (R ⧸ Ideal.ofList (List.ofFn f)) z) (b : ℕ)
    (x : R) (hx : x*z ∈ Ideal.ofList (List.ofFn f) ^ b) :
    x ∈ Ideal.ofList (List.ofFn f) ^ b := by
  let I := Ideal.ofList (List.ofFn f)
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    obtain ⟨F,hF,rfl⟩ := homogeneous_repr f b (ih x (Ideal.pow_le_pow_right (by omega : b ≤ b+1) hx))
    have hcz := (isSMulRegular_quotient_iff_mem_of_smul_mem I z).mp hz
    have hFz := matsumura_coeff f hf (C z * F) (hF.C_mul z)
    have hzc : ∀ m, (C z * F).coeff m ∈ I := hFz (by simpa [mul_comm] using hx)
    rw [pow_succ']
    exact homogeneous_coeff_eval_mem f I F hF (fun m => hcz _ (by simpa [coeff_C_mul] using hzc m))

/-- The subideal of the Rees algebra with degree-n coefficient in the next ideal power. -/
def nextPowerIdeal (I : Ideal R) : Ideal (reesAlgebra I) where
  carrier := {p | ∀ n, p.val.coeff n ∈ I^(n+1)}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq n
    change (p.val+q.val).coeff n ∈ _
    rw [Polynomial.coeff_add]
    exact (I^(n+1)).add_mem (hp n) (hq n)
  smul_mem' := by
    intro p q hq n
    change (p.val * q.val).coeff n ∈ _
    rw [Polynomial.coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨i,j⟩ hij
    have e : i + j = n := by simpa using hij
    rw [← e, Nat.add_assoc, pow_add]
    exact Ideal.mul_mem_mul (p.prop i) (hq j)

/-- The coefficient of degree n in this quotient takes values in I^n / I^(n+1). -/
abbrev associatedGraded (I : Ideal R) := reesAlgebra I ⧸ nextPowerIdeal I

def reesEval {s : ℕ} (f : Fin s → R) :
    MvPolynomial (Fin s) R →ₐ[R] reesAlgebra (Ideal.ofList (List.ofFn f)) :=
  aeval fun i => ⟨Polynomial.monomial 1 (f i), reesAlgebra.monomial_mem.mpr (by
    rw [pow_one]; exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

private theorem reesEval_hom {s : ℕ} (f : Fin s → R) {b : ℕ}
    (F : MvPolynomial (Fin s) R) (hF : F.IsHomogeneous b) :
    (reesEval f F).val = Polynomial.monomial b (aeval f F) := by
  let I := Ideal.ofList (List.ofFn f)
  have he : (reesAlgebra I).val.toRingHom.comp (reesEval f).toRingHom =
      eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (f i)) := by
    apply MvPolynomial.ringHom_ext <;> intro x
    · simp [reesEval, I]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, reesEval, aeval_X, eval₂Hom_X', Subalgebra.val_apply]
      rw [mul_comm, Polynomial.C_mul_X_eq_monomial]
  have hc : eval₂Hom Polynomial.C (fun i => Polynomial.C (f i)) = Polynomial.C.comp (eval f) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  change ((reesAlgebra I).val.toRingHom.comp (reesEval f).toRingHom) F = _
  rw [he, degree_scale Polynomial.C Polynomial.X (fun i => Polynomial.C (f i)) _ hF, hc]
  rw [RingHom.comp_apply, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  rfl

private theorem reesEval_coeff {s : ℕ} (f : Fin s → R) (F : MvPolynomial (Fin s) R) (n : ℕ) :
    (reesEval f F).val.coeff n = aeval f (homogeneousComponent n F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial m r =>
    have h : (monomial m r : MvPolynomial (Fin s) R).IsHomogeneous m.degree :=
      isHomogeneous_monomial _ rfl
    rw [reesEval_hom _ _ h, homogeneousComponent_of_mem h, Polynomial.coeff_monomial]
    by_cases hn : m.degree = n
    · simp [hn]
    · simp [Ne.symm hn]
  | add p q hp hq => simpa only [map_add, Subalgebra.coe_add, Polynomial.coeff_add] using congrArg₂ (·+·) hp hq

private theorem reesEval_surjective {s : ℕ} (f : Fin s → R) : Function.Surjective (reesEval f) := by
  classical
  intro p
  have rep (n : ℕ) := homogeneous_repr f n (p.prop n)
  choose F hF he using rep
  refine ⟨∑ n ∈ p.val.support, F n, Subtype.ext ?_⟩
  rw [map_sum]
  change (reesAlgebra _).val (∑ n ∈ p.val.support, reesEval f (F n)) = p.val
  rw [map_sum]
  exact (Finset.sum_congr rfl fun n _ => (reesEval_hom f _ (hF n)).trans (congrArg _ (he n))).trans
    p.val.as_sum_support.symm

theorem nextPowerIdeal_eq_map {s : ℕ} (f : Fin s → R)
    (hr : IsWeaklyRegular R (List.ofFn f)) :
    nextPowerIdeal (Ideal.ofList (List.ofFn f)) =
      (Ideal.ofList (List.ofFn f)).map (algebraMap R (reesAlgebra (Ideal.ofList (List.ofFn f)))) := by
  let I := Ideal.ofList (List.ofFn f)
  let A := reesAlgebra I
  apply le_antisymm
  · intro p hp
    obtain ⟨F,rfl⟩ := reesEval_surjective f p
    have h (m : Fin s →₀ ℕ) : F.coeff m ∈ I := by
      have hm := hp m.degree
      rw [reesEval_coeff] at hm
      have hc := matsumura_coeff f hr _ (homogeneousComponent_isHomogeneous _ F) hm m
      simpa [coeff_homogeneousComponent] using hc
    have hm := Ideal.mem_map_of_mem (reesEval f).toRingHom (mem_map_C_iff.mpr h)
    rw [Ideal.map_map] at hm
    have hc : (reesEval f).toRingHom.comp C = algebraMap R A := by ext x; simp [reesEval]
    rwa [hc] at hm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx n
    change (Polynomial.C x).coeff n ∈ I^(n+1)
    by_cases hn : n = 0
    · simpa [hn] using hx
    · simp [Polynomial.coeff_C, hn]

def associatedGradedEquiv {s : ℕ} (f : Fin s → R)
    (hr : IsWeaklyRegular R (List.ofFn f)) :
    associatedGraded (Ideal.ofList (List.ofFn f)) ≃+*
      MvPolynomial (Fin s) (R ⧸ Ideal.ofList (List.ofFn f)) := by
  classical
  let I := Ideal.ofList (List.ofFn f)
  let g := (Ideal.Quotient.mk (nextPowerIdeal I)).comp (reesEval f).toRingHom
  let π : MvPolynomial (Fin s) R →+* MvPolynomial (Fin s) (R ⧸ I) := map (Ideal.Quotient.mk I)
  have he : RingHom.ker g = RingHom.ker π := by
    ext F
    change Ideal.Quotient.mk _ (reesEval f F) = 0 ↔ map (Ideal.Quotient.mk I) F = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.ext_iff]
    simp only [coeff_map]
    change _ ↔ ∀ m, Ideal.Quotient.mk I (F.coeff m) = 0
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h m
      have hm := h m.degree
      rw [reesEval_coeff] at hm
      simpa [coeff_homogeneousComponent] using
        matsumura_coeff f hr _ (homogeneousComponent_isHomogeneous _ F) hm m
    · intro h n
      change (reesEval f F).val.coeff n ∈ I^(n+1)
      rw [reesEval_coeff, pow_succ']
      apply homogeneous_coeff_eval_mem _ I _ (homogeneousComponent_isHomogeneous _ F)
      intro m
      rw [coeff_homogeneousComponent]
      split <;> simp_all
  exact (RingHom.quotientKerEquivOfSurjective (f := g)
    ((Ideal.Quotient.mk_surjective).comp (reesEval_surjective f))).symm |>.trans
      ((Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective (f := π)
        (map_surjective _ Ideal.Quotient.mk_surjective)))

theorem associatedGradedEquiv_reesEval {s : ℕ} (f : Fin s → R)
    (hr : IsWeaklyRegular R (List.ofFn f)) (F : MvPolynomial (Fin s) R) :
    associatedGradedEquiv f hr (Ideal.Quotient.mk _ (reesEval f F)) =
      map (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f))) F := by
  let g := (Ideal.Quotient.mk (nextPowerIdeal (Ideal.ofList (List.ofFn f)))).comp (reesEval f).toRingHom
  have hs : Function.Surjective g := Ideal.Quotient.mk_surjective.comp (reesEval_surjective f)
  unfold associatedGradedEquiv
  simp only [RingEquiv.trans_apply]
  rw [show Ideal.Quotient.mk _ (reesEval f F) = g F from rfl,
    RingHom.quotientKerEquivOfSurjective_symm_apply hs F]
  rfl

set_option backward.isDefEq.respectTransparency false in
instance residueAlgebra (I : Ideal R) : Algebra (R ⧸ I) (associatedGraded I) := by
  let φ : (R ⧸ I) →+* associatedGraded I := Ideal.Quotient.lift I (algebraMap R (associatedGraded I)) (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro n
    change (Polynomial.C x).coeff n ∈ I^(n+1)
    by_cases h : n = 0
    · simpa [h] using hx
    · simp [Polynomial.coeff_C, h])
  exact φ.toAlgebra' (fun x y => mul_comm (φ x) y)

set_option backward.isDefEq.respectTransparency false in
def associatedGradedAlgEquiv {s : ℕ} (f : Fin s → R)
    (hr : IsWeaklyRegular R (List.ofFn f)) :
    associatedGraded (Ideal.ofList (List.ofFn f)) ≃ₐ[R ⧸ Ideal.ofList (List.ofFn f)]
      MvPolynomial (Fin s) (R ⧸ Ideal.ofList (List.ofFn f)) :=
  AlgEquiv.ofRingEquiv (f := associatedGradedEquiv f hr) (by
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := associatedGradedEquiv_reesEval f hr (C r)
    simp only [reesEval, aeval_C, map_C] at h
    exact h)

theorem associatedGraded_free {s : ℕ} (f : Fin s → R)
    (hr : IsWeaklyRegular R (List.ofFn f)) :
    Module.Free (R ⧸ Ideal.ofList (List.ofFn f))
      (associatedGraded (Ideal.ofList (List.ofFn f))) :=
  Module.Free.of_equiv (associatedGradedAlgEquiv f hr).toLinearEquiv.symm

theorem associatedGraded_homogeneous {s : ℕ} (f : Fin s → R)
    (hr : IsWeaklyRegular R (List.ofFn f)) {b : ℕ} (p : R)
    (hp : p ∈ Ideal.ofList (List.ofFn f) ^ b) :
    ((associatedGradedAlgEquiv f hr) (Ideal.Quotient.mk _
      (⟨Polynomial.monomial b p, reesAlgebra.monomial_mem.mpr hp⟩ :
        reesAlgebra (Ideal.ofList (List.ofFn f))))).IsHomogeneous b := by
  obtain ⟨F,hF,rfl⟩ := homogeneous_repr f b hp
  have he : (⟨Polynomial.monomial b (aeval f F), reesAlgebra.monomial_mem.mpr hp⟩ :
      reesAlgebra (Ideal.ofList (List.ofFn f))) = reesEval f F :=
    Subtype.ext (reesEval_hom f F hF).symm
  change ((associatedGradedEquiv f hr) _).IsHomogeneous b
  rw [he, associatedGradedEquiv_reesEval]
  exact hF.map _

section Graded
set_option backward.isDefEq.respectTransparency false
variable {K σ : Type*} [Field K]

abbrev activeExponents {s : ℕ} (d : Fin s → ℕ) (b N : ℕ) :=
  {m : Fin s →₀ ℕ // m.degree = b ∧ Finsupp.weight d m ≤ N}

instance {s : ℕ} (d : Fin s → ℕ) (b N : ℕ) : Fintype (activeExponents d b N) :=
  (Set.Finite.subset (Finsupp.finite_of_degree_eq (σ := Fin s) b)
    (t := {m : Fin s →₀ ℕ | m.degree = b ∧ Finsupp.weight d m ≤ N})
    (fun _ h => h.1)).fintype

private theorem monValue_hom {s : ℕ} (f : Fin s → MvPolynomial σ K) (d : Fin s → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (m : Fin s →₀ ℕ) :
    (monValue f m).IsHomogeneous (Finsupp.weight d m) := by
  rw [Finsupp.weight_eq_sum]
  simpa only [smul_eq_mul, mul_comm] using
    IsHomogeneous.prod Finset.univ _ _ (fun i _ => (hf i).pow (m i))

set_option maxHeartbeats 800000 in
/-- Degree N of the associated graded piece of order b as a product of shifted quotients. -/
def idealPowerLayerEquiv {s : ℕ} (f : Fin s → MvPolynomial σ K)
    (d : Fin s → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hr : IsWeaklyRegular (MvPolynomial σ K) (List.ofFn f)) (b N : ℕ) :
    idealPowerLayer (Ideal.ofList (List.ofFn f)) b N ≃ₗ[K]
      ((i : activeExponents d b N) → QuotientPiece (Ideal.ofList (List.ofFn f))
        (N - Finsupp.weight d i.val)) := by
  classical
  let I := Ideal.ofList (List.ofFn f)
  let A := activeExponents d b N
  let M (i : A) := homogeneousSubmodule σ K (N - Finsupp.weight d i.val)
  let V := idealPiece (I^b) N
  let L (i : A) := idealPiece I (N - Finsupp.weight d i.val)
  let B (u : (i : A) → M i) := ∑ i, (u i).val * monValue f i.val
  have hb (i : A) : monValue f i.val ∈ I ^ b := by simpa only [i.prop.1] using monValue_mem f i.val
  have bh (u : (i : A) → M i) : (B u).IsHomogeneous N := by
    apply IsHomogeneous.sum
    intro i _
    simpa only [Nat.sub_add_cancel i.prop.2] using (u i).prop.mul (monValue_hom f d hf i.val)
  have bi (u : (i : A) → M i) : B u ∈ I^b :=
    Ideal.sum_mem _ (fun i _ => (I^b).mul_mem_left _ (hb i))
  let T : ((i : A) → M i) →ₗ[K] V :=
    { toFun := fun u => ⟨⟨B u, bh u⟩,bi u⟩
      map_add' := fun u v => by
        apply Subtype.ext; apply Subtype.ext
        simp [B, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply Subtype.ext; apply Subtype.ext
        simp [B, Pi.smul_apply, Finset.smul_sum] }
  have hsur : Function.Surjective T := by
    intro p
    obtain ⟨F,hF,he⟩ := homogeneous_repr f b p.prop
    let u (i : A) : M i := ⟨_, homogeneousComponent_mem _ (F.coeff i.val)⟩
    refine ⟨u, Subtype.ext (Subtype.ext ?_)⟩
    change B u = p.val.val
    change aeval f F = p.val.val at he
    rw [← homogeneousComponent_eq_self p.val.prop, ← he]
    nth_rw 1 [F.as_sum]
    simp only [map_sum, aeval_eq_eval, eval_monomial, Finsupp.prod_pow]
    symm
    let G (m : Fin s →₀ ℕ) := homogeneousComponent N (F.coeff m * monValue f m)
    have hom (m) (hm : m ∈ F.support) : m.degree = b := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hF (mem_support_iff.mp hm)
    have live (m) (hm : G m ≠ 0) : Finsupp.weight d m ≤ N := by
      by_contra! h
      exact hm (homogeneousComponent_mul_eq_zero_of_lt (monValue_hom f d hf m) h _)
    have val (i : A) : G i.val = (u i).val * monValue f i.val := by
      simpa only [Nat.sub_add_cancel i.prop.2] using
        homogeneousComponent_mul_homogeneous (monValue_hom f d hf i.val) (F.coeff i.val)
          (N - Finsupp.weight d i.val)
    change ∑ m ∈ F.support, G m = B u
    apply Finset.sum_bij_ne_zero (fun m hm h => (⟨m,hom m hm,live m h⟩ : A))
    · simp
    · intro _ _ _ _ _ _ h; exact congrArg Subtype.val h
    · intro i _ hi
      have hG : G i.val ≠ 0 := (val i).trans_ne hi
      have hs : i.val ∈ F.support := by
        by_contra h
        exact hG (by simp [G, notMem_support_iff.mp h])
      exact ⟨i.val,hs,hG,rfl⟩
    · intro m hm h; exact val ⟨m,hom _ hm,live _ h⟩
  let liftLayer : V →ₗ[K] idealPowerLayer I b N :=
    ((idealPiece (I^(b+1)) N).mkQ.comp V.subtype).codRestrict _ (fun p =>
      (mem_idealPowerLayer_mk I b N p.val).mpr p.prop)
  have hlift : Function.Surjective liftLayer := by
    rintro ⟨y,hy⟩
    obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective (idealPiece (I^(b+1)) N) y
    exact ⟨⟨p,(mem_idealPowerLayer_mk I b N p).mp hy⟩,rfl⟩
  let E := liftLayer.comp T
  have ker : LinearMap.ker E = Submodule.pi Set.univ L := by
    ext u
    rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.mem_pi]
    change (Submodule.Quotient.mk ((T u).val) = (0 : QuotientPiece (I^(b+1)) N)) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change B u ∈ I^(b+1) ↔ ∀ i ∈ Set.univ, (u i).val ∈ I
    constructor
    · intro hu i _
      let F : MvPolynomial (Fin s) (MvPolynomial σ K) := ∑ j : A, monomial j.val (u j).val
      have hF : F.IsHomogeneous b := IsHomogeneous.sum _ _ _ (fun j _ =>
        isHomogeneous_monomial _ j.prop.1)
      have he : aeval f F = B u := by simp [F,B,aeval_eq_eval,eval_monomial,Finsupp.prod_pow,monValue]
      have hc := matsumura_coeff f hr F hF (he.symm ▸ hu) i.val
      have hci : F.coeff i.val = (u i).val := by
        rw [show F = ∑ j : A, monomial j.val (u j).val from rfl, coeff_sum,
          Finset.sum_eq_single i]
        · simp [coeff_monomial]
        · intro j _ hj
          simp [coeff_monomial, Subtype.coe_inj, hj]
        · simp
      exact hci ▸ hc
    · intro hu
      rw [pow_succ']
      exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_mul (hu i trivial) (hb i))
  exact (E.quotKerEquivOfSurjective (hlift.comp hsur)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ ker ≪≫ₗ Submodule.quotientPi L

theorem idealPowerLayer_finrank [Finite σ] {s : ℕ} (f : Fin s → MvPolynomial σ K)
    (d : Fin s → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hr : IsWeaklyRegular (MvPolynomial σ K) (List.ofFn f)) (b N : ℕ) :
    Module.finrank K (idealPowerLayer (Ideal.ofList (List.ofFn f)) b N) =
      ∑ i : activeExponents d b N,
        hilbertFunction (Ideal.ofList (List.ofFn f)) (N - Finsupp.weight d i.val) := by
  let (i : activeExponents d b N) : Module.Free K (QuotientPiece (Ideal.ofList (List.ofFn f))
      (N - Finsupp.weight d i.val)) := Module.Free.of_divisionRing K _
  rw [(idealPowerLayerEquiv f d hf hr b N).finrank_eq, Module.finrank_pi_fintype]
  rfl

theorem hilbertFunction_power [Finite σ] {s : ℕ} (f : Fin s → MvPolynomial σ K)
    (d : Fin s → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hr : IsWeaklyRegular (MvPolynomial σ K) (List.ofFn f)) (b N : ℕ) :
    hilbertFunction (Ideal.ofList (List.ofFn f) ^ b) N =
      ∑ k ∈ Finset.range b, ∑ i : activeExponents d k N,
        hilbertFunction (Ideal.ofList (List.ofFn f)) (N - Finsupp.weight d i.val) := by
  rw [hilbertFunction_power_eq_sum_layers]
  exact Finset.sum_congr rfl fun k _ => idealPowerLayer_finrank f d hf hr k N

private theorem weight_mixed {r : ℕ} (m : Fin (r+1) →₀ ℕ) :
    Finsupp.weight (Fin.cons (α := fun _ => ℕ) 1 (fun _ : Fin r => 2)) m = mixedDegree m := by
  simp [Finsupp.weight_eq_sum, mixedDegree, Fin.sum_univ_succ, Finset.mul_sum, mul_comm]

theorem hilbertFunction_power_mixed [Finite σ] {r : ℕ} (f : Fin (r+1) → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous (Fin.cons (α := fun _ => ℕ) 1 (fun _ : Fin r => 2) i))
    (hr : IsWeaklyRegular (MvPolynomial σ K) (List.ofFn f)) (b N : ℕ) :
    hilbertFunction (Ideal.ofList (List.ofFn f) ^ b) N =
      mixedShiftSum (hilbertFunction (Ideal.ofList (List.ofFn f))) r b N := by
  classical
  let d := Fin.cons (α := fun _ => ℕ) 1 (fun _ : Fin r => 2)
  rw [hilbertFunction_power f d hf hr, Finset.sum_sigma', mixedShiftSum]
  let e (x : (k : ℕ) × activeExponents d k N) : Fin (r+1) → ℕ := x.2.val
  have hdeg (x : (k : ℕ) × activeExponents d k N) : mixedOrder (e x) = x.1 := by
    simpa only [mixedOrder, e, Finsupp.degree_eq_sum] using x.2.prop.1
  have hwt (x : (k : ℕ) × activeExponents d k N) : mixedDegree (e x) ≤ N :=
    weight_mixed x.2.val ▸ x.2.prop.2
  apply Finset.sum_bij_ne_zero (fun x _ _ => e x)
  · intro x hx _
    exact (mem_powerExponents _).mpr ((hdeg x).trans_lt (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1))
  · rintro ⟨k,⟨m,hm,_⟩⟩ _ _ ⟨l,⟨n,hn,_⟩⟩ _ _ he
    have h : m = n := Finsupp.ext fun i => congrFun he i
    subst n
    obtain rfl := hm.symm.trans hn
    rfl
  · intro α hα hne
    have hw : mixedDegree α ≤ N := by by_contra h; simp [h] at hne
    let m : Fin (r+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    have hm : (m : Fin (r+1) → ℕ) = α := Finsupp.equivFunOnFinite.apply_symm_apply α
    let x : (k : ℕ) × activeExponents d k N :=
      ⟨m.degree, m, rfl, by simpa [d, weight_mixed, hm] using hw⟩
    have he : e x = α := hm
    refine ⟨x, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩, ?_, he⟩
    · rw [← hdeg x, he]; exact (mem_powerExponents _).mp hα
    · rw [ite_eq_left hw] at hne
      simpa only [← he, e, ← weight_mixed] using hne
  · intro x _ _
    rw [ite_eq_left (hwt x), weight_mixed]

end Graded
end ReesIdealPower

section ShiftRecursion

private def shiftTotal (H : ℕ → ℚ) (r a b : ℕ) : ℚ :=
  ∑ α ∈ powerExponents r b, H (a + 2 * (b - mixedOrder α) + α 0)

private theorem mixedOrder_snoc {r : ℕ} (α : Fin (r + 1) → ℕ) (t : ℕ) :
    mixedOrder (Fin.snoc α t) = mixedOrder α + t := by
  unfold mixedOrder
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Partition by whether the last quadratic appears. -/
private theorem shiftTotal_split (H : ℕ → ℚ) (r a b : ℕ) :
    shiftTotal H (r + 1) a (b + 1) =
      shiftTotal H r a (b + 1) + shiftTotal H (r + 1) a b := by
  classical
  let j := Fin.last (r + 1)
  let up (α : Fin (r + 2) → ℕ) : Fin (r + 2) → ℕ :=
    Fin.snoc (Fin.init α) (α j + 1)
  have hlast (α) : up α j = α j + 1 := Fin.snoc_last ..
  have hzero (α) : up α 0 = α 0 := Fin.snoc_apply_zero ..
  have ho (α) : mixedOrder (up α) = mixedOrder α + 1 := by
    rw [show up α = Fin.snoc (Fin.init α) (α j + 1) from rfl, mixedOrder_snoc,
      ← add_assoc, ← mixedOrder_snoc, show Fin.snoc (Fin.init α) (α j) = α from Fin.snoc_init_self ..]
  unfold shiftTotal
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun α => α j = 0)]
  congr 1
  · symm
    apply Finset.sum_bij (fun α _ => Fin.snoc (α := fun _ : Fin (r+2) => ℕ) α 0)
    · intro α h
      simpa only [Finset.mem_filter, mem_powerExponents, mixedOrder_snoc, add_zero, j,
        Fin.snoc_last, and_true] using h
    · intro α _ β _ e
      exact (Fin.snoc_injective2 e).1
    · intro α h
      obtain ⟨h,he⟩ := Finset.mem_filter.mp h
      have he' : Fin.snoc (Fin.init α) 0 = α := by rw [← he]; exact Fin.snoc_init_self ..
      refine ⟨Fin.init α, ?_, he'⟩
      rw [← he', mem_powerExponents, mixedOrder_snoc, add_zero] at h
      exact (mem_powerExponents _).mpr h
    · intro α _
      simp only [mixedOrder_snoc, Fin.snoc_apply_zero, add_zero]
  · symm
    apply Finset.sum_bij (fun α _ => up α)
    · intro α h
      rw [Finset.mem_filter, mem_powerExponents, ho, hlast]
      rw [mem_powerExponents] at h
      omega
    · intro α _ β _ e
      have h₁ : Fin.init α = Fin.init β := by simpa only [up, Fin.init_snoc] using congrArg Fin.init e
      have h₂ : α j = β j := by simpa only [hlast, Nat.add_right_cancel_iff] using congrFun e j
      exact (Fin.snoc_init_self α).symm.trans ((congrArg₂ (Fin.snoc (α := fun _ => ℕ)) h₁ h₂).trans
        (Fin.snoc_init_self β))
    · intro α h
      obtain ⟨h,he⟩ := Finset.mem_filter.mp h
      let β : Fin (r + 2) → ℕ := Fin.snoc (Fin.init α) (α j - 1)
      have e : up β = α := by
        simp only [up, β, j, Fin.init_snoc, Fin.snoc_last, Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.mpr he), Fin.snoc_init_self]
      refine ⟨β, ?_, e⟩
      rw [← e, mem_powerExponents, ho] at h
      exact (mem_powerExponents _).mpr (Nat.lt_of_succ_lt_succ h)
    · intro α _
      rw [ho, hzero, Nat.add_sub_add_right]

private theorem shiftTotal_boundary (H : ℕ → ℚ) (r a b : ℕ) :
    ∑ α ∈ powerExponents (r + 1) (b + 1), H (a + 2 * (b - mixedOrder α) + α 0) =
      shiftTotal H (r + 1) a b +
        ∑ t ∈ Finset.range (b + 1), H (a + t) * ((b - t + r).choose r : ℚ) := by
  classical
  let U := powerExponents (r + 1) (b + 1)
  let V := U.filter (fun α => ¬ mixedOrder α < b)
  have hv (α) : α ∈ V ↔ mixedOrder α = b := by
    simp only [V, U, Finset.mem_filter, mem_powerExponents]
    omega
  have hu : U.filter (fun α => mixedOrder α < b) = powerExponents (r + 1) b := by
    ext α
    rw [Finset.mem_filter, mem_powerExponents, mem_powerExponents]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not U (fun α => mixedOrder α < b), hu]
  apply congrArg (_ + ·)
  have hmap : ∀ α ∈ V, α 0 ∈ Finset.range (b + 1) := by
    intro α h
    have e := (hv α).mp h
    rw [mixedOrder, Fin.sum_univ_succ] at e
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α => α 0) hmap]
  apply Finset.sum_congr rfl
  intro t ht
  let e := Sym.equivNatSumOfFintype (Fin (r+1)) (b-t)
  have hc : ((b - t + r).choose r : ℚ) = (Fintype.card (Sym (Fin (r+1)) (b-t)) : ℚ) := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, show r + 1 + (b-t) - 1 = b-t+r by omega,
      ← Nat.choose_symm (Nat.le_add_right (b-t) r), Nat.add_sub_cancel_left]
  rw [hc, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  symm
  apply Finset.sum_bij (fun u _ => Fin.cons t (e u).val)
  · intro u _
    rw [Finset.mem_filter, hv, mixedOrder, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, (e u).prop, and_true]
    have := Finset.mem_range.mp ht
    omega
  · intro u _ v _ he
    apply e.injective
    apply Subtype.ext
    funext i
    simpa only [Fin.cons_succ] using congrFun he i.succ
  · intro α h
    obtain ⟨h,ht⟩ := Finset.mem_filter.mp h
    rw [hv, mixedOrder, Fin.sum_univ_succ, ht] at h
    let v : {p : Fin (r+1) → ℕ // ∑ i, p i = b-t} :=
      ⟨fun i => α i.succ, by dsimp; omega⟩
    refine ⟨e.symm v, Finset.mem_univ _, ?_⟩
    rw [e.apply_symm_apply]
    funext i
    cases i using Fin.cases with
    | zero => exact ht.symm
    | succ i => simp [v]
  · intro u _
    simp only [mixedOrder, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, (e u).prop]
    have := Finset.mem_range.mp ht
    congr 1
    omega

private def quadraticCoeff (m r n : ℕ) : ℚ :=
  (PowerSeries.coeff n ((1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ r *
    (PowerSeries.invOneSubPow ℤ m).val) : ℤ)

private theorem quadraticCoeff_succ (m r n : ℕ) :
    quadraticCoeff m (r+1) (n+2) = quadraticCoeff m r (n+2) - quadraticCoeff m r n := by
  let A := (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ r * (PowerSeries.invOneSubPow ℤ m).val
  have e : (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (r+1) *
      (PowerSeries.invOneSubPow ℤ m).val = A - A * PowerSeries.X ^ 2 := by
    dsimp only [A]
    rw [pow_succ]
    ring
  unfold quadraticCoeff
  rw [e, map_sub, PowerSeries.coeff_mul_X_pow, Int.cast_sub]

private theorem shiftTotal_rec (m r a b : ℕ) :
    shiftTotal (quadraticCoeff m (r+1)) (r+1) a (b+1) =
      shiftTotal (quadraticCoeff m r) r a (b+1) -
        ∑ t ∈ Finset.range (b+1), quadraticCoeff m r (a+t) * ((b-t+r).choose r : ℚ) := by
  have h : shiftTotal (quadraticCoeff m (r+1)) (r+1) a (b+1) =
      shiftTotal (quadraticCoeff m r) (r+1) a (b+1) -
        ∑ α ∈ powerExponents (r+1) (b+1), quadraticCoeff m r (a + 2 * (b - mixedOrder α) + α 0) := by
    unfold shiftTotal
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro α hα
    have := (mem_powerExponents α).mp hα
    rw [show a + 2 * (b+1 - mixedOrder α) + α 0 =
      (a + 2 * (b - mixedOrder α) + α 0) + 2 by omega, quadraticCoeff_succ]
  rw [h, shiftTotal_split, shiftTotal_boundary]
  ring

private theorem shiftTotal_zero (m a b : ℕ) (hm : 1 ≤ m) :
    ((a + 2*b + m).choose m : ℚ) - shiftTotal (quadraticCoeff m 0) 0 a b =
      ((a + b + m).choose m : ℚ) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have ho (α : Fin (0+1) → ℕ) : mixedOrder α = α 0 := Fin.sum_univ_one α
  let G (t : ℕ) : ℚ := (a + b + t + (m + 1)).choose (m + 1)
  have h : shiftTotal (quadraticCoeff (m+1) 0) 0 a b =
      ∑ t ∈ Finset.range b, (G (t+1) - G t) := by
    unfold shiftTotal
    apply Finset.sum_bij (fun α _ => b - 1 - α 0)
    · intro α h
      simp only [mem_powerExponents, ho] at h
      rw [Finset.mem_range]
      omega
    · intro α h β h' he
      simp only [mem_powerExponents, ho] at h h'
      funext i
      rw [show i = 0 by omega]
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      exact ⟨fun _ => b - 1 - t, by simp only [mem_powerExponents, ho]; omega,
        by dsimp; omega⟩
    · intro α h
      simp only [mem_powerExponents, ho] at h
      let t := b - 1 - α 0
      have ht : a + 2 * (b - α 0) + α 0 = a + b + t + 1 := by dsimp [t]; omega
      simp only [ho, ht, quadraticCoeff, pow_zero, one_mul,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, Int.cast_natCast]
      change _ = G (t+1) - G t
      unfold G
      rw [show a + b + (t+1) + (m+1) = a + b + t + (m+1) + 1 by omega,
        Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right,
        show m + (a + b + t + 1) = a + b + t + (m+1) by omega]
  rw [h, Finset.sum_range_sub]
  dsimp [G]
  rw [show a + b + b = a + 2*b by omega, sub_sub_cancel]

end ShiftRecursion

section GraphPolynomial

local notation "Bivar" => MvPolynomial (Fin 2) ℚ

/-- Polynomial binomial coefficient with affine upper argument. -/
def binomialPolynomial (u : Bivar) (c : ℚ) (k : ℕ) : Bivar :=
  C (k.factorial : ℚ)⁻¹ * ∏ i ∈ Finset.range k, (u + C (c - i))

theorem binomialPolynomial_eval (x : Fin 2 → ℚ) (u : Bivar) (c : ℚ) (k n : ℕ)
    (he : eval x u + c = n) : eval x (binomialPolynomial u c k) = (n.choose k : ℚ) := by
  rw [binomialPolynomial, map_mul, eval_C, map_prod, Nat.cast_choose_eq_descPochhammer_div,
    descPochhammer_eval_eq_prod_range, div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_add, eval_C, ← add_sub_assoc, he]

private theorem affineProduct_top (u : Bivar) (hu : u.IsHomogeneous 1) (c : ℚ) (k : ℕ) :
    let P := ∏ i ∈ Finset.range k, (u + C (c - i))
    P.totalDegree ≤ k ∧ homogeneousComponent k P = u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_range_succ]
    constructor
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add ih.1
        ((totalDegree_add _ _).trans (max_le hu.totalDegree_le (by rw [totalDegree_C]; omega))))
    · rw [mul_add, map_add, homogeneousComponent_mul_homogeneous hu, ih.2,
        mul_comm _ (C _), homogeneousComponent_C_mul,
        homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le ih.1), mul_zero, add_zero, pow_succ]

theorem binomialPolynomial_top (u : Bivar) (hu : u.IsHomogeneous 1) (c : ℚ) (k : ℕ) :
    (binomialPolynomial u c k).totalDegree ≤ k ∧
    homogeneousComponent k (binomialPolynomial u c k) = C (k.factorial : ℚ)⁻¹ * u ^ k := by
  have h := affineProduct_top u hu c k
  unfold binomialPolynomial
  constructor
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h.1)
  · rw [homogeneousComponent_C_mul, h.2]

private theorem top_mul (p q : Bivar) (n k : ℕ) (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ k) :
    homogeneousComponent (n+k) (p*q) = homogeneousComponent n p * homogeneousComponent k q := by
  have hq' : ∑ i ∈ Finset.range (k+1), homogeneousComponent i q = q := by
    conv_rhs => rw [← sum_homogeneousComponent q]
    exact Eq.symm (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq))
      (fun i _ hi => homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at hi; omega)))
  conv_lhs => rw [← hq']
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single k]
  · exact homogeneousComponent_mul_homogeneous (homogeneousComponent_isHomogeneous k q) p n
  · intro i hi hne
    apply homogeneousComponent_eq_zero
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    have := (homogeneousComponent_isHomogeneous i q).totalDegree_le
    rw [Finset.mem_range] at hi
    omega
  · simp

/-- Contribution from adjoining the next quadric after r previous ones. -/
def graphHilbertIncrement (m r : ℕ) : Bivar :=
  ∑ j ∈ Finset.range (r+1), C (r.choose j : ℚ) *
    ∑ l ∈ Finset.range (m-r-1+1),
      binomialPolynomial (X 0) (((m-r-1 : ℕ) : ℚ) - j) (m-r-1-l) *
      binomialPolynomial (X 1) r (l + (r+1))

/-- Variables 0 and 1 represent the source and target degrees, respectively. -/
def graphHilbertPolynomial (m r : ℕ) : Bivar :=
  binomialPolynomial (X 0 + X 1) m m + ∑ i ∈ Finset.range r, graphHilbertIncrement m i

private theorem graphHilbertIncrement_bound (m r : ℕ) (hr : r < m) :
    (graphHilbertIncrement m r).totalDegree ≤ m := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro l hl
  rw [Finset.mem_range] at hl
  refine (totalDegree_mul _ _).trans (le_trans
    (Nat.add_le_add (binomialPolynomial_top _ (isHomogeneous_X ℚ 0) _ _).1
      (binomialPolynomial_top _ (isHomogeneous_X ℚ 1) _ _).1) ?_)
  omega

/-- All terms of degree m in the increment. -/
theorem graphHilbertIncrement_top (m r : ℕ) (hr : r < m) :
    homogeneousComponent m (graphHilbertIncrement m r) =
      C ((2 : ℚ)^r) * ∑ l ∈ Finset.range (m-r-1+1),
        (C ((m-r-1-l).factorial : ℚ)⁻¹ * X 0 ^ (m-r-1-l)) *
        (C ((l+(r+1)).factorial : ℚ)⁻¹ * X 1 ^ (l+(r+1))) := by
  have hs : (2 : ℚ)^r = ∑ j ∈ Finset.range (r+1), (r.choose j : ℚ) := by
    exact_mod_cast (Nat.sum_range_choose r).symm
  rw [graphHilbertIncrement, map_sum, hs, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [homogeneousComponent_C_mul, map_sum]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  have h₁ := binomialPolynomial_top _ (isHomogeneous_X ℚ (0 : Fin 2))
    (((m-r-1 : ℕ) : ℚ) - j) (m-r-1-l)
  have h₂ := binomialPolynomial_top _ (isHomogeneous_X ℚ (1 : Fin 2)) r (l+(r+1))
  have h := top_mul _ _ _ _ h₁.1 h₂.1
  rw [show m-r-1-l + (l+(r+1)) = m by omega, h₁.2, h₂.2] at h
  exact h

theorem graphHilbertPolynomial_top (m r : ℕ) (hr : r ≤ m) :
    homogeneousComponent m (graphHilbertPolynomial m r) =
      C (m.factorial : ℚ)⁻¹ * (X 0 + X 1)^m +
        ∑ i ∈ Finset.range r, C ((2 : ℚ)^i) * ∑ l ∈ Finset.range (m-i-1+1),
          (C ((m-i-1-l).factorial : ℚ)⁻¹ * X 0 ^ (m-i-1-l)) *
          (C ((l+(i+1)).factorial : ℚ)⁻¹ * X 1 ^ (l+(i+1))) := by
  rw [graphHilbertPolynomial, map_add, map_sum,
    (binomialPolynomial_top _ ((isHomogeneous_X ℚ 0).add (isHomogeneous_X ℚ 1)) _ _).2]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi =>
    graphHilbertIncrement_top m i (lt_of_lt_of_le (Finset.mem_range.mp hi) hr))

theorem graphHilbertPolynomial_totalDegree (m r : ℕ) (hr : r ≤ m) :
    (graphHilbertPolynomial m r).totalDegree = m := by
  apply le_antisymm
  · apply (totalDegree_add _ _).trans
    apply max_le
    · exact (binomialPolynomial_top _ ((isHomogeneous_X ℚ 0).add (isHomogeneous_X ℚ 1)) _ _).1
    · exact totalDegree_finsetSum_le fun i hi =>
        graphHilbertIncrement_bound m i (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)
  · by_contra! h
    have e := homogeneousComponent_eq_zero m _ h
    rw [graphHilbertPolynomial_top m r hr] at e
    have ev := congrArg (eval (![1,0] : Fin 2 → ℚ)) e
    simp [map_sum, Nat.factorial_ne_zero] at ev

end GraphPolynomial

section GraphEvaluation

private theorem quadraticCoeff_positive (m r a t : ℕ) (hr : r < m) (ha : r ≤ a) :
    quadraticCoeff m r (a+t) =
      ∑ j ∈ Finset.range (r+1), (r.choose j : ℚ) *
        (((a-j) + t + (m-r-1)).choose (m-r-1) : ℚ) := by
  rw [quadraticCoeff, quadratic_series_factor m r hr.le, positive_quadratic_series_coefficient _ _ _ hr,
    Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [ite_eq_left (by omega), show a+t-j = a-j+t by omega, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast]

private theorem graphHilbertIncrement_eval (m r a b : ℕ) (hr : r < m) (ha : r ≤ a) :
    eval ![(a : ℚ), (↑(b+1 : ℕ) : ℚ)] (graphHilbertIncrement m r) =
      ∑ t ∈ Finset.range (b+1), quadraticCoeff m r (a+t) * ((b-t+r).choose r : ℚ) := by
  simp_rw [quadraticCoeff_positive m r a _ hr ha, Finset.sum_mul]
  rw [Finset.sum_comm, graphHilbertIncrement, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ a := by rw [Finset.mem_range] at hj; omega
  simp only [map_mul, eval_C, map_sum, mul_assoc]
  rw [← Finset.mul_sum]
  apply congrArg (_ * ·)
  have h := binomial_convolution_vandermonde (a-j) b (m-r-1) (r+1) (by omega)
  simp only [show ∀ t, b-t+(r+1)-1 = b-t+r from fun t => by omega,
    Nat.add_sub_cancel_right] at h
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [Nat.cast_sum, Nat.cast_mul] at h'
  rw [h']
  apply Finset.sum_congr rfl
  intro l _
  rw [binomialPolynomial_eval _ _ _ _ (a-j+(m-r-1)),
    binomialPolynomial_eval _ _ _ _ (b+(r+1))]
  · simp only [eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [eval_X, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_sub hj']
    ring

private theorem graphHilbertIncrement_eval_zero (m r a : ℕ) :
    eval ![(a : ℚ), 0] (graphHilbertIncrement m r) = 0 := by
  rw [graphHilbertIncrement, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul, map_sum]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro l _
  rw [map_mul, binomialPolynomial_eval _ (X 1) _ _ r (by simp), Nat.choose_eq_zero_of_lt
    (by omega), Nat.cast_zero, mul_zero]

private theorem shiftTotal_eval (m r a b : ℕ) (hm : 1 ≤ m) (hr : r ≤ m) (ha : r ≤ a) :
    ((a + 2*b + m).choose m : ℚ) - shiftTotal (quadraticCoeff m r) r a b =
      eval ![(a : ℚ), (b : ℚ)] (graphHilbertPolynomial m r) := by
  induction r with
  | zero =>
    rw [shiftTotal_zero m a b hm, graphHilbertPolynomial, Finset.range_zero, Finset.sum_empty,
      add_zero, binomialPolynomial_eval _ _ _ _ (a+b+m) (by simp)]
  | succ r ih =>
    have h : graphHilbertPolynomial m (r+1) = graphHilbertPolynomial m r + graphHilbertIncrement m r := by
      rw [graphHilbertPolynomial, Finset.sum_range_succ, ← add_assoc]
      rfl
    rw [h, map_add, ← ih (by omega) (by omega)]
    cases b with
    | zero =>
      have h0 (s : ℕ) : powerExponents s 0 = ∅ := by ext; simp [mem_powerExponents]
      simp only [Nat.cast_zero, graphHilbertIncrement_eval_zero, add_zero, shiftTotal, h0,
        Finset.sum_empty]
    | succ b =>
      rw [shiftTotal_rec, graphHilbertIncrement_eval _ _ _ _ (by omega) (by omega)]
      ring

end GraphEvaluation

section LeadingCoefficients

/-- The exponent of the monomial with source degree m-k and target degree k. -/
def graphExponent (m k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m-k) + Finsupp.single 1 k

private theorem graphExponent_injective (m : ℕ) : Function.Injective (graphExponent m) := by
  intro k l h
  simpa [graphExponent] using DFunLike.congr_fun h (1 : Fin 2)

private theorem graphExponent_degree (m k : ℕ) (hk : k ≤ m) :
    (graphExponent m k).degree = m := by
  rw [graphExponent, map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

private theorem graphExponent_coeff (m k l : ℕ) (x y : ℚ) :
    ((C x * X 0 ^ (m-l)) * (C y * X 1 ^ l) : MvPolynomial (Fin 2) ℚ).coeff (graphExponent m k) =
      if l = k then x * y else 0 := by
  rw [show (C x * X 0 ^ (m-l)) * (C y * X 1 ^ l) =
    (C (x*y) * (X 0 ^ (m-l) * X 1 ^ l) : MvPolynomial (Fin 2) ℚ) by rw [map_mul]; ring,
    coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial]
  change x * y * (if graphExponent m l = graphExponent m k then _ else _) = _
  simp only [(graphExponent_injective m).eq_iff, mul_ite, mul_one, mul_zero]

private theorem graphHilbertIncrement_coeff (m r k : ℕ) (hr : r < m) (hk : k ≤ m) :
    (graphHilbertIncrement m r).coeff (graphExponent m k) =
      if r < k then (2 : ℚ)^r * (((m-k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹) else 0 := by
  have h := coeff_homogeneousComponent m (graphHilbertIncrement m r) (graphExponent m k)
  rw [graphExponent_degree m k hk, ite_eq_left rfl, graphHilbertIncrement_top m r hr,
    coeff_C_mul, coeff_sum] at h
  rw [← h]
  simp_rw [show ∀ l, m-r-1-l = m-(l+(r+1)) from fun l => by omega, graphExponent_coeff]
  by_cases hlt : r < k
  · rw [ite_eq_left hlt, Finset.sum_eq_single (k-(r+1))]
    · rw [Nat.sub_add_cancel hlt, ite_eq_left rfl]
    · intro l _ hl
      exact ite_eq_right (by omega)
    · intro h
      simp only [Finset.mem_range] at h
      omega
  · rw [ite_eq_right hlt]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro l _
    exact ite_eq_right (by omega)

private theorem graphHilbertPolynomial_coeff_zero (m k : ℕ) (hk : k ≤ m) :
    (graphHilbertPolynomial m 0).coeff (graphExponent m k) =
      ((m-k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹ := by
  have h := coeff_homogeneousComponent m (graphHilbertPolynomial m 0) (graphExponent m k)
  rw [graphExponent_degree m k hk, ite_eq_left rfl, graphHilbertPolynomial_top m 0 (Nat.zero_le _),
    Finset.range_zero, Finset.sum_empty, add_zero, coeff_C_mul, add_comm (X 0), add_pow,
    coeff_sum] at h
  have term (l : ℕ) :
      (X 1 ^ l * X 0 ^ (m-l) * (m.choose l : MvPolynomial (Fin 2) ℚ)).coeff (graphExponent m k) =
        if l = k then (m.choose l : ℚ) else 0 := by
    have ht := graphExponent_coeff m k l (m.choose l) 1
    rw [map_one, one_mul, map_natCast, mul_assoc, mul_comm (X 0 ^ (m-l)), mul_comm (↑(m.choose l) : MvPolynomial (Fin 2) ℚ),
      mul_one] at ht
    exact ht
  rw [← h]
  simp_rw [term]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, Nat.cast_choose ℚ hk]
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hm, one_mul, mul_inv_rev]
  · intro l _ hl
    exact ite_eq_right hl
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

/-- Coefficient of the monomial of bidegree (m-k, k) in the stable polynomial. -/
theorem graphHilbertPolynomial_coeff (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ m) :
    (graphHilbertPolynomial m r).coeff (graphExponent m k) =
      (2 : ℚ) ^ min k r * (((m-k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹) := by
  induction r with
  | zero =>
    rw [Nat.min_zero, pow_zero, one_mul, graphHilbertPolynomial_coeff_zero m k hk]
  | succ r ih =>
    have h : graphHilbertPolynomial m (r+1) = graphHilbertPolynomial m r + graphHilbertIncrement m r := by
      simp only [graphHilbertPolynomial, Finset.sum_range_succ, add_assoc]
    rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih (by omega),
      graphHilbertIncrement_coeff m r k hr hk]
    by_cases hlt : r < k
    · rw [ite_eq_left hlt, min_eq_right hlt.le, min_eq_right (show r+1 ≤ k from hlt), pow_succ]
      ring
    · rw [ite_eq_right hlt, min_eq_left (by omega : k ≤ r), min_eq_left (by omega : k ≤ r+1), add_zero]

end LeadingCoefficients

section PowerFormula

variable {K σ : Type*} [Field K]

/-- Reindex the fresh variable by zero and the remaining variables by successors. -/
theorem prepend_zero_regular {m r : ℕ} (e : σ ≃ Fin m)
    (q : Fin r → MvPolynomial σ K)
    (h : RingTheory.Sequence.IsRegular (MvPolynomial σ K) (List.ofFn q)) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m+1)) K)
      (X 0 :: List.ofFn fun i => rename (Fin.succ ∘ e) (q i)) := by
  let E := (Equiv.optionCongr e).trans (finSuccEquiv m).symm
  have he : E ∘ some = Fin.succ ∘ e := by
    funext i
    simp [E]
  apply ((renameEquiv K E).toAddEquiv.isRegular_congr _).mp (prepend_fresh_regular _ h)
  apply List.Forall₂.cons
  · intro p
    simp [smul_eq_mul, E]
  · rw [← show (List.ofFn q).map (rename (Fin.succ ∘ e)) =
        List.ofFn (fun i => rename (Fin.succ ∘ e) (q i)) by simp only [List.map_ofFn, Function.comp_def],
      List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro p _ x
    change rename E (rename some p * x) = rename (Fin.succ ∘ e) p * rename E x
    simp only [map_mul, rename_rename, he]

/-- Every exponent of order b is included. Terms of weight greater than N vanish. -/
theorem idealPowerLayer_finrank_guarded [Finite σ] {s : ℕ} (f : Fin s → MvPolynomial σ K)
    (d : Fin s → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hr : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) (List.ofFn f)) (b N : ℕ) :
    Module.finrank K (idealPowerLayer (Ideal.ofList (List.ofFn f)) b N) =
      ∑ m ∈ (Finsupp.finite_of_degree_eq (σ := Fin s) b).toFinset,
        if Finsupp.weight d m ≤ N then
          hilbertFunction (Ideal.ofList (List.ofFn f)) (N - Finsupp.weight d m)
        else 0 := by
  classical
  rw [idealPowerLayer_finrank f d hf hr, ← Finset.sum_filter]
  apply Finset.sum_bij (fun (i : activeExponents d b N) _ => i.val)
  · intro i _
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact i.prop
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro m hm
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hm
    exact ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

variable {m r : ℕ} (q : Fin r → MvPolynomial (Fin (m+1)) K)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m+1)) K) (X 0 :: List.ofFn q))

include hq hreg in
theorem linearQuadraticIdeal_power_hilbertFunction (b N : ℕ) :
    hilbertFunction (linearQuadraticIdeal q ^ b) N =
      mixedShiftSum (hilbertFunction (linearQuadraticIdeal q)) r b N := by
  let f : Fin (r+1) → MvPolynomial (Fin (m+1)) K := Fin.cons (X 0) q
  have he : List.ofFn f = X 0 :: List.ofFn q := by
    rw [List.ofFn_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
  have hf : ∀ i, (f i).IsHomogeneous (Fin.cons (α := fun _ => ℕ) 1 (fun _ : Fin r => 2) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact isHomogeneous_X K 0
    | succ i => simpa only [f, Fin.cons_succ] using hq i
  have h := hilbertFunction_power_mixed f hf (he.symm ▸ hreg.toIsWeaklyRegular) b N
  rw [he] at h
  exact h

include hq hreg in
theorem linearQuadraticIdeal_power_finrank (a b : ℕ) :
    Module.finrank K (idealPiece (linearQuadraticIdeal q ^ b) (a + 2*b)) =
      (a + 2*b + m).choose m -
        mixedShiftSum (hilbertFunction (linearQuadraticIdeal q)) r b (a + 2*b) := by
  rw [idealPowerPiece_finrank, linearQuadraticIdeal_power_hilbertFunction q hq hreg]

include hq hreg in
theorem linearQuadraticIdeal_power_polynomial (a b : ℕ) (hm : 1 ≤ m) (hr : r ≤ m) (ha : r ≤ a) :
    (Module.finrank K (idealPiece (linearQuadraticIdeal q ^ b) (a + 2*b)) : ℚ) =
      eval ![(a : ℚ), (b : ℚ)] (graphHilbertPolynomial m r) := by
  have hH (n : ℕ) : (hilbertFunction (linearQuadraticIdeal q) n : ℚ) = quadraticCoeff m r n := by
    have hs := congrArg (PowerSeries.coeff n)
      (linear_quadratic_hilbertSeries m r (linearQuadraticData q)
        (linearQuadraticData_homogeneous q hq)
        (by simpa only [linearQuadraticData_fst] using hreg) (linearQuadraticData_snd q))
    simpa only [linearQuadraticData_fst, linearQuadraticIdeal, hilbertSeries, PowerSeries.coeff_mk,
      Int.cast_natCast, quadraticCoeff] using congrArg (Int.cast : ℤ → ℚ) hs
  have h := idealPiece_add_quotientPiece (linearQuadraticIdeal q ^ b) (a + 2*b)
  rw [finrank_homogeneousPiece_fin, linearQuadraticIdeal_power_hilbertFunction q hq hreg] at h
  rw [linearQuadraticIdeal_power_finrank q hq hreg, Nat.cast_sub (Nat.le.intro h),
    mixedShiftSum_at_target, Nat.cast_sum, ← shiftTotal_eval m r a b hm hr ha]
  simp only [shiftTotal, hH]

end PowerFormula

end

end W4_CoupledCluster.CCRegularHilbert
