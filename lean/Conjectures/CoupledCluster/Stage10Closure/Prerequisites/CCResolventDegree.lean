import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix Polynomial
open Matrix

namespace W4_CoupledCluster.CCResolventDegree

noncomputable section

def ccdVars (d v : ℕ) := d.choose 2 * v.choose 2
def ccdQuads (d v : ℕ) := d.choose 4 * v.choose 4
def ccdHextuples (d v : ℕ) := d.choose 6 * v.choose 6
def holeFixedVars (d v : ℕ) := (d - 1) * v.choose 2

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Quad4 (n : ℕ) := {q : Finset (Fin n) // q.card = 4}
abbrev DoubleExc (d v : ℕ) := Pair d × Pair v
abbrev QuadExc (d v : ℕ) := Quad4 d × Quad4 v

private def mkPair {n : ℕ} (a b : Fin n) (h : a < b := by decide) : Pair n := ⟨(a,b),h⟩
private def pairMap {m n : ℕ} (B : Fin m ↪o Fin n) (p : Pair m) : Pair n :=
  ⟨(B p.val.1, B p.val.2), B.strictMono p.property⟩

private def pairFinset {n : ℕ} (p : Pair n) : Finset (Fin n) := {p.val.1, p.val.2}

private theorem pairCard {n : ℕ} (p : Pair n) : (pairFinset p).card = 2 := by
  simp [pairFinset, p.property.ne]

private def quadEmb {n : ℕ} (q : Quad4 n) := q.val.orderEmbOfFin q.property

theorem card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  let f (p : Pair n) : {s : Finset (Fin n) // s.card = 2} := ⟨pairFinset p, pairCard p⟩
  have hf (s : {s : Finset (Fin n) // s.card = 2}) :
      ∃! p, f p = s := by
    let e := s.val.orderEmbOfFin s.property
    let p : Pair n := ⟨(e 0, e 1), e.strictMono (by decide : (0:Fin 2) < 1)⟩
    have hp : f p = s := by
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        change x ∈ {e 0, e 1} at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem _ _ _
      · simp [f, pairCard, s.property]
    refine ⟨p, hp, ?_⟩
    rintro ⟨⟨a,b⟩, hab⟩ h
    have hp' := congrArg Subtype.val (h.trans hp.symm)
    change ({a,b} : Finset _) = {e 0,e 1} at hp'
    have h₀ : a ∈ ({e 0,e 1} : Finset _) := hp' ▸ Finset.mem_insert_self _ _
    have h₁ : b ∈ ({e 0,e 1} : Finset _) := hp' ▸ (by simp : b ∈ ({a,b} : Finset _))
    have he := p.property
    change e 0 < e 1 at he
    change a < b at hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₀ h₁
    apply Subtype.ext
    change (a,b) = (e 0,e 1)
    grind
  have hbij := (Function.bijective_iff_existsUnique f).mpr hf
  simpa [Fintype.card_finset_len] using Fintype.card_congr (Equiv.ofBijective f hbij)

theorem card_quad4 (n : ℕ) : Fintype.card (Quad4 n) = n.choose 4 := by
  simp [Quad4, Fintype.card_finset_len]

theorem card_doubleExc (d v : ℕ) : Fintype.card (DoubleExc d v) = ccdVars d v := by
  rw [Fintype.card_prod, card_pair, card_pair, ccdVars]

theorem card_quadExc (d v : ℕ) : Fintype.card (QuadExc d v) = ccdQuads d v := by
  rw [Fintype.card_prod, card_quad4, card_quad4, ccdQuads]

/-- The three unordered bisections of an increasing quadruple. -/
private def firstPair : Fin 3 → Pair 4 := ![mkPair 0 1, mkPair 0 2, mkPair 0 3]
private def secondPair : Fin 3 → Pair 4 := ![mkPair 2 3, mkPair 1 3, mkPair 1 2]

private def signed {S : Type*} [Neg S] (b : Bool) (x : S) := if b then -x else x

private def quadraticTerm {S : Type*} [CommRing S] {d v : ℕ} (x : DoubleExc d v → S)
    (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) (a b : Fin 3) :=
  let h := pairMap H (firstPair a)
  let h' := pairMap H (secondPair a)
  let p := pairMap V (firstPair b)
  let p' := pairMap V (secondPair b)
  signed (decide (a = 1) ^^ decide (b = 1))
    (x (h,p) * x (h',p') + x (h,p') * x (h',p))

def ccdQuad (R : Type*) [CommRing R] (d v : ℕ) (α : QuadExc d v) :
    MvPolynomial (DoubleExc d v) R :=
  ∑ a, ∑ b, quadraticTerm MvPolynomial.X (quadEmb α.1) (quadEmb α.2) a b

theorem ccdQuad_isHomogeneous_two (R : Type*) [CommRing R] (d v : ℕ) (α : QuadExc d v) :
    (ccdQuad R d v α).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  unfold quadraticTerm signed
  dsimp only
  have prodH (i j : DoubleExc d v) : ((MvPolynomial.X i : MvPolynomial _ R) * MvPolynomial.X j).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R j)
  split <;> solve_by_elim [MvPolynomial.IsHomogeneous.neg, MvPolynomial.IsHomogeneous.add]

theorem ccdQuad_eval_holeFixed_eq_zero {R : Type*} [CommRing R] {d v : ℕ}
    (h₀ : Fin d) (t : DoubleExc d v → R)
    (ht : ∀ e : DoubleExc d v, e.1.val.1 ≠ h₀ → e.1.val.2 ≠ h₀ → t e = 0)
    (α : QuadExc d v) : MvPolynomial.eval t (ccdQuad R d v α) = 0 := by
  classical
  simp only [ccdQuad, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  let H := quadEmb α.1
  have disj : ((pairMap H (firstPair a)).val.1 ≠ h₀ ∧
      (pairMap H (firstPair a)).val.2 ≠ h₀) ∨
      ((pairMap H (secondPair a)).val.1 ≠ h₀ ∧ (pairMap H (secondPair a)).val.2 ≠ h₀) := by
    have h (i j : Fin 4) (hi : i ≠ j) : H i ≠ H j := H.injective.ne hi
    fin_cases a <;> simp [pairMap, firstPair, secondPair, mkPair] <;> grind
  rcases disj with hd | hd
  case inl =>
    have hz (p : Pair v) : t (pairMap H (firstPair a),p) = 0 := ht _ hd.1 hd.2
    unfold quadraticTerm signed
    dsimp only
    split <;> simp [← show H = quadEmb α.1 from rfl, hz]
  case inr =>
    have hz (p : Pair v) : t (pairMap H (secondPair a),p) = 0 := ht _ hd.1 hd.2
    unfold quadraticTerm signed
    dsimp only
    split <;> simp [← show H = quadEmb α.1 from rfl, hz]

/-- The linear subspace supported on hole pairs containing hole zero has three
free hole coordinates per virtual pair, and every CCD quadric vanishes there. -/
theorem d4_holeFixed_subspace (K : Type*) [Field K] (v : ℕ) :
    ∃ L : Submodule K (DoubleExc 4 v → K), Module.finrank K L = holeFixedVars 4 v ∧
      ∀ t ∈ L, ∀ α, MvPolynomial.eval t (ccdQuad K 4 v α) = 0 := by
  let insert : (Fin 3 × Pair v → K) →ₗ[K] (DoubleExc 4 v → K) :=
    { toFun := fun c e => if e.1.val.1 = 0 then
        c (e.1.val.2.pred (lt_of_le_of_lt (Fin.zero_le _) e.1.property).ne', e.2) else 0
      map_add' := by intros; funext e; by_cases h : e.1.val.1 = 0 <;> simp [h]
      map_smul' := by intros; funext e; by_cases h : e.1.val.1 = 0 <;> simp [h] }
  have hi : Function.Injective insert := by
    intro c c' h
    funext ⟨j,p⟩
    have he := congrFun h (mkPair 0 j.succ (Fin.succ_pos j), p)
    simpa [insert, mkPair] using he
  refine ⟨insert.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, card_pair]
    rfl
  · rintro _ ⟨c,rfl⟩ α
    exact ccdQuad_eval_holeFixed_eq_zero 0 _ (fun e h _ => by simp [insert, h]) α

section Regular
open MvPolynomial
variable {σ K : Type*} [CommRing K] {r : ℕ}

/-- Successive multiplication is injective modulo the preceding quadrics. The usual
regular-sequence condition also requires the final quotient to be nonzero. Failure
of this injectivity condition alone is therefore a stronger obstruction. -/
def IsRegularSeq (q : Fin r → MvPolynomial σ K) : Prop :=
  ∀ (i : Fin r) (p : MvPolynomial σ K),
    p * q i ∈ Ideal.span (Set.range fun j : {j : Fin r // j < i} => q j.val) →
    p ∈ Ideal.span (Set.range fun j : {j : Fin r // j < i} => q j.val)

private theorem low_coeff {p q : MvPolynomial σ K} (hq : q.IsHomogeneous 2)
    {d : σ →₀ ℕ} (hd : d.degree = 1) : (p*q).coeff d = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  have h := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hz)
  rw [map_add, hd] at h
  rw [hq.coeff_eq_zero (by omega : z.2.degree ≠ 2), mul_zero]

theorem no_linear_syzygy_of_regularSeq_quadrics (q L : Fin r → MvPolynomial σ K)
    (hq : ∀ i, (q i).IsHomogeneous 2) (hL : ∀ i, (L i).IsHomogeneous 1)
    (hr : IsRegularSeq q) (hs : ∑ i, L i * q i = 0) : ∀ i, L i = 0 := by
  classical
  by_contra! H
  obtain ⟨j,hj⟩ := H
  let s := Finset.univ.filter fun i => L i ≠ 0
  have hn : s.Nonempty := ⟨j, by simpa [s] using hj⟩
  let i := s.max' hn
  have hi : L i ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hn)).2
  let I := Ideal.span (Set.range fun a : {a : Fin r // a < i} => q a.val)
  have hsum : ∑ a ∈ Finset.univ.erase i, L a * q a ∈ I := by
    apply Ideal.sum_mem
    intro a ha
    by_cases h : L a = 0
    · simp [h]
    have hm : a ≤ i := s.le_max' a (by simp [s, h])
    have ha' : a < i := lt_of_le_of_ne hm (Finset.ne_of_mem_erase ha)
    exact I.mul_mem_left _ (Ideal.subset_span ⟨⟨a,ha'⟩,rfl⟩)
  have hiq : L i * q i ∈ I := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hs
    rw [eq_neg_of_add_eq_zero_right hs]
    exact I.neg_mem hsum
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hr i _ hiq)
  apply hi
  ext d
  by_cases hd : d.degree = 1
  · rw [← hc, coeff_sum]
    change _ = 0
    exact Finset.sum_eq_zero fun a _ => low_coeff (hq a.val) hd
  · simp [(hL i).coeff_eq_zero hd]

end Regular


/-- The increasing parametrization obtained by deleting the two entries of a pair. -/
private def complementEmb (p : Pair 6) : Fin 4 ↪o Fin 6 :=
  let j : Fin 5 := ⟨p.val.2.val - 1, by have := p.val.2.isLt; omega⟩
  (Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb p.val.1)

private def quadOfEmb {n : ℕ} (f : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.univ.map f.toEmbedding, by simp⟩

private theorem quadEmb_ofEmb {n : ℕ} (f : Fin 4 ↪o Fin n) :
    quadEmb (quadOfEmb f) = f :=
  (Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm

private def orderedEdge (ξ h : Fin 5) (hne : h ≠ ξ) : Pair 5 :=
  if hlt : ξ < h then mkPair ξ h hlt else mkPair h ξ (lt_of_le_of_ne (le_of_not_gt hlt) hne)

private def holeParity (ξ h : Fin 5) := decide (h < ξ) ^^ (h.val % 2 == 1)
private def particleParity (p : Pair 6) := (p.val.1.val + p.val.2.val - 1) % 2 == 1

private def syzIndex {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v)
    (z : Fin 4 × Pair 6) : QuadExc d v :=
  (quadOfEmb ((Fin.succAboveOrderEmb (ξ.succAbove z.1)).trans S5),
    quadOfEmb ((complementEmb z.2).trans B))

private def coeffTerm (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (z : Fin 4 × Pair 6) : MvPolynomial (DoubleExc d v) R :=
  let h := ξ.succAbove z.1
  signed (holeParity ξ h ^^ particleParity z.2)
    (MvPolynomial.X (pairMap S5 (orderedEdge ξ h (ξ.succAbove_ne _)), pairMap B z.2))

/-- Signed contraction on the selected five holes and six virtuals, extended by zero. -/
def syzCoeffGen (R : Type*) [CommRing R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) (α : QuadExc d v) : MvPolynomial (DoubleExc d v) R :=
  ∑ z : Fin 4 × Pair 6, if syzIndex S5 ξ B z = α then coeffTerm R S5 ξ B z else 0

/-- The contraction using all five hole indices. -/
def syzCoeff (R : Type*) [CommRing R] (v : ℕ) (ξ : Fin 5) (B : Fin 6 ↪o Fin v) :=
  syzCoeffGen R 5 v (RelEmbedding.refl _) ξ B

private theorem quadOfEmb_cancel {m n : ℕ} (S : Fin m ↪o Fin n) {a b : Fin 4 ↪o Fin m}
    (h : quadOfEmb (a.trans S) = quadOfEmb (b.trans S)) : quadOfEmb a = quadOfEmb b := by
  apply Subtype.ext
  apply Finset.map_injective S.toEmbedding
  have comp (f : Fin 4 ↪o Fin m) : (f.trans S).toEmbedding =
      f.toEmbedding.trans S.toEmbedding := by ext; rfl
  simpa only [quadOfEmb, Finset.map_map, comp] using congrArg Subtype.val h

private theorem syzIndex_injective {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v) :
    Function.Injective (syzIndex S5 ξ B) := by
  have hh : ∀ a b : Fin 5, quadOfEmb (Fin.succAboveOrderEmb a) =
      quadOfEmb (Fin.succAboveOrderEmb b) → a = b := by decide
  have hv : ∀ a b : Pair 6, quadOfEmb (complementEmb a) = quadOfEmb (complementEmb b) →
      a = b := by decide
  rintro ⟨a,p⟩ ⟨a',p'⟩ H
  exact Prod.ext (ξ.succAbove_right_injective (hh _ _ (quadOfEmb_cancel S5 (congrArg Prod.fst H))))
    (hv _ _ (quadOfEmb_cancel B (congrArg Prod.snd H)))

private theorem syzCoeff_at (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (z : Fin 4 × Pair 6) :
    syzCoeffGen R d v S5 ξ B (syzIndex S5 ξ B z) = coeffTerm R S5 ξ B z := by
  simp [syzCoeffGen, (syzIndex_injective S5 ξ B).eq_iff]

theorem syzCoeffGen_isHomogeneous_one (R : Type*) [CommRing R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (α : QuadExc d v) : (syzCoeffGen R d v S5 ξ B α).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro z _
  split
  · unfold coeffTerm signed
    dsimp only
    split <;> solve_by_elim [MvPolynomial.IsHomogeneous.neg, MvPolynomial.isHomogeneous_X]
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem syzCoeffGen_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) : ∃ α, syzCoeffGen R d v S5 ξ B α ≠ 0 := by
  let z : Fin 4 × Pair 6 := (0, mkPair 0 1)
  refine ⟨syzIndex S5 ξ B z, ?_⟩
  rw [syzCoeff_at]
  unfold coeffTerm signed
  dsimp only
  split <;> simp [MvPolynomial.X_ne_zero]

theorem syzCoeff_isHomogeneous_one (R : Type*) [CommRing R] (v : ℕ) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) (α : QuadExc 5 v) : (syzCoeff R v ξ B α).IsHomogeneous 1 :=
  syzCoeffGen_isHomogeneous_one R 5 v (RelEmbedding.refl _) ξ B α

theorem syzCoeff_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (v : ℕ) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) : ∃ α, syzCoeff R v ξ B α ≠ 0 :=
  syzCoeffGen_ne_zero R 5 v (RelEmbedding.refl _) ξ B

private abbrev HoleState := Fin 4 × Fin 3
private abbrev ParticleState := Pair 6 × Fin 3 × Bool

private def selectSplit {n : ℕ} (e : Fin 4 ↪o Fin n) (p : Pair n) : Fin 3 :=
  let isPart (i : Fin 3) := p == pairMap e (firstPair i) || p == pairMap e (secondPair i)
  if isPart 0 then 0 else if isPart 1 then 1 else 2

private def containsHole (ξ : Fin 5) (p : Pair 5) := ξ == p.val.1 || ξ == p.val.2

private def holeTriple (ξ : Fin 5) (u : HoleState) : Pair 5 × Pair 5 × Pair 5 :=
  let h := ξ.succAbove u.1
  let e := Fin.succAboveOrderEmb h
  let a := pairMap e (firstPair u.2)
  let b := pairMap e (secondPair u.2)
  (orderedEdge ξ h (ξ.succAbove_ne _), if containsHole ξ a then (a,b) else (b,a))

private def particleTriple (u : ParticleState) : Pair 6 × Pair 6 × Pair 6 :=
  let e := complementEmb u.1
  let a := pairMap e (firstPair u.2.1)
  let b := pairMap e (secondPair u.2.1)
  (u.1, if u.2.2 then (b,a) else (a,b))

private def exchangeHole (ξ : Fin 5) (u : HoleState) : HoleState :=
  let t := holeTriple ξ u
  let h := if t.2.1.val.1 = ξ then t.2.1.val.2 else t.2.1.val.1
  (Fin.succAboveCases ξ 0 id h, selectSplit (Fin.succAboveOrderEmb h) t.1)

private def exchangeParticle (u : ParticleState) : ParticleState :=
  let t := particleTriple u
  let p := t.2.1
  let a := selectSplit (complementEmb p) t.1
  (p, a, decide (t.1 ≠ pairMap (complementEmb p) (firstPair a)))

private def holeSign (ξ : Fin 5) (u : HoleState) :=
  holeParity ξ (ξ.succAbove u.1) ^^ decide (u.2 = 1)
private def particleSign (u : ParticleState) := particleParity u.1 ^^ decide (u.2.1 = 1)

private def swapFirst {α : Type*} (t : α × α × α) := (t.2.1,t.1,t.2.2)

/-- Local enumeration of the twelve hole splittings, including their insertion signs. -/
private theorem exchangeHole_spec : ∀ (ξ : Fin 5) (u : HoleState),
    holeTriple ξ (exchangeHole ξ u) = swapFirst (holeTriple ξ u) ∧
    holeSign ξ (exchangeHole ξ u) = !(holeSign ξ u) ∧
    exchangeHole ξ (exchangeHole ξ u) = u ∧ exchangeHole ξ u ≠ u := by decide

set_option maxRecDepth 8192 in
/-- Exchanging two even virtual blocks preserves the shuffle sign. -/
private theorem exchangeParticle_spec : ∀ u : ParticleState,
    particleTriple (exchangeParticle u) = swapFirst (particleTriple u) ∧
    particleSign (exchangeParticle u) = particleSign u ∧
    exchangeParticle (exchangeParticle u) = u := by decide


private def signScalar {S : Type*} [Ring S] (b : Bool) : S := if b then -1 else 1

private theorem signed_eq_mul {S : Type*} [Ring S] (b : Bool) (x : S) :
    signed b x = signScalar b * x := by cases b <;> simp [signed, signScalar]

private theorem signScalar_xor {S : Type*} [Ring S] (a b : Bool) :
    signScalar (S := S) (a ^^ b) = signScalar a * signScalar b := by
  cases a <;> cases b <;> simp [signScalar]

private theorem signScalar_not {S : Type*} [Ring S] (b : Bool) :
    signScalar (S := S) (!b) = - signScalar b := by cases b <;> simp [signScalar]

private def cubicTerm {S : Type*} [CommRing S] (x : Pair 5 → Pair 6 → S)
    (ξ : Fin 5) (i : HoleState × ParticleState) :=
  let h := holeTriple ξ i.1
  let p := particleTriple i.2
  signScalar (holeSign ξ i.1) * signScalar (particleSign i.2) *
    (x h.1 p.1 * x h.2.1 p.2.1 * x h.2.2 p.2.2)

private theorem cubic_sum_zero {S : Type*} [CommRing S] (x : Pair 5 → Pair 6 → S) (ξ : Fin 5) :
    ∑ i, cubicTerm x ξ i = 0 := by
  apply Finset.sum_ninvolution (fun i : HoleState × ParticleState =>
    (exchangeHole ξ i.1, exchangeParticle i.2))
  · rintro ⟨u,v⟩
    obtain ⟨hh,hs,-,-⟩ := exchangeHole_spec ξ u
    obtain ⟨hv,hp,-⟩ := exchangeParticle_spec v
    simp only [cubicTerm, hh, hs, hv, hp, swapFirst, signScalar_not]
    ring
  · rintro ⟨u,v⟩ _ h
    exact (exchangeHole_spec ξ u).2.2.2 (congrArg Prod.fst h)
  · exact fun _ => Finset.mem_univ _
  · rintro ⟨u,v⟩
    exact Prod.ext (exchangeHole_spec ξ u).2.2.1 (exchangeParticle_spec v).2.2

private theorem pairMap_trans {l m n : ℕ} (e : Fin l ↪o Fin m) (f : Fin m ↪o Fin n) (p : Pair l) :
    pairMap (e.trans f) p = pairMap f (pairMap e p) := rfl

private theorem expand_cubic (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v)
    (u : Fin 4) (p : Pair 6) (a b : Fin 3) :
    coeffTerm R S5 ξ B (u,p) * quadraticTerm MvPolynomial.X
      ((Fin.succAboveOrderEmb (ξ.succAbove u)).trans S5) ((complementEmb p).trans B) a b =
    ∑ sw : Bool, cubicTerm (fun h j => (MvPolynomial.X (pairMap S5 h,pairMap B j) :
      MvPolynomial (DoubleExc d v) R)) ξ ((u,a),(p,b,sw)) := by
  simp only [Fintype.sum_bool, cubicTerm, holeTriple, particleTriple, coeffTerm, quadraticTerm,
    pairMap_trans, holeSign, particleSign, signed_eq_mul, signScalar_xor, Bool.false_eq_true,
    ite_true, ite_false]
  split <;> ring

/-- The contraction identity for any five selected holes and six selected virtuals. -/
theorem d_ge_5_exterior_contraction_syzygy (R : Type*) [CommRing R] (d v : ℕ)
    (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) :
    ∑ α : QuadExc d v, syzCoeffGen R d v S5 ξ B α * ccdQuad R d v α = 0 := by
  classical
  simp only [syzCoeffGen, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Fintype.sum_prod_type, ccdQuad, syzIndex, quadEmb_ofEmb, Finset.mul_sum, expand_cubic]
  have H := cubic_sum_zero (fun h p => (MvPolynomial.X (pairMap S5 h,pairMap B p) :
    MvPolynomial (DoubleExc d v) R)) ξ
  simp only [Fintype.sum_prod_type] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

theorem d5_exterior_contraction_syzygy (R : Type*) [CommRing R] (v : ℕ) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) :
    ∑ α : QuadExc 5 v, syzCoeff R v ξ B α * ccdQuad R 5 v α = 0 :=
  d_ge_5_exterior_contraction_syzygy R 5 v (RelEmbedding.refl _) ξ B

theorem d_ge_5_ccd_not_regularSeq (R : Type*) [CommRing R] [Nontrivial R] {d v : ℕ}
    (hd : 5 ≤ d) (hv : 6 ≤ v)
    (e : Fin (ccdQuads d v) ≃ QuadExc d v) :
    ¬ IsRegularSeq (fun i => ccdQuad R d v (e i)) := by
  intro hr
  let S5 := Fin.castLEOrderEmb hd
  let B := Fin.castLEOrderEmb hv
  let L := syzCoeffGen R d v S5 0 B
  have hh := no_linear_syzygy_of_regularSeq_quadrics _ (L ∘ e)
    (fun i => ccdQuad_isHomogeneous_two R d v (e i))
    (fun i => syzCoeffGen_isHomogeneous_one R d v S5 0 B (e i)) hr
  have hs : ∑ i, L (e i) * ccdQuad R d v (e i) = 0 :=
    (e.sum_comp (fun α => L α * ccdQuad R d v α)).trans (d_ge_5_exterior_contraction_syzygy R d v S5 0 B)
  obtain ⟨α,hα⟩ := syzCoeffGen_ne_zero R d v S5 0 B
  exact hα (by simpa [L] using hh hs (e.symm α))

theorem d5_ccd_not_regularSeq (R : Type*) [CommRing R] [Nontrivial R] {v : ℕ} (hv : 6 ≤ v)
    (e : Fin (ccdQuads 5 v) ≃ QuadExc 5 v) :
    ¬ IsRegularSeq (fun i => ccdQuad R 5 v (e i)) :=
  d_ge_5_ccd_not_regularSeq R le_rfl hv e

def ccdJacobian (R : Type*) [CommRing R] (d v : ℕ) (t : DoubleExc d v → R) :
    Matrix (QuadExc d v) (DoubleExc d v) R :=
  Matrix.of fun α e => MvPolynomial.eval t (MvPolynomial.pderiv e (ccdQuad R d v α))

theorem syzygy_in_jacobian_left_kernel {R : Type*} [CommRing R] {v : ℕ}
    (t : DoubleExc 5 v → R) (ht : ∀ α, MvPolynomial.eval t (ccdQuad R 5 v α) = 0)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (e : DoubleExc 5 v) :
    ∑ α, MvPolynomial.eval t (syzCoeff R v ξ B α) * ccdJacobian R 5 v t α e = 0 := by
  have H := congrArg (fun p => MvPolynomial.eval t (MvPolynomial.pderiv e p))
    (d5_exterior_contraction_syzygy R v ξ B)
  simpa [ccdJacobian, map_sum, Derivation.leibniz, ht] using H


section Cliff
variable {K : Type*} [Field K]

private def contractionEntry (t : DoubleExc 5 6 → K) (ξ h : Fin 5) (p : Pair 6) : K :=
  if he : h = ξ then 0 else signed (decide (h < ξ)) (t (orderedEdge ξ h he,p))

/-- Contraction in the hole index, with one output coordinate per hole and virtual pair. -/
def holeFlattening (t : DoubleExc 5 6 → K) : (Fin 5 → K) →ₗ[K] (Fin 5 × Pair 6 → K) :=
  (Matrix.of fun (z : Fin 5 × Pair 6) (ξ : Fin 5) => contractionEntry t ξ z.1 z.2).mulVecLin

private def cliffIndex (h : Fin 5) (p : Pair 6) : QuadExc 5 6 :=
  (quadOfEmb (Fin.succAboveOrderEmb h), quadOfEmb (complementEmb p))

private theorem eval_signed {σ : Type*} (t : σ → K) (b : Bool) (q : MvPolynomial σ K) :
    MvPolynomial.eval t (signed b q) = signed b (MvPolynomial.eval t q) := by
  cases b <;> simp [signed]

private theorem cliff_coordinate (t : DoubleExc 5 6 → K) (ξ h : Fin 5) (p : Pair 6) :
    MvPolynomial.eval t (syzCoeff K 6 ξ (RelEmbedding.refl _) (cliffIndex h p)) =
      signScalar ((h.val % 2 == 1) ^^ particleParity p) * contractionEntry t ξ h p := by
  have hh : ∀ a b : Fin 5, quadOfEmb (Fin.succAboveOrderEmb a) =
      quadOfEmb (Fin.succAboveOrderEmb b) → a = b := by decide
  by_cases hn : h = ξ
  · subst h
    have hz (z : Fin 4 × Pair 6) : syzIndex (RelEmbedding.refl _) ξ (RelEmbedding.refl _) z ≠ cliffIndex ξ p :=
      fun h => ξ.succAbove_ne z.1 (hh _ _ (congrArg Prod.fst h))
    simp [syzCoeff, syzCoeffGen, hz, contractionEntry]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
    have hidx : cliffIndex (ξ.succAbove j) p = syzIndex (RelEmbedding.refl _) ξ (RelEmbedding.refl _) (j,p) := by
      apply Prod.ext rfl
      apply congrArg quadOfEmb
      ext; rfl
    rw [hidx, syzCoeff, syzCoeff_at]
    simp only [coeffTerm, holeParity, contractionEntry, dite_eq_right hn]
    change MvPolynomial.eval t (signed _ (MvPolynomial.X (orderedEdge ξ (ξ.succAbove j) hn,p))) = _
    rw [eval_signed, MvPolynomial.eval_X]
    simp only [signed_eq_mul, signScalar_xor]
    ring

theorem syzygy_linearIndependent_of_fullHoleRank (t : DoubleExc 5 6 → K)
    (ht : Function.Injective (holeFlattening t)) :
    LinearIndependent K (fun ξ α => MvPolynomial.eval t
      (syzCoeff K 6 ξ (RelEmbedding.refl _) α)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : holeFlattening t c = 0 := by
    funext z
    have H := congrFun hc (cliffIndex z.1 z.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cliff_coordinate] at H
    rw [show (∑ ξ, c ξ * (signScalar ((z.1.val % 2 == 1) ^^ particleParity z.2) *
      contractionEntry t ξ z.1 z.2)) =
      signScalar ((z.1.val % 2 == 1) ^^ particleParity z.2) *
        (∑ ξ, contractionEntry t ξ z.1 z.2 * c ξ) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring] at H
    change ∑ ξ, contractionEntry t ξ z.1 z.2 * c ξ = 0
    exact (mul_eq_zero.mp H).resolve_left (by unfold signScalar; split <;> simp)
  exact fun i => congrFun (ht (hz.trans (map_zero _).symm)) i

theorem d5_jacobian_corank_bound (t : DoubleExc 5 6 → K)
    (ht : ∀ α, MvPolynomial.eval t (ccdQuad K 5 6 α) = 0)
    (hr : Function.Injective (holeFlattening t)) :
    5 ≤ Module.finrank K (LinearMap.ker (ccdJacobian K 5 6 t)ᵀ.mulVecLin) ∧
    Module.finrank K (LinearMap.range (ccdJacobian K 5 6 t).mulVecLin) ≤ 70 := by
  let J := ccdJacobian K 5 6 t
  let v (ξ : Fin 5) (α : QuadExc 5 6) := MvPolynomial.eval t (syzCoeff K 6 ξ (RelEmbedding.refl _) α)
  have hv (ξ : Fin 5) : v ξ ∈ LinearMap.ker Jᵀ.mulVecLin := by
    apply funext
    intro e
    change ∑ α, J α e * v ξ α = 0
    simp_rw [mul_comm (J _ e)]
    exact syzygy_in_jacobian_left_kernel t ht ξ (RelEmbedding.refl _) e
  let w (ξ : Fin 5) : LinearMap.ker Jᵀ.mulVecLin := ⟨v ξ,hv ξ⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp (v := w) (LinearMap.ker Jᵀ.mulVecLin).subtype
    (syzygy_linearIndependent_of_fullHoleRank t hr)
  have hk : 5 ≤ Module.finrank K (LinearMap.ker Jᵀ.mulVecLin) := by simpa using hw.fintype_card_le_finrank
  refine ⟨hk, ?_⟩
  change J.rank ≤ 70
  have hn := Jᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Jᵀ.rank + _ = _ at hn
  have hcard : Fintype.card (QuadExc 5 6) = 75 := by
    rw [Fintype.card_prod, card_quad4, card_quad4]; decide
  rw [Matrix.rank_transpose, Module.finrank_pi, hcard] at hn
  omega

/-- The three nonzero coordinates correspond to the oriented hole pairs
`(0,1), (2,3), (4,0)` and virtual pairs `(0,1), (0,2), (0,3)`, respectively. -/
def d5_v6_witnessAmplitude (K : Type*) [Field K] (e : DoubleExc 5 6) : K :=
  if e.2.val.1 = 0 then
    if (e.1 = mkPair 0 1 ∧ e.2.val.2 = 1) ∨ (e.1 = mkPair 2 3 ∧ e.2.val.2 = 2) then 1
    else if e.1 = mkPair 0 4 ∧ e.2.val.2 = 3 then -1 else 0
  else 0

/-- A common zero of the CCD quadrics with injective hole contraction over any field. -/
theorem d5_v6_fullHoleRank_witness (K : Type*) [Field K] :
    (∀ α, MvPolynomial.eval (d5_v6_witnessAmplitude K) (ccdQuad K 5 6 α) = 0) ∧
    Function.Injective (holeFlattening (d5_v6_witnessAmplitude K)) := by
  constructor
  · intro α
    simp only [ccdQuad, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    let V := quadEmb α.2
    have hpos : ∀ j : Fin 3, 0 < (secondPair j).val.1 := by decide
    have hp : V (secondPair b).val.1 ≠ 0 :=
      (lt_of_le_of_lt (Fin.zero_le (V 0)) (V.strictMono (hpos b))).ne'
    have hz (h : Pair 5) : d5_v6_witnessAmplitude K (h,pairMap V (secondPair b)) = 0 := by
      simp [d5_v6_witnessAmplitude, pairMap, hp]
    simp only [quadraticTerm, eval_signed, map_add, map_mul, MvPolynomial.eval_X]
    simp [← show V = quadEmb α.2 from rfl, hz, signed]
  · intro c c' hc
    let row : Fin 5 → Fin 5 × Pair 6 :=
      ![(1,mkPair 0 1), (0,mkPair 0 1), (3,mkPair 0 2), (2,mkPair 0 2), (0,mkPair 0 3)]
    funext i
    have h := congrFun hc (row i)
    change (∑ ξ, contractionEntry (d5_v6_witnessAmplitude K) ξ (row i).1 (row i).2 * c ξ) =
      (∑ ξ, contractionEntry (d5_v6_witnessAmplitude K) ξ (row i).1 (row i).2 * c' ξ) at h
    fin_cases i <;> simpa [row, Fin.sum_univ_succ, contractionEntry, orderedEdge, signed,
      d5_v6_witnessAmplitude, mkPair, Fin.isValue] using h

/-- A point of the five-hole, six-virtual CCD zero set has Jacobian corank at least five. -/
theorem d5_v6_corank_ge_five_witness (K : Type*) [Field K] :
    ∃ t : DoubleExc 5 6 → K, (∀ α, MvPolynomial.eval t (ccdQuad K 5 6 α) = 0) ∧
      5 ≤ Module.finrank K (LinearMap.ker (ccdJacobian K 5 6 t)ᵀ.mulVecLin) ∧
      Module.finrank K (LinearMap.range (ccdJacobian K 5 6 t).mulVecLin) ≤ 70 := by
  obtain ⟨hz, hr⟩ := d5_v6_fullHoleRank_witness K
  exact ⟨d5_v6_witnessAmplitude K, hz, d5_jacobian_corank_bound _ hz hr⟩

end Cliff

end
end W4_CoupledCluster.CCResolventDegree
