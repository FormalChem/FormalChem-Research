module

public import FormalChemResearch.CoupledCluster.SD.Equations

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open Matrix
open scoped Polynomial

def ccdVars (d v : ℕ) := Nat.choose d 2 * Nat.choose v 2
def ccdQuads (d v : ℕ) := Nat.choose d 4 * Nat.choose v 4
def holeFixedVars (d v : ℕ) := (d-1) * Nat.choose v 2
abbrev Pair (n : ℕ) := Subtype fun t : Fin n × Fin n => t.fst < t.snd
abbrev Quad4 (n : ℕ) := CCSD.Occ n 4
abbrev DoubleExc (d v : ℕ) := Prod (Pair d) (Pair v)
abbrev QuadExc (d v : ℕ) := CCSD.Exc d v 4

def mkPair {n : ℕ} (a b : Fin n) (h : a < b := by decide) : Pair n :=
  Subtype.mk (Prod.mk a b) h

def pairMap {m n : ℕ} (B : Fin m ↪o Fin n) (p : Pair m) : Pair n :=
  mkPair (B p.1.1) (B p.1.2) (B.strictMono p.2)

def pairFinset {n : ℕ} (p : Pair n) : Finset (Fin n) := insert p.1.1 {p.1.2}
theorem pairCard {n : ℕ} (p : Pair n) : (pairFinset p).card = 2 := by
  simp [pairFinset, p.property.ne]

def quadEmb {n : ℕ} (q : Quad4 n) : Fin 4 ↪o Fin n := Finset.orderEmbOfFin q.1 q.2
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

def firstPair : Fin 3 → Pair 4 := fun i => ![mkPair 0 1, mkPair 0 2, mkPair 0 3] i
def secondPair : Fin 3 → Pair 4 := fun i => ![mkPair 2 3, mkPair 1 3, mkPair 1 2] i
def signed {S : Type*} [Neg S] (b : Bool) (x : S) : S := if b then Neg.neg x else x

def quadraticTerm {S : Type*} [CommRing S] {d v : ℕ} (x : DoubleExc d v → S)
    (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) (a b : Fin 3) : S :=
  let i := pairMap H (firstPair a)
  let j := pairMap H (secondPair a)
  let u := pairMap V (firstPair b)
  let w := pairMap V (secondPair b)
  signed (decide (a = 1) ^^ decide (b = 1))
    (x (i,u) * x (j,w) + x (i,w) * x (j,u))

def ccdQuad (R : Type*) [CommRing R] (d v : ℕ) (α : QuadExc d v) :
    MvPolynomial (DoubleExc d v) R :=
  ∑ i : Fin 3, ∑ j : Fin 3, quadraticTerm MvPolynomial.X (quadEmb α.fst) (quadEmb α.snd) i j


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

/-- Injectivity of successive multiplications modulo earlier quadrics. -/
def IsRegularSeq (q : Fin r → MvPolynomial σ K) : Prop :=
  ∀ i p, let J := Ideal.span (Set.range fun j : {j : Fin r // j < i} => q j.1)
         p * q i ∈ J → p ∈ J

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

def complementEmb (p : Pair 6) : Fin 4 ↪o Fin 6 :=
  let j : Fin 5 := ⟨p.1.2.val - 1, by omega⟩
  (Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb p.1.1)

def quadOfEmb {n : ℕ} (f : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.map f.toEmbedding Finset.univ, by simp⟩

theorem quadEmb_ofEmb {n : ℕ} (f : Fin 4 ↪o Fin n) :
    quadEmb (quadOfEmb f) = f :=
  (Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm

def orderedEdge (ξ h : Fin 5) (hne : h ≠ ξ) : Pair 5 :=
  if e : ξ < h then mkPair ξ h e else mkPair h ξ (lt_of_le_of_ne (not_lt.mp e) hne)

def holeParity (ξ h : Fin 5) : Bool := decide (h < ξ) ^^ (h.val % 2 == 1)
def particleParity (p : Pair 6) : Bool := (p.1.1.val + p.1.2.val - 1) % 2 == 1

def syzIndex {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v)
    (z : Fin 4 × Pair 6) : QuadExc d v :=
  (quadOfEmb ((Fin.succAboveOrderEmb (ξ.succAbove z.fst)).trans S5),
   quadOfEmb ((complementEmb z.snd).trans B))

def coeffTerm (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (z : Fin 4 × Pair 6) : MvPolynomial (DoubleExc d v) R :=
  let j := ξ.succAbove z.fst
  signed (holeParity ξ j ^^ particleParity z.snd)
    (MvPolynomial.X (pairMap S5 (orderedEdge ξ j (ξ.succAbove_ne z.fst)), pairMap B z.snd))

def syzCoeffGen (R : Type*) [CommRing R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) (α : QuadExc d v) : MvPolynomial (DoubleExc d v) R :=
  ∑ z : Fin 4 × Pair 6, if syzIndex S5 ξ B z = α then coeffTerm R S5 ξ B z else 0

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

private abbrev HoleState := Prod (Fin 4) (Fin 3)
private abbrev ParticleState := Prod (Pair 6) (Fin 3 × Bool)
private def selectSplit {n : ℕ} (e : Fin 4 ↪o Fin n) (p : Pair n) : Fin 3 :=
  let matchesPair := fun i => p == pairMap e (firstPair i) || p == pairMap e (secondPair i)
  if matchesPair 0 then 0 else if matchesPair 1 then 1 else 2

private def containsHole (ξ : Fin 5) (p : Pair 5) : Bool := ξ == p.1.1 || ξ == p.1.2

private def holeTriple (ξ : Fin 5) (u : HoleState) : Pair 5 × Pair 5 × Pair 5 :=
  let j := ξ.succAbove u.fst
  let emb := Fin.succAboveOrderEmb j
  let x := pairMap emb (firstPair u.snd)
  let y := pairMap emb (secondPair u.snd)
  (orderedEdge ξ j (ξ.succAbove_ne u.fst), if containsHole ξ x then (x,y) else (y,x))

private def particleTriple (u : ParticleState) : Pair 6 × Pair 6 × Pair 6 :=
  let emb := complementEmb u.fst
  let x := pairMap emb (firstPair u.2.1)
  let y := pairMap emb (secondPair u.2.1)
  (u.fst, if u.2.2 then (y,x) else (x,y))

private def exchangeHole (ξ : Fin 5) (u : HoleState) : HoleState :=
  let (x,y,_) := holeTriple ξ u
  let j := if y.1.1 = ξ then y.1.2 else y.1.1
  (Fin.succAboveCases ξ 0 id j, selectSplit (Fin.succAboveOrderEmb j) x)

private def exchangeParticle (u : ParticleState) : ParticleState :=
  let (x,y,_) := particleTriple u
  let i := selectSplit (complementEmb y) x
  (y, i, decide (x ≠ pairMap (complementEmb y) (firstPair i)))

private def holeSign (ξ : Fin 5) (u : HoleState) : Bool :=
  holeParity ξ (ξ.succAbove u.fst) ^^ decide (u.snd = 1)
private def particleSign (u : ParticleState) : Bool :=
  particleParity u.fst ^^ decide (u.snd.fst = 1)

private def swapFirst {α : Type*} (t : α × α × α) := (t.snd.fst,t.fst,t.snd.snd)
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


private def signScalar {S : Type*} [Ring S] (b : Bool) : S := if b then (-1 : S) else 1

private theorem signed_eq_mul {S : Type*} [Ring S] (b : Bool) (x : S) :
    signed b x = signScalar b * x := by cases b <;> simp [signed, signScalar]

private theorem signScalar_xor {S : Type*} [Ring S] (a b : Bool) :
    signScalar (S := S) (a ^^ b) = signScalar a * signScalar b := by
  cases a <;> cases b <;> simp [signScalar]

private theorem signScalar_not {S : Type*} [Ring S] (b : Bool) :
    signScalar (S := S) (!b) = - signScalar b := by cases b <;> simp [signScalar]

private def cubicTerm {S : Type*} [CommRing S] (x : Pair 5 → Pair 6 → S)
    (ξ : Fin 5) (i : HoleState × ParticleState) :=
  let h := holeTriple ξ i.fst
  let p := particleTriple i.snd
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

end FormalChemResearch.CoupledCluster.Ordered
