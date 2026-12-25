module

public import FormalChemResearch.CoupledCluster.SD.GenericPoint

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Leading
open MvPolynomial
open FormalChemResearch.CCSD (krullDim krullDim_le_iff ringKrullDim_eq_of_isIntegral_inj
  quotientDim_le_of_primes)

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def weightedDeg {n : ℕ} (w : Fin n → ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  Finsupp.sum m fun j power => power * w j

set_option maxHeartbeats 2000000
private theorem weightedDeg_zero {n : ℕ} (w : Fin n → ℕ) : weightedDeg w 0 = 0 := by
  simp [weightedDeg]

theorem weightedDeg_add {n : ℕ} (w : Fin n → ℕ) (m₁ m₂ : Fin n →₀ ℕ) :
    weightedDeg w (m₁ + m₂) = weightedDeg w m₁ + weightedDeg w m₂ := by
  unfold weightedDeg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem weightedDeg_single {n : ℕ} (w : Fin n → ℕ) (k : Fin n) (e : ℕ) :
    weightedDeg w (Finsupp.single k e) = e * w k := by
  unfold weightedDeg
  exact Finsupp.sum_single_index (zero_mul _)

private theorem coord_le_weightedDeg {n : ℕ} {w : Fin n → ℕ} (hw : ∀ k, 0 < w k)
    (m : Fin n →₀ ℕ) (k : Fin n) : m k ≤ weightedDeg w m := by
  by_cases hk : k ∈ m.support
  · have h1 : m k ≤ m k * w k := Nat.le_mul_of_pos_right _ (hw k)
    have h2 : m k * w k ≤ ∑ i ∈ m.support, m i * w i :=
      Finset.single_le_sum (f := fun i => m i * w i) (fun _ _ => Nat.zero_le _) hk
    exact h1.trans h2
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

private theorem weightedDeg_mul_le {n : ℕ} (w : Fin n → ℕ) {a b : Poly n}
    {Da Db : ℕ} (ha : ∀ m ∈ a.support, weightedDeg w m ≤ Da)
    (hb : ∀ m ∈ b.support, weightedDeg w m ≤ Db) :
    ∀ m ∈ (a * b).support, weightedDeg w m ≤ Da + Db := by
  intro m hm
  have hmem := MvPolynomial.support_mul a b hm
  rw [Finset.mem_add] at hmem
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmem
  rw [weightedDeg_add]
  exact Nat.add_le_add (ha m₁ hm₁) (hb m₂ hm₂)

private theorem weightedDeg_pow_le {n : ℕ} (w : Fin n → ℕ) {a : Poly n}
    {Da : ℕ} (ha : ∀ m ∈ a.support, weightedDeg w m ≤ Da) (e : ℕ) :
    ∀ m ∈ (a ^ e).support, weightedDeg w m ≤ e * Da := by
  induction e with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    have hm0 : m = 0 := by
      have h1 : (1 : Poly n) = monomial 0 1 := rfl
      rw [h1] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm0
    simp [weightedDeg_zero]
  | succ e ih =>
    intro m hm
    rw [pow_succ] at hm
    have h := weightedDeg_mul_le w ih ha m hm
    rw [Nat.succ_mul]
    exact h

private theorem weightedDeg_prod_le {n s : ℕ} (w : Fin n → ℕ)
    (q : Fin s → Poly n) (W : ℕ)
    (hq : ∀ j, ∀ m ∈ (q j).support, weightedDeg w m ≤ W)
    (e : Fin s → ℕ) (S : Finset (Fin s)) :
    ∀ m ∈ (∏ j ∈ S, q j ^ e j).support, weightedDeg w m ≤ ∑ j ∈ S, e j * W := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty] at hm
    have hm0 : m = 0 := by
      have h1 : (1 : Poly n) = monomial 0 1 := rfl
      rw [h1] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm0
    simp [weightedDeg_zero]
  | @insert j S hj ih =>
    intro m hm
    rw [Finset.prod_insert hj] at hm
    rw [Finset.sum_insert hj]
    exact weightedDeg_mul_le w (weightedDeg_pow_le w (hq j) (e j)) ih m hm

/-- A monomial is reduced with respect to disjoint quadratic leading pairs `(u i, v i)` if no
leading pair divides it. -/
private def IsReducedMon {n r : ℕ} (u v : Fin r → Fin n) (m : Fin n →₀ ℕ) : Prop :=
  ∀ i, Or (m (u i) = 0) (m (v i) = 0)

private theorem weighted_reduce_mod_span {n r : ℕ} (w : Fin n → ℕ)
    (u v : Fin r → Fin n) (hneq : ∀ i : Fin r, u i ≠ v i)
    (f : Fin r → Poly n) (c : Fin r → ℂ) (hc : ∀ i, c i ≠ 0)
    (hlead : ∀ i : Fin r, ∃ tail : Poly n,
      f i = C (c i) * monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 + tail ∧
      ∀ m ∈ tail.support,
        weightedDeg w m < weightedDeg w (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) :
    ∀ (D : ℕ) (p : Poly n),
      (∀ m ∈ p.support, weightedDeg w m ≤ D) →
      ∃ q : Poly n,
        p - q ∈ Ideal.span (Set.range f) ∧
        (∀ m ∈ q.support, weightedDeg w m ≤ D) ∧
        (∀ m ∈ q.support, IsReducedMon u v m) := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    have hmon : ∀ (m : Fin n →₀ ℕ) (a : ℂ), weightedDeg w m ≤ D →
        ∃ q : Poly n,
          monomial m a - q ∈ Ideal.span (Set.range f) ∧
          (∀ t ∈ q.support, weightedDeg w t ≤ D) ∧
          (∀ t ∈ q.support, IsReducedMon u v t) := by
      intro m a hmD
      by_cases hred : IsReducedMon u v m
      · refine ⟨monomial m a, by simp, ?_, ?_⟩
        · intro t ht
          have htm : t = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
          rwa [htm]
        · intro t ht
          have htm : t = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
          rwa [htm]
      · simp only [IsReducedMon, not_forall, not_or] at hred
        obtain ⟨i, hu0, hv0⟩ := hred
        let lead : Fin n →₀ ℕ := Finsupp.single (u i) 1 + Finsupp.single (v i) 1
        have hle : lead ≤ m := by
          intro k
          simp only [lead, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hku : u i = k
          · subst hku
            have hvu : v i ≠ u i := (hneq i).symm
            simp only [ite_true, hvu, ite_false, add_zero]
            omega
          · by_cases hkv : v i = k
            · subst hkv
              simp only [hku, ite_false, ite_true, zero_add]
              omega
            · simp [hku, hkv]
        let m' : Fin n →₀ ℕ := m - lead
        have hm_eq : m' + lead = m := tsub_add_cancel_of_le hle
        obtain ⟨tail, hfi, htail⟩ := hlead i
        let p₁ : Poly n := -(monomial m' (a * (c i)⁻¹) * tail)
        have hdiff : monomial m a - p₁ = monomial m' (a * (c i)⁻¹) * f i := by
          rw [hfi, mul_add]
          have hprod : monomial m' (a * (c i)⁻¹) * (C (c i) * monomial lead 1) = monomial m a := by
            rw [← monomial_zero', ← mul_assoc, monomial_mul_monomial, monomial_mul_monomial,
              add_zero, hm_eq]
            congr 1
            have hci := hc i
            field_simp [hci]
          dsimp only [p₁]
          rw [hprod]
          ring
        have hp₁_deg : ∀ t ∈ p₁.support, weightedDeg w t < D := by
          intro t ht
          have ht' : t ∈ (monomial m' (a * (c i)⁻¹) * tail).support := by
            simpa [p₁, MvPolynomial.support_neg] using ht
          have hmem := MvPolynomial.support_mul _ _ ht'
          rw [Finset.mem_add] at hmem
          obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hmem
          have ht₁' : t₁ = m' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht₁)
          subst ht₁'
          rw [weightedDeg_add]
          have hlt : weightedDeg w t₂ < weightedDeg w lead := htail t₂ ht₂
          have hsum : weightedDeg w m' + weightedDeg w lead = weightedDeg w m := by
            rw [← weightedDeg_add, hm_eq]
          omega
        by_cases hD0 : D = 0
        · subst hD0
          have hp₁0 : p₁ = 0 := by
            by_contra hne
            obtain ⟨t, ht⟩ := MvPolynomial.support_nonempty.mpr hne
            have := hp₁_deg t ht
            omega
          refine ⟨0, ?_, by simp, by simp⟩
          rw [sub_zero, ← sub_zero (monomial m a), ← hp₁0, hdiff]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · have hDlt : D - 1 < D := by omega
          obtain ⟨q, hqI, hqD, hqR⟩ := ih (D - 1) hDlt p₁ (fun t ht => by
            have := hp₁_deg t ht; omega)
          refine ⟨q, ?_, fun t ht => (hqD t ht).trans (by omega), hqR⟩
          have heq : monomial m a - q = (monomial m a - p₁) + (p₁ - q) := by ring
          rw [heq, hdiff]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) hqI
    intro p hpD
    have hsum_eq : p = ∑ m ∈ p.support, monomial m (p.coeff m) := p.as_sum
    have hex : ∀ S : Finset (Fin n →₀ ℕ), (∀ m ∈ S, weightedDeg w m ≤ D) →
        ∃ q : Poly n,
          (∑ m ∈ S, monomial m (p.coeff m)) - q ∈ Ideal.span (Set.range f) ∧
          (∀ t ∈ q.support, weightedDeg w t ≤ D) ∧
          (∀ t ∈ q.support, IsReducedMon u v t) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, by simp, by simp, by simp⟩
      | @insert m S hmS ihS =>
        intro hSD
        obtain ⟨q₁, hq₁I, hq₁D, hq₁R⟩ := hmon m (p.coeff m) (hSD m (Finset.mem_insert_self m S))
        obtain ⟨q₂, hq₂I, hq₂D, hq₂R⟩ := ihS (fun t ht => hSD t (Finset.mem_insert_of_mem ht))
        refine ⟨q₁ + q₂, ?_, ?_, ?_⟩
        · rw [Finset.sum_insert hmS]
          have heq : (monomial m (p.coeff m) + ∑ x ∈ S, monomial x (p.coeff x)) - (q₁ + q₂) =
              (monomial m (p.coeff m) - q₁) + ((∑ x ∈ S, monomial x (p.coeff x)) - q₂) := by ring
          rw [heq]
          exact Ideal.add_mem _ hq₁I hq₂I
        · intro t ht
          rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h1 | h2
          · exact hq₁D t h1
          · exact hq₂D t h2
        · intro t ht
          rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h1 | h2
          · exact hq₁R t h1
          · exact hq₂R t h2
    obtain ⟨q, hqI, hqD, hqR⟩ := hex p.support hpD
    rw [← hsum_eq] at hqI
    exact ⟨q, hqI, hqD, hqR⟩

/-- General weighted-reduction Krull dimension upper bound: if `r` polynomials in `ℂ[x_0,...,x_{n-1}]`
have pairwise disjoint quadratic leading terms `c_i * x_{u_i} * x_{v_i}` (`c_i ≠ 0`, `u_i ≠ v_i`)
with respect to a strictly positive weight vector `w : Fin n → ℕ`, then
`krullDim (zeroLocus ℂ (Ideal.span (Set.range f))) ≤ n - r`. -/
theorem krullDim_zeroLocus_le_of_disjoint_leading {n r : ℕ} (w : Fin n → ℕ)
    (hw : ∀ k : Fin n, 0 < w k)
    (u v : Fin r → Fin n)
    (hdisj : ∀ i j : Fin r, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j)
    (hneq : ∀ i : Fin r, u i ≠ v i)
    (f : Fin r → Poly n) (c : Fin r → ℂ) (hc : ∀ i, c i ≠ 0)
    (hlead : ∀ i : Fin r, ∃ tail : Poly n,
      f i = C (c i) * monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 + tail ∧
      ∀ m ∈ tail.support,
        weightedDeg w m < weightedDeg w (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) :
    krullDim (zeroLocus ℂ (Ideal.span (Set.range f))) ≤ n - r := by
  classical
  let I : Ideal (Poly n) := Ideal.span (Set.range f)
  have hforbid_inj : ∀ b : Fin r → Bool, Function.Injective (fun i : Fin r => if b i then u i else v i) := by
    intro b i j hij
    by_contra hne
    have hd := hdisj i j hne
    cases hbi : b i <;> cases hbj : b j <;> simp [hbi, hbj] at hij
    · exact hd.2.2.2 hij
    · exact hd.2.2.1 hij
    · exact hd.2.1 hij
    · exact hd.1 hij
  have hcompl_card : ∀ b : Fin r → Bool,
      Fintype.card {k : Fin n // k ∉ Set.range (fun i : Fin r => if b i then u i else v i)} = n - r := by
    intro b
    let g := fun i : Fin r => if b i then u i else v i
    have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range g))
    rw [Fintype.card_sum, Fintype.card_fin] at h1
    have h2 : Fintype.card {k : Fin n // k ∈ Set.range g} = r :=
      (Fintype.card_congr (Equiv.ofInjective g (hforbid_inj b))).symm.trans (Fintype.card_fin r)
    change Fintype.card {k : Fin n // k ∈ Set.range g} +
      Fintype.card {k : Fin n // k ∉ Set.range g} = n at h1
    rw [h2] at h1
    dsimp only [g] at h1
    omega
  have hprime_bound : ∀ P : Ideal (Poly n), P.IsPrime → I ≤ P →
      ringKrullDim (Poly n ⧸ P) ≤ ((n - r : ℕ) : WithBot ℕ∞) := by
    intro P hP hIP
    obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ (Poly n ⧸ P)
    have hdim_s : ringKrullDim (Poly n ⧸ P) = (s : WithBot ℕ∞) := by
      let : Algebra (MvPolynomial (Fin s) ℂ) (Poly n ⧸ P) := g.toRingHom.toAlgebra
      have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (Poly n ⧸ P) :=
        @Algebra.IsIntegral.of_finite _ _ _ _ _ hfin
      rw [← @ringKrullDim_eq_of_isIntegral_inj (MvPolynomial (Fin s) ℂ)
        (Poly n ⧸ P) _ _ _ this hg,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    rw [hdim_s]
    have hs_le : s ≤ n - r := by
      have hlift : ∀ j : Fin s, ∃ q : Poly n, Ideal.Quotient.mk P q = g (X j) :=
        fun j => Ideal.Quotient.mk_surjective (g (X j))
      choose q hq using hlift
      let W : ℕ := 1 + ∑ j : Fin s, (q j).support.sup (weightedDeg w)
      have hqW : ∀ j : Fin s, ∀ m ∈ (q j).support, weightedDeg w m ≤ W := by
        intro j m hm
        have h1 : weightedDeg w m ≤ (q j).support.sup (weightedDeg w) := Finset.le_sup hm
        have h2 : (q j).support.sup (weightedDeg w) ≤ ∑ l : Fin s, (q l).support.sup (weightedDeg w) :=
          Finset.single_le_sum (f := fun l => (q l).support.sup (weightedDeg w))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hgrowth : ∀ k : ℕ, k ^ s ≤ 2 ^ r * (s * k * W + 1) ^ (n - r) := by
        intro k
        let D : ℕ := s * k * W
        let Idx := Σ b : Fin r → Bool,
          ({x : Fin n // x ∉ Set.range (fun i : Fin r => if b i then u i else v i)} → Fin (D + 1))
        let monOf (idx : Idx) : Fin n →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun x =>
            if hx : x ∈ Set.range (fun i : Fin r => if idx.1 i then u i else v i) then 0
            else (idx.2 ⟨x, hx⟩).val
        let L : (Idx → ℂ) →ₗ[ℂ] (Poly n ⧸ P) :=
          { toFun := fun a => ∑ idx : Idx, a idx • Ideal.Quotient.mk P (monomial (monOf idx) 1)
            map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun t a => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
        let U : Submodule ℂ (Poly n ⧸ P) := LinearMap.range L
        have hred_mem : ∀ m : Fin n →₀ ℕ, weightedDeg w m ≤ D → IsReducedMon u v m →
            Ideal.Quotient.mk P (monomial m 1) ∈ U := by
          intro m hmD hred
          let b : Fin r → Bool := fun i => decide (m (u i) = 0)
          let cfun : {x : Fin n // x ∉ Set.range (fun i : Fin r => if b i then u i else v i)} →
              Fin (D + 1) := fun x => ⟨m x.val, Nat.lt_succ_of_le ((coord_le_weightedDeg hw m x.val).trans hmD)⟩
          let idx₀ : Idx := ⟨b, cfun⟩
          have hm_eq : monOf idx₀ = m := by
            ext x
            change (if hx : x ∈ Set.range (fun i : Fin r => if b i then u i else v i) then 0
              else (cfun ⟨x, hx⟩).val) = m x
            by_cases hx : x ∈ Set.range (fun i : Fin r => if b i then u i else v i)
            · rw [dite_eq_left hx]
              obtain ⟨i, rfl⟩ := hx
              by_cases hu0 : m (u i) = 0
              · simp [b, hu0]
              · have hv0 : m (v i) = 0 := (hred i).resolve_left hu0
                simp [b, hu0, hv0]
            · rw [dite_eq_right hx]
          refine ⟨Pi.single idx₀ 1, ?_⟩
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single idx₀]
          · simp [hm_eq]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact (h (Finset.mem_univ idx₀)).elim
        let expOf (e : Fin s → Fin k) : Fin s →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun j => (e j).val)
        have hexp_inj : Function.Injective expOf := by
          intro e₁ e₂ h
          funext j
          apply Fin.ext
          have := DFunLike.congr_fun h j
          simpa [expOf] using this
        let vec (e : Fin s → Fin k) : Poly n ⧸ P :=
          g (monomial (expOf e) (1 : ℂ))
        have hli : LinearIndependent ℂ vec := by
          have hli0 : LinearIndependent ℂ (fun e : Fin s → Fin k => monomial (expOf e) (1 : ℂ)) :=
            (MvPolynomial.basisMonomials (Fin s) ℂ).linearIndependent.comp expOf hexp_inj
          exact hli0.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hg)
        have hmemU : ∀ e : Fin s → Fin k, vec e ∈ U := by
          intro e
          have hmon_prod : monomial (expOf e) (1 : ℂ) = ∏ j : Fin s, (X j : Poly s) ^ (e j).val := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul]
            symm
            rw [← Finset.prod_subset (Finset.subset_univ (expOf e).support)]
            · apply Finset.prod_congr rfl; intro j _; rfl
            · intro j _ hj
              have h0 : (e j).val = 0 := by
                simpa [expOf, Finsupp.notMem_support_iff] using hj
              rw [h0, pow_zero]
          have hge : vec e = Ideal.Quotient.mk P (∏ j : Fin s, q j ^ (e j).val) := by
            simp only [vec, hmon_prod, map_prod, map_pow]
            apply Finset.prod_congr rfl
            intro j _
            rw [hq j]
          have hdeg : ∀ m ∈ (∏ j : Fin s, q j ^ (e j).val).support, weightedDeg w m ≤ D := by
            intro m hm
            have h1 := weightedDeg_prod_le w q W hqW (fun j => (e j).val) Finset.univ m hm
            have h2 : ∑ j : Fin s, (e j).val * W ≤ ∑ _j : Fin s, k * W :=
              Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right W (Nat.le_of_lt (e j).isLt))
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h2
            exact h1.trans h2
          obtain ⟨q₀, hq₀I, hq₀D, hq₀R⟩ := weighted_reduce_mod_span w u v hneq f c hc hlead D _ hdeg
          have hmk_eq : Ideal.Quotient.mk P (∏ j : Fin s, q j ^ (e j).val) = Ideal.Quotient.mk P q₀ := by
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            exact hIP hq₀I
          rw [hge, hmk_eq, q₀.as_sum, map_sum]
          refine Submodule.sum_mem U (fun m hm => ?_)
          have hsmul : Ideal.Quotient.mk P (monomial m (q₀.coeff m)) =
              q₀.coeff m • Ideal.Quotient.mk P (monomial m 1) := by
            have h1 : monomial m (q₀.coeff m) = q₀.coeff m • monomial m (1 : ℂ) := by
              simp [smul_monomial]
            rw [h1]
            exact map_smul (Ideal.Quotient.mkₐ ℂ P) (q₀.coeff m) (monomial m 1)
          rw [hsmul]
          exact U.smul_mem _ (hred_mem m (hq₀D m hm) (hq₀R m hm))
        let vecU : (Fin s → Fin k) → U := fun e => ⟨vec e, hmemU e⟩
        have hliU : LinearIndependent ℂ vecU := hli.of_comp U.subtype
        have hcard_le : Fintype.card (Fin s → Fin k) ≤ Module.finrank ℂ U :=
          hliU.fintype_card_le_finrank
        have hfin_U : Module.finrank ℂ U ≤ Fintype.card Idx := by
          calc
            Module.finrank ℂ U ≤ Module.finrank ℂ (Idx → ℂ) := LinearMap.finrank_range_le L
            _ = Fintype.card Idx := Module.finrank_pi ℂ
        have hcard_Idx : Fintype.card Idx = 2 ^ r * (D + 1) ^ (n - r) := by
          simp only [Idx, Fintype.card_sigma, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, hcompl_card, Finset.sum_const, Fintype.card_bool, smul_eq_mul]
        have hcard_dom : Fintype.card (Fin s → Fin k) = k ^ s := by
          simp [Fintype.card_pi, Finset.prod_const]
        rw [← hcard_dom, ← hcard_Idx]
        exact hcard_le.trans hfin_U
      by_contra hgt
      push Not at hgt
      let k : ℕ := 2 ^ r * (s * W + 1) ^ (n - r) + 1
      have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
      have hg_k := hgrowth k
      have hbase : s * k * W + 1 ≤ k * (s * W + 1) := by
        have : k * (s * W + 1) = s * k * W + k := by ring
        omega
      have hpow1 : (s * k * W + 1) ^ (n - r) ≤ k ^ (n - r) * (s * W + 1) ^ (n - r) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hbase (n - r)
      have hpow2 : k ^ (n - r + 1) ≤ k ^ s := Nat.pow_le_pow_right hk_pos hgt
      have hcomb : k * k ^ (n - r) ≤ (2 ^ r * (s * W + 1) ^ (n - r)) * k ^ (n - r) := by
        calc
          k * k ^ (n - r) = k ^ (n - r + 1) := by rw [pow_succ, mul_comm]
          _ ≤ k ^ s := hpow2
          _ ≤ 2 ^ r * (s * k * W + 1) ^ (n - r) := hg_k
          _ ≤ 2 ^ r * (k ^ (n - r) * (s * W + 1) ^ (n - r)) := Nat.mul_le_mul_left _ hpow1
          _ = (2 ^ r * (s * W + 1) ^ (n - r)) * k ^ (n - r) := by ring
      have hk_le : k ≤ 2 ^ r * (s * W + 1) ^ (n - r) :=
        Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos hk_pos)
      dsimp only [k] at hk_le
      omega
    exact_mod_cast hs_le
  rw [krullDim_le_iff, vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical, ← ringKrullDim_quotient]
  exact quotientDim_le_of_primes I _ hprime_bound

end FormalChemResearch.CoupledCluster.Leading
