module

public import FormalChemResearch.CoupledCluster.Ordered
public import FormalChemResearch.CoupledCluster.SD.Dimension

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Point (n : ℕ) := Fin n → ℂ

def pairOrdinal (n : ℕ) (p : Pair n) : ℕ :=
  p.1.1.val * (2*n - 1 - p.1.1.val) / 2 + (p.1.2.val - p.1.1.val - 1)
private def pairOffset (n i : ℕ) := (i * (2*n - 1 - i)) / 2
def excIndex {d v : ℕ} (p : DoubleExc d v) :=
  pairOrdinal d p.fst * Nat.choose v 2 + pairOrdinal v p.snd
private theorem two_mul_pairOffset (n i : ℕ) (hi : i ≤ n) :
    2 * pairOffset n i = i * (2 * n - 1 - i) := by
  unfold pairOffset
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * n - 1 - (k + k)), by ring⟩
  · refine ⟨(2 * k + 1) * (n - 1 - k), ?_⟩
    have hsub : 2 * n - 1 - (2 * k + 1) = 2 * (n - 1 - k) := by omega
    rw [hsub]
    ring

private theorem pairOffset_succ (n i : ℕ) (hi : i < n) :
    pairOffset n (i + 1) = pairOffset n i + (n - 1 - i) := by
  have h1 := two_mul_pairOffset n (i + 1) (by omega)
  have h2 := two_mul_pairOffset n i (by omega)
  have hsub1 : 2 * n - 1 - (i + 1) = 2 * n - 2 - i := by omega
  have hsub2 : 2 * n - 1 - i = (2 * n - 2 - i) + 1 := by omega
  have h3 : (i + 1) * (2 * n - 1 - (i + 1)) = i * (2 * n - 1 - i) + 2 * (n - 1 - i) := by
    rw [hsub1, hsub2]
    have h4 : 2 * n - 2 - i = 2 * (n - 1 - i) + i := by omega
    nlinarith
  omega

private theorem pairOffset_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    pairOffset n a ≤ pairOffset n b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) hb
    rw [pairOffset_succ n m hm']
    exact (ih (le_of_lt hm')).trans (Nat.le_add_right _ _)

private theorem pairOffset_self (n : ℕ) : pairOffset n n = n.choose 2 := by
  rw [Nat.choose_two_right, pairOffset]
  have h : 2 * n - 1 - n = n - 1 := by omega
  rw [h]

private theorem pairOrdinal_lt (n : ℕ) (p : Pair n) : pairOrdinal n p < n.choose 2 := by
  have hlt : p.val.1.val < p.val.2.val := p.property
  have h2 : p.val.2.val < n := p.val.2.isLt
  have h1 : p.val.1.val < n := lt_trans hlt h2
  calc
    pairOrdinal n p = pairOffset n p.val.1.val + (p.val.2.val - p.val.1.val - 1) := rfl
    _ < pairOffset n p.val.1.val + (n - 1 - p.val.1.val) := by omega
    _ = pairOffset n (p.val.1.val + 1) := (pairOffset_succ n p.val.1.val h1).symm
    _ ≤ pairOffset n n := pairOffset_mono n (by omega) le_rfl
    _ = n.choose 2 := pairOffset_self n

private theorem pairOrdinal_strict_lex (n : ℕ) {p q : Pair n}
    (h : p.val.1 < q.val.1 ∨ (p.val.1 = q.val.1 ∧ p.val.2 < q.val.2)) :
    pairOrdinal n p < pairOrdinal n q := by
  have hp : p.val.1.val < p.val.2.val := p.property
  have hp2 : p.val.2.val < n := p.val.2.isLt
  have hp1 : p.val.1.val < n := lt_trans hp hp2
  have hq1 : q.val.1.val < n := q.val.1.isLt
  rcases h with h1 | ⟨h1, h2⟩
  · have hstep : pairOrdinal n p < pairOffset n (p.val.1.val + 1) := by
      rw [pairOffset_succ n p.val.1.val hp1]
      change pairOffset n p.val.1.val + (p.val.2.val - p.val.1.val - 1) < _
      omega
    have hmon : pairOffset n (p.val.1.val + 1) ≤ pairOffset n q.val.1.val :=
      pairOffset_mono n (Nat.succ_le_of_lt h1) (le_of_lt hq1)
    exact lt_of_lt_of_le hstep (hmon.trans (Nat.le_add_right _ _))
  · have h1' : p.val.1.val = q.val.1.val := congrArg Fin.val h1
    change pairOffset n p.val.1.val + (p.val.2.val - p.val.1.val - 1) <
      pairOffset n q.val.1.val + (q.val.2.val - q.val.1.val - 1)
    rw [h1']
    have h2' : p.val.2.val < q.val.2.val := h2
    omega

theorem pairOrdinal_injective (n : ℕ) : Function.Injective (pairOrdinal n) := by
  intro p q h
  by_contra hne
  have hlex : p.val.1 < q.val.1 ∨ (p.val.1 = q.val.1 ∧ p.val.2 < q.val.2) ∨
      q.val.1 < p.val.1 ∨ (q.val.1 = p.val.1 ∧ q.val.2 < p.val.2) := by
    rcases lt_trichotomy p.val.1 q.val.1 with h1 | h1 | h1
    · exact Or.inl h1
    · rcases lt_trichotomy p.val.2 q.val.2 with h2 | h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact (hne (Subtype.ext (Prod.ext h1 h2))).elim
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
  rcases hlex with hlt | hlt | hgt | hgt
  · exact ne_of_lt (pairOrdinal_strict_lex n (Or.inl hlt)) h
  · exact ne_of_lt (pairOrdinal_strict_lex n (Or.inr hlt)) h
  · exact ne_of_gt (pairOrdinal_strict_lex n (Or.inl hgt)) h
  · exact ne_of_gt (pairOrdinal_strict_lex n (Or.inr hgt)) h
theorem excIndex_eq (d v : ℕ) (p : DoubleExc d v) :
    excIndex p = pairOrdinal d p.1 * v.choose 2 + pairOrdinal v p.2 := rfl

theorem excIndex_lt (d v : ℕ) (p : DoubleExc d v) :
    excIndex p < d.choose 2 * v.choose 2 := by
  rw [excIndex_eq]
  have h1 : pairOrdinal d p.1 < d.choose 2 := pairOrdinal_lt d p.1
  have h2 : pairOrdinal v p.2 < v.choose 2 := pairOrdinal_lt v p.2
  have h3 : (pairOrdinal d p.1 + 1) * v.choose 2 ≤ d.choose 2 * v.choose 2 :=
    Nat.mul_le_mul_right _ h1
  nlinarith

theorem excIndex_injective (d v : ℕ) : Function.Injective (excIndex (d := d) (v := v)) := by
  intro p q h
  have h1 := pairOrdinal_lt v p.2
  have h2 := pairOrdinal_lt v q.2
  have hv : 0 < v.choose 2 := lt_of_le_of_lt (Nat.zero_le _) h1
  rw [excIndex_eq, excIndex_eq] at h
  have hdiv : pairOrdinal d p.1 = pairOrdinal d q.1 := by
    have hp := Nat.mul_add_div hv (pairOrdinal d p.1) (pairOrdinal v p.2)
    have hq := Nat.mul_add_div hv (pairOrdinal d q.1) (pairOrdinal v q.2)
    rw [Nat.div_eq_of_lt h1, add_zero] at hp
    rw [Nat.div_eq_of_lt h2, add_zero] at hq
    rw [mul_comm (v.choose 2)] at hp hq
    rw [← hp, h, hq]
  have hmod : pairOrdinal v p.2 = pairOrdinal v q.2 := by
    rw [hdiv] at h
    omega
  exact Prod.ext (pairOrdinal_injective d hdiv) (pairOrdinal_injective v hmod)

def excIndexEquiv (d v : ℕ) : DoubleExc d v ≃ Fin (d.choose 2 * v.choose 2) :=
  Equiv.ofBijective (fun u => ⟨excIndex u, excIndex_lt d v u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => excIndex_injective d v (congrArg Fin.val h),
       by rw [card_doubleExc, Fintype.card_fin]; rfl⟩)

def ccdPoly (d v : ℕ) : QuadExc d v → Poly (d.choose 2 * v.choose 2) :=
  fun q => rename (excIndexEquiv d v) (ccdQuad ℂ d v q)

def ccdZeroLocus (d v : ℕ) := zeroLocus ℂ (Ideal.span (Set.range (ccdPoly d v)))
theorem ccdPoly_eval_zero (d v : ℕ) (q : QuadExc d v) :
    aeval (0 : Point (d.choose 2 * v.choose 2)) (ccdPoly d v q) = 0 := by
  rw [aeval_eq_eval, ccdPoly, eval_rename]
  have h0 : ((0 : Point (d.choose 2 * v.choose 2)) ∘ excIndexEquiv d v) = 0 := rfl
  rw [h0, eval_zero]
  have hh := ccdQuad_isHomogeneous_two ℂ d v q
  have hc := hh.coeff_eq_zero (d := 0) (by simp)
  simpa [constantCoeff_eq] using hc

theorem expected (d v : ℕ) :
    ccdVars d v - ccdQuads d v ≤ CCSD.krullDim (ccdZeroLocus d v) := by
  have h := CCSD.krullDim_zeroLocus_lower (ccdPoly d v)
    (fun i => by rw [← aeval_eq_eval]; exact ccdPoly_eval_zero d v i)
  rw [card_quadExc, Fintype.card_fin] at h
  exact Nat.sub_le_iff_le_add.mpr h

def quadFactors {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) (a b : Fin 3)
    (cross : Bool) : DoubleExc d v × DoubleExc d v :=
  let i := pairMap H (firstPair a)
  let j := pairMap H (secondPair a)
  let u := pairMap V (firstPair b)
  let w := pairMap V (secondPair b)
  if cross then ((i,w),(j,u)) else ((i,u),(j,w))

end FormalChemResearch.CoupledCluster.Ordered
