module

public import FormalChemResearch.CoupledCluster.Numbering
public import FormalChemResearch.CoupledCluster.Leading

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial
open Leading (weightedDeg weightedDeg_add weightedDeg_single krullDim_zeroLocus_le_of_disjoint_leading)
set_option maxHeartbeats 1000000

theorem orderedQuad_order {n : ℕ} (e : Fin 4 ↪o Fin n) :
    (quadOfEmb e).val.orderEmbOfFin (quadOfEmb e).property = e := quadEmb_ofEmb e

def ccdPolyTerm {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v)
    (t : Fin 3 × Fin 3 × Bool) : Poly (d.choose 2 * v.choose 2) :=
  let p := quadFactors H V t.fst t.2.1 t.2.2
  let m : Poly (d.choose 2 * v.choose 2) :=
    X (excIndexEquiv d v p.1) * X (excIndexEquiv d v p.2)
  if decide (t.1 = 1) ^^ decide (t.2.1 = 1) then -m else m

theorem ccdPoly_eq_sum_terms {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) :
    ccdPoly d v (quadOfEmb H, quadOfEmb V) = ∑ t : Fin 3 × Fin 3 × Bool, ccdPolyTerm H V t := by
  let F : Fin 3 → Fin 3 → MvPolynomial (DoubleExc d v) ℂ := fun a b =>
    if decide (a = 1) ^^ decide (b = 1) then
      -(X (quadFactors H V a b false).1 * X (quadFactors H V a b false).2 +
        X (quadFactors H V a b true).1 * X (quadFactors H V a b true).2)
    else
      X (quadFactors H V a b false).1 * X (quadFactors H V a b false).2 +
      X (quadFactors H V a b true).1 * X (quadFactors H V a b true).2
  have h1 (a b : Fin 3) :
      MvPolynomial.rename (excIndexEquiv d v) (F a b) =
      ccdPolyTerm H V (a, b, true) + ccdPolyTerm H V (a, b, false) := by
    dsimp only [F, ccdPolyTerm]
    by_cases hs : (decide (a = 1) ^^ decide (b = 1)) = true
    · simp only [hs, ite_true, map_neg, map_add, map_mul, rename_X]
      ring
    · simp only [hs, Bool.false_eq_true, ite_false, map_add, map_mul, rename_X]
      ring
  rw [ccdPoly, ccdQuad, quadEmb_ofEmb, quadEmb_ofEmb]
  change rename (excIndexEquiv d v) (∑ a, ∑ b, F a b) = _
  simp only [map_sum, h1, Fintype.sum_prod_type, Fintype.sum_bool]

theorem ccdPoly_leading_split {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v)
    (w : Fin (d.choose 2 * v.choose 2) → ℕ)
    (u₀ v₀ : Fin (d.choose 2 * v.choose 2))
    (t₀ : Fin 3 × Fin 3 × Bool)
    (ht₀ : let p := quadFactors H V t₀.1 t₀.2.1 t₀.2.2
           (excIndex p.1, excIndex p.2) = (u₀.val, v₀.val))
    (hstrict : ∀ t : Fin 3 × Fin 3 × Bool, t ≠ t₀ →
      let p := quadFactors H V t.1 t.2.1 t.2.2
      w (excIndexEquiv d v p.1) + w (excIndexEquiv d v p.2) < w u₀ + w v₀) :
    ∃ (c₀ : ℂ) (tail : Poly (d.choose 2 * v.choose 2)),
      c₀ ≠ 0 ∧
      ccdPoly d v (quadOfEmb H, quadOfEmb V) =
        C c₀ * monomial (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) 1 + tail ∧
      ∀ m ∈ tail.support,
        weightedDeg w m < weightedDeg w (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) := by
  classical
  let sgn : Bool := decide (t₀.1 = 1) ^^ decide (t₀.2.1 = 1)
  let c₀ : ℂ := if sgn then -1 else 1
  let tail : Poly (d.choose 2 * v.choose 2) :=
    ∑ t ∈ Finset.univ.erase t₀, ccdPolyTerm H V t
  refine ⟨c₀, tail, by unfold c₀; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [ccdPoly_eq_sum_terms, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
    congr 1
    have hp1 : excIndexEquiv d v (quadFactors H V t₀.1 t₀.2.1 t₀.2.2).1 = u₀ :=
      Fin.ext (congrArg Prod.fst ht₀)
    have hp2 : excIndexEquiv d v (quadFactors H V t₀.1 t₀.2.1 t₀.2.2).2 = v₀ :=
      Fin.ext (congrArg Prod.snd ht₀)
    have hmon : (X u₀ * X v₀ : Poly (d.choose 2 * v.choose 2)) =
        monomial (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) 1 := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [ccdPolyTerm, hp1, hp2, hmon, c₀, sgn]
    split_ifs <;> simp
  · intro m hm
    obtain ⟨t, ht, hmt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
    have hdeg_lead : weightedDeg w (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) = w u₀ + w v₀ := by
      rw [weightedDeg_add, weightedDeg_single, weightedDeg_single, one_mul, one_mul]
    rw [hdeg_lead]
    let p := quadFactors H V t.1 t.2.1 t.2.2
    have hterm_mon : m = Finsupp.single (excIndexEquiv d v p.1) 1 +
        Finsupp.single (excIndexEquiv d v p.2) 1 := by
      have hX : (X (excIndexEquiv d v p.1) * X (excIndexEquiv d v p.2) :
          Poly (d.choose 2 * v.choose 2)) =
          monomial (Finsupp.single (excIndexEquiv d v p.1) 1 +
            Finsupp.single (excIndexEquiv d v p.2) 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      dsimp only [ccdPolyTerm] at hmt
      rw [hX] at hmt
      split_ifs at hmt
      · rw [MvPolynomial.support_neg] at hmt
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmt)
      · exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmt)
    rw [hterm_mon, weightedDeg_add, weightedDeg_single, weightedDeg_single, one_mul, one_mul]
    exact hstrict t hne

abbrev idEmb4 : Fin 4 ↪o Fin 4 := RelEmbedding.refl _
private def z49Leading : Fin 5 → ℕ × ℕ := ![(5,51),(0,58),(9,50),(17,43),(8,55)]
private def z49WeightNat (i : ℕ) : ℕ :=
  match i with
  | 0 | 17 | 43 | 55 => 6
  | 5 | 50 => 4
  | 9 | 51 => 5
  | 8 | 58 => 3
  | _ => 1
private def z49QuadEmb (i : Fin 5) : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb (Fin.rev i)

private def z49LeadTriple : Fin 5 → Fin 3 × Fin 3 × Bool :=
  ![(0, 1, true), (0, 0, false), (0, 0, true), (1, 2, true), (0, 1, true)]
theorem z49_complete_intersection_krullDim :
    CCSD.krullDim (ccdZeroLocus 4 5) = 55 := by
  apply le_antisymm
  · let w : Fin 60 → ℕ := fun j => z49WeightNat j.val
    let u : Fin 5 → Fin 60 := fun i => ⟨(z49Leading i).1, by fin_cases i <;> decide⟩
    let v : Fin 5 → Fin 60 := fun i => ⟨(z49Leading i).2, by fin_cases i <;> decide⟩
    let q : Fin 5 → QuadExc 4 5 := fun i => (quadOfEmb idEmb4, quadOfEmb (z49QuadEmb i))
    have hq_surj : Function.Surjective q := by
      have hinj : Function.Injective q := by
        intro i j hij
        have he := congrArg (fun x : QuadExc 4 5 => x.2.val.orderEmbOfFin x.2.property) hij
        dsimp only [q] at he
        rw [orderedQuad_order, orderedQuad_order] at he
        by_contra hne
        have hrev : Fin.rev i ≠ Fin.rev j := fun h => hne (Fin.rev_injective h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hrev
        have hmem := DFunLike.congr_fun he k
        dsimp only [z49QuadEmb] at hmem
        rw [Fin.succAboveOrderEmb_apply, Fin.succAboveOrderEmb_apply, hk] at hmem
        exact Fin.succAbove_ne (Fin.rev i) k hmem
      refine ((Fintype.bijective_iff_injective_and_card q).2 ⟨hinj, ?_⟩).2
      rw [Fintype.card_fin, card_quadExc]
      decide
    have hspan : Ideal.span (Set.range (fun i : Fin 5 => ccdPoly 4 5 (q i))) =
        Ideal.span (Set.range (ccdPoly 4 5)) := by
      rw [show (fun i : Fin 5 => ccdPoly 4 5 (q i)) = ccdPoly 4 5 ∘ q from rfl,
        Set.range_comp, hq_surj.range_eq, Set.image_univ]
    have hcheck :
        (∀ i : Fin 5,
          let t₀ := z49LeadTriple i
          let p := quadFactors idEmb4 (z49QuadEmb i) t₀.1 t₀.2.1 t₀.2.2
          (excIndex p.1, excIndex p.2) = z49Leading i) ∧
        (∀ (i : Fin 5) (a b : Fin 3) (c : Bool), (a, b, c) ≠ z49LeadTriple i →
          let p := quadFactors idEmb4 (z49QuadEmb i) a b c
          z49WeightNat (excIndex p.1) + z49WeightNat (excIndex p.2) <
            z49WeightNat (z49Leading i).1 + z49WeightNat (z49Leading i).2) := by
      decide +kernel
    have hsplit : ∀ i : Fin 5, ∃ (c₀ : ℂ) (tail : Poly 60),
        c₀ ≠ 0 ∧
        ccdPoly 4 5 (q i) =
          C c₀ * monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 + tail ∧
        ∀ m ∈ tail.support,
          weightedDeg w m < weightedDeg w (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) := by
      intro i
      exact ccdPoly_leading_split (d := 4) (v := 5)
        idEmb4 (z49QuadEmb i) w (u i) (v i) (z49LeadTriple i)
        (hcheck.1 i) (fun t ht => hcheck.2 i t.1 t.2.1 t.2.2 ht)
    choose c hc_all using hsplit
    have hdisj : ∀ i j : Fin 5, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j := by
      decide +kernel
    have hneq : ∀ i : Fin 5, u i ≠ v i := by decide +kernel
    rw [ccdZeroLocus, ← hspan]
    exact krullDim_zeroLocus_le_of_disjoint_leading w (fun j => by
        dsimp only [w, z49WeightNat]; split <;> omega) u v hdisj hneq
      (fun i => ccdPoly 4 5 (q i)) c (fun i => (hc_all i).choose_spec.1)
      (fun i => ⟨(hc_all i).choose, (hc_all i).choose_spec.2.1, (hc_all i).choose_spec.2.2⟩)
  · exact expected 4 5

private def z48WeightNat (i : ℕ) : ℕ := if i = 0 ∨ i = 35 then 2 else 1

theorem z48_complete_intersection_krullDim :
    CCSD.krullDim (ccdZeroLocus 4 4) = 35 := by
  apply le_antisymm
  · let w : Fin 36 → ℕ := fun j => z48WeightNat j.val
    let u : Fin 1 → Fin 36 := fun _ => ⟨0, by decide⟩
    let v : Fin 1 → Fin 36 := fun _ => ⟨35, by decide⟩
    let q : Fin 1 → QuadExc 4 4 := fun _ => (quadOfEmb idEmb4, quadOfEmb idEmb4)
    have hq_surj : Function.Surjective q := by
      intro x
      refine ⟨0, ?_⟩
      have hc : Fintype.card (QuadExc 4 4) = 1 := by rw [card_quadExc]; decide
      have : Subsingleton (QuadExc 4 4) := Fintype.card_le_one_iff_subsingleton.mp hc.le
      exact Subsingleton.elim _ _
    have hspan : Ideal.span (Set.range (fun i : Fin 1 => ccdPoly 4 4 (q i))) =
        Ideal.span (Set.range (ccdPoly 4 4)) := by
      rw [show (fun i : Fin 1 => ccdPoly 4 4 (q i)) = ccdPoly 4 4 ∘ q from rfl,
        Set.range_comp, hq_surj.range_eq, Set.image_univ]
    have ht₀_check :
        (let p := quadFactors idEmb4 idEmb4 0 0 false
         (excIndex p.1, excIndex p.2) = (0, 35)) ∧
        (∀ (a b : Fin 3) (c : Bool), (a, b, c) ≠ (0, 0, false) →
          let p := quadFactors idEmb4 idEmb4 a b c
          z48WeightNat (excIndex p.1) + z48WeightNat (excIndex p.2) <
            z48WeightNat 0 + z48WeightNat 35) := by
      decide +kernel
    have hsplit := ccdPoly_leading_split (d := 4) (v := 4)
      idEmb4 idEmb4 w (u 0) (v 0) (0, 0, false)
      ht₀_check.1 (fun t ht => ht₀_check.2 t.1 t.2.1 t.2.2 ht)
    obtain ⟨c₀, tail, hc₀, hlead₀, htail₀⟩ := hsplit
    rw [ccdZeroLocus, ← hspan]
    exact krullDim_zeroLocus_le_of_disjoint_leading w (fun j => by
        dsimp only [w, z48WeightNat]; split_ifs <;> omega) u v
      (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => by decide)
      (fun i => ccdPoly 4 4 (q i)) (fun _ => c₀) (fun _ => hc₀)
      (fun i => by rw [Subsingleton.elim i 0]; exact ⟨tail, hlead₀, htail₀⟩)
  · exact expected 4 4

end FormalChemResearch.CoupledCluster.Ordered
