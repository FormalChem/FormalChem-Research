module

public import FormalChemResearch.CoupledCluster.Incidence.Orbits
public import FormalChemResearch.CoupledCluster.FiveVirtual

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open MvPolynomial Matrix
open CCSD (krullDim krullDim_mono)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- Formal complete-intersection Krull dimension equality for `Z(5,10)`:
`krullDim (ccdZeroLocus 5 5) = 75`. -/
theorem z510_complete_intersection_krullDim :
    krullDim (ccdZeroLocus 5 5) = 75 := by
  classical
  apply le_antisymm
  · -- Coordinate equivalence `Point 100 ≃ₗ[ℂ] Point (60 + 40)` splitting `(x : Point 60, y : Point 40)`
    let xEmb55 (j : Fin 60) : DoubleExc 5 5 :=
      let p := pair4List ⟨j.val / 10, by omega⟩
      let q := pair5List ⟨j.val % 10, by omega⟩
      (⟨(p.val.1.castSucc, p.val.2.castSucc), p.property⟩, q)
    let yEmb55 (i : Fin 40) : DoubleExc 5 5 :=
      let r : Fin 4 := ⟨3 - i.val / 10, by omega⟩
      let q := pair5List ⟨9 - i.val % 10, by omega⟩
      (⟨(r.castSucc, ⟨4, by decide⟩), r.isLt⟩, q)
    let splitIdx : Fin (60 + 40) ≃ DoubleExc 5 5 :=
      { toFun := fun k =>
          if h : k.val < 60 then xEmb55 ⟨k.val, h⟩
          else yEmb55 ⟨k.val - 60, by omega⟩
        invFun := fun e =>
          if h : e.1.val.2.val < 4 then
            let p : Pair 4 := ⟨(⟨e.1.val.1.val, lt_trans e.1.property h⟩, ⟨e.1.val.2.val, h⟩), e.1.property⟩
            ⟨(xColIdx p e.2).val, by have := (xColIdx p e.2).isLt; omega⟩
          else
            let r : Fin 4 := ⟨e.1.val.1.val, lt_of_lt_of_le e.1.property (Nat.le_of_lt_succ e.1.val.2.isLt)⟩
            ⟨60 + (yRowIdx r e.2).val, by have := (yRowIdx r e.2).isLt; omega⟩
        left_inv := fun k => by
          by_cases hk : k.val < 60
          · simp only [dite_eq_left hk]
            have hlt4 : (xEmb55 ⟨k.val, hk⟩).1.val.2.val < 4 :=
              (pair4List ⟨k.val / 10, by omega⟩).val.2.isLt
            simp only [dite_eq_left hlt4]
            apply Fin.ext
            dsimp only [xColIdx, xEmb55]
            simp only [Fin.val_castSucc]
            have hp : (⟨(⟨(pair4List ⟨k.val / 10, by omega⟩).val.1.val, _⟩,
                ⟨(pair4List ⟨k.val / 10, by omega⟩).val.2.val, _⟩), _⟩ : Pair 4) =
                pair4List ⟨k.val / 10, by omega⟩ := rfl
            have h4 : (pairEquiv4 (pair4List ⟨k.val / 10, by omega⟩)).val = k.val / 10 := by
              rw [← pairEquiv4_symm_eq, Equiv.apply_symm_apply]
            have h5 : (pairEquiv5 (pair5List ⟨k.val % 10, by omega⟩)).val = k.val % 10 := by
              rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
            rw [hp, h4, h5]; omega
          · simp only [dite_eq_right hk]
            have hge4 : ¬ (yEmb55 ⟨k.val - 60, by omega⟩).1.val.2.val < 4 := by
              dsimp only [yEmb55]; omega
            simp only [dite_eq_right hge4]
            apply Fin.ext
            dsimp only [yRowIdx, yEmb55]
            simp only [Fin.val_castSucc]
            have h5 : (pairEquiv5 (pair5List ⟨9 - (k.val - 60) % 10, by omega⟩)).val =
                9 - (k.val - 60) % 10 := by
              rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
            rw [h5]; have := k.isLt; omega
        right_inv := fun e => by
          by_cases h : e.1.val.2.val < 4
          · simp only [dite_eq_left h]
            let p : Pair 4 := ⟨(⟨e.1.val.1.val, lt_trans e.1.property h⟩, ⟨e.1.val.2.val, h⟩), e.1.property⟩
            have hlt60 : (xColIdx p e.2).val < 60 := (xColIdx p e.2).isLt
            change (if h' : (xColIdx p e.2).val < 60 then xEmb55 ⟨(xColIdx p e.2).val, h'⟩
              else yEmb55 ⟨(xColIdx p e.2).val - 60, by omega⟩) = e
            rw [dite_eq_left hlt60]
            have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 e.2).isLt
            have hdiv : (⟨(xColIdx p e.2).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            have hmod : (⟨(xColIdx p e.2).val % 10, by omega⟩ : Fin 10) = pairEquiv5 e.2 :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
            · dsimp only [xEmb55]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]; rfl
            · dsimp only [xEmb55]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]; rfl
            · dsimp only [xEmb55]; rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
          · simp only [dite_eq_right h]
            let r : Fin 4 := ⟨e.1.val.1.val, lt_of_lt_of_le e.1.property (Nat.le_of_lt_succ e.1.val.2.isLt)⟩
            have hge60 : ¬ 60 + (yRowIdx r e.2).val < 60 := by omega
            change (if h' : 60 + (yRowIdx r e.2).val < 60 then xEmb55 ⟨60 + (yRowIdx r e.2).val, h'⟩
              else yEmb55 ⟨60 + (yRowIdx r e.2).val - 60, by have := (yRowIdx r e.2).isLt; omega⟩) = e
            rw [dite_eq_right hge60]
            have hr := r.isLt; have hq := (pairEquiv5 e.2).isLt
            have hmod : (⟨9 - (60 + (yRowIdx r e.2).val - 60) % 10, by omega⟩ : Fin 10) = pairEquiv5 e.2 :=
              Fin.ext (by dsimp only [yRowIdx]; omega)
            refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
            · dsimp only [yEmb55]; apply Fin.ext; simp only [Fin.val_castSucc]; dsimp only [yRowIdx, r] at hr ⊢; omega
            · dsimp only [yEmb55]; apply Fin.ext; change 4 = e.1.val.2.val; have := e.1.val.2.isLt; omega
            · dsimp only [yEmb55]; rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply] }
    let coordEquiv : Point (Nat.choose 5 2 * Nat.choose 5 2) ≃ₗ[ℂ] Point (60 + 40) :=
      { toFun := fun z k => z (excIndexEquiv 5 5 (splitIdx k))
        invFun := fun w j => w (splitIdx.symm ((excIndexEquiv 5 5).symm j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun z => by funext j; simp
        right_inv := fun w => by funext k; simp }
    -- Bilinear matrix `M510 (x : Point 60) : Matrix (Fin 20) (Fin 40) ℂ`
    let M510 (x : Point 60) : Matrix (Fin 20) (Fin 40) ℂ :=
      Matrix.of fun m i =>
        ∑ j : Fin 60, x j *
          (invSign4 ⟨m.val / 5, by omega⟩ ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 ⟨m.val % 5, by omega⟩
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)
    -- Show `coordEquiv '' ccdZeroLocus 5 5 ⊆ linearFiber (ccdZeroLocus 4 5) M510`
    have hsub_fib : coordEquiv '' ccdZeroLocus 5 5 ⊆
        linearFiber (ccdZeroLocus 4 5 : Set (Point 60)) M510 := by
      rintro w ⟨z, hz, rfl⟩
      let x : Point 60 := fun j => coordEquiv z (Fin.castAdd 40 j)
      let y : Point 40 := fun i => coordEquiv z (Fin.natAdd 60 i)
      have happ : Fin.append x y = coordEquiv z := by
        funext k; cases k using Fin.addCases with
        | left j => rw [Fin.append_left]
        | right i => rw [Fin.append_right]
      -- Base `x ∈ ccdZeroLocus 4 5`
      have hx_base : (x : Point (Nat.choose 4 2 * Nat.choose 5 2)) ∈ ccdZeroLocus 4 5 := by
        let x45 : Point (Nat.choose 4 2 * Nat.choose 5 2) := x
        change x45 ∈ ccdZeroLocus 4 5
        rw [mem_ccdZeroLocus_iff] at hz ⊢
        rintro ⟨hq, vq⟩
        have hq_eq : hq = quadOfEmb idEmb4 := by
          apply Subtype.ext
          exact (Finset.eq_univ_of_card hq.val hq.property).trans
            (Finset.eq_univ_of_card _ (quadOfEmb idEmb4).property).symm
        let V : Fin 4 ↪o Fin 5 := vq.val.orderEmbOfFin vq.property
        have hvq_eq : vq = quadOfEmb V := by
          apply Subtype.ext
          simp [quadOfEmb, V]
        rw [hq_eq, hvq_eq]
        let baseH : Fin 4 ↪o Fin 5 := Fin.castLEOrderEmb (by decide)
        have hbase_eval : MvPolynomial.eval z (ccdPoly 5 5 (quadOfEmb baseH, quadOfEmb V)) = 0 := by
          rw [ccdPoly, eval_rename]; exact hz (quadOfEmb baseH, quadOfEmb V)
        rw [← eval_rename (excIndexEquiv 4 5),
          show MvPolynomial.rename (excIndexEquiv 4 5) (ccdQuad ℂ 4 5 (quadOfEmb idEmb4, quadOfEmb V)) =
            ccdPoly 4 5 (quadOfEmb idEmb4, quadOfEmb V) from rfl,
          ccdPoly_eq_sum_terms]
        rw [ccdPoly_eq_sum_terms] at hbase_eval
        rw [← hbase_eval, map_sum, map_sum]
        apply Finset.sum_congr rfl; intro t _
        have hqf (e : DoubleExc 4 5) :
            x45 (excIndexEquiv 4 5 e) =
              z (excIndexEquiv 5 5 (⟨(e.1.val.1.castSucc, e.1.val.2.castSucc), e.1.property⟩, e.2)) := by
          let j : Fin 60 := ⟨(excIndexEquiv 4 5 e).val, (excIndexEquiv 4 5 e).isLt⟩
          have hsp : splitIdx (Fin.castAdd 40 j) =
              (⟨(e.1.val.1.castSucc, e.1.val.2.castSucc), e.1.property⟩, e.2) := by
            have hlt60 : (Fin.castAdd 40 j).val < 60 := j.isLt
            simp only [splitIdx, Equiv.coe_fn_mk, dite_eq_left hlt60, xEmb55]
            have hval : j.val = pairOrdinal 4 e.1 * 10 + pairOrdinal 5 e.2 := by
              rfl
            have h1 : pairOrdinal 4 e.1 < 6 := (show ∀ p : Pair 4, pairOrdinal 4 p < 6 by decide +kernel) e.1
            have h2 : pairOrdinal 5 e.2 < 10 := (show ∀ p : Pair 5, pairOrdinal 5 p < 10 by decide +kernel) e.2
            have hdiv : (⟨j.val / 10, by omega⟩ : Fin 6) = pairEquiv4 e.1 :=
              Fin.ext (by dsimp only; rw [pairEquiv4_val]; omega)
            have hmod : (⟨j.val % 10, by omega⟩ : Fin 10) = pairEquiv5 e.2 :=
              Fin.ext (by dsimp only; rw [pairEquiv5_val]; omega)
            refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
            · simp only [Fin.val_castAdd]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
            · simp only [Fin.val_castAdd]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
            · simp only [Fin.val_castAdd]; rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
          change coordEquiv z (Fin.castAdd 40 j) = z (excIndexEquiv 5 5 _)
          simp only [coordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hsp]
        have hpair :
            (quadFactors baseH V t.1 t.2.1 t.2.2).1 =
              (⟨((quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.1.val.1.castSucc,
                 (quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.1.val.2.castSucc),
                (quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.1.property⟩,
               (quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.2) ∧
            (quadFactors baseH V t.1 t.2.1 t.2.2).2 =
              (⟨((quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.1.val.1.castSucc,
                 (quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.1.val.2.castSucc),
                (quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.1.property⟩,
               (quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.2) := by
          rcases t with ⟨a, b, c⟩
          cases c <;> constructor <;> rfl
        dsimp only [ccdPolyTerm]
        split_ifs
        · simp only [map_neg, map_mul, eval_X, hpair.1, hpair.2, hqf]
        · simp only [map_mul, eval_X, hpair.1, hpair.2, hqf]
      refine ⟨x, hx_base, y, ?_, happ⟩
      -- Mixed quadrics `M510 x *ᵥ y = 0`
      funext m
      let h0 : Fin 4 := ⟨m.val / 5, by omega⟩
      let v0 : Fin 5 := ⟨m.val % 5, by omega⟩
      let hEmb : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb h0.castSucc
      let vEmb : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb v0
      have hquad0 : MvPolynomial.eval (z ∘ excIndexEquiv 5 5)
          (ccdQuad ℂ 5 5 (quadOfEmb hEmb, quadOfEmb vEmb)) = 0 :=
        (mem_ccdZeroLocus_iff z).mp hz (quadOfEmb hEmb, quadOfEmb vEmb)
      -- Show `(M510 x *ᵥ y) m = (-1)^(h0 + v0) * eval (z ∘ excIndexEquiv 5 5) (ccdQuad ℂ 5 5 (quadOfEmb hEmb, quadOfEmb vEmb))`
      have hmatch : (M510 x *ᵥ y) m =
          (if (h0.val + v0.val) % 2 = 1 then (-1 : ℂ) else 1) *
            MvPolynomial.eval (z ∘ excIndexEquiv 5 5)
              (ccdQuad ℂ 5 5 (quadOfEmb hEmb, quadOfEmb vEmb)) := by
        rw [← eval_rename (excIndexEquiv 5 5),
          show MvPolynomial.rename (excIndexEquiv 5 5) (ccdQuad ℂ 5 5 (quadOfEmb hEmb, quadOfEmb vEmb)) =
            ccdPoly 5 5 (quadOfEmb hEmb, quadOfEmb vEmb) from rfl,
          ccdPoly_eq_sum_terms]
        -- Helper: for each `(a, b, c)`, evaluate `ccdPolyTerm hEmb vEmb (a, b, c)` at `z` in terms of `x` and `y`
        let firstPair : Fin 3 → Pair 4 :=
          ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩]
        let secondPair : Fin 3 → Pair 4 :=
          ![⟨(2, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 2), by decide⟩]
        let embedPair {n : ℕ} (f : Fin 4 ↪o Fin n) (p : Pair 4) : Pair n :=
          ⟨(f p.val.1, f p.val.2), f.strictMono p.property⟩
        let holePair (h0 : Fin 4) (a : Fin 3) : Fin 4 × Fin 6 :=
          let H := Fin.succAboveOrderEmb h0.castSucc
          let p1 := embedPair H (firstPair a)
          let p2 := embedPair H (secondPair a)
          if h : p1.val.2.val < 4 then
            let p1' : Pair 4 := ⟨(⟨p1.val.1.val, lt_trans p1.property h⟩, ⟨p1.val.2.val, h⟩), p1.property⟩
            (⟨p2.val.1.val, lt_of_lt_of_le p2.property (Nat.le_of_lt_succ p2.val.2.isLt)⟩,
             ⟨pairOrdinal 4 p1', (show ∀ p : Pair 4, pairOrdinal 4 p < 6 by decide +kernel) p1'⟩)
          else
            have hp2lt : p2.val.2.val < 4 := by
              have hlt : ∀ (h0 : Fin 4) (a : Fin 3),
                let H := Fin.succAboveOrderEmb h0.castSucc
                (embedPair H (firstPair a)).val.2.val < 4 ∨ (embedPair H (secondPair a)).val.2.val < 4 := by
                decide +kernel
              exact (hlt h0 a).resolve_left h
            let p2' : Pair 4 := ⟨(⟨p2.val.1.val, lt_trans p2.property hp2lt⟩, ⟨p2.val.2.val, hp2lt⟩), p2.property⟩
            (⟨p1.val.1.val, lt_of_lt_of_le p1.property (Nat.le_of_lt_succ p1.val.2.isLt)⟩,
             ⟨pairOrdinal 4 p2', (show ∀ p : Pair 4, pairOrdinal 4 p < 6 by decide +kernel) p2'⟩)
        let virtPairSw (v0 : Fin 5) (sw : Bool) (b : Fin 3) (c : Bool) : Fin 10 × Fin 10 :=
          let V := Fin.succAboveOrderEmb v0
          let p1 := embedPair V (if c then secondPair b else firstPair b)
          let p2 := embedPair V (if c then firstPair b else secondPair b)
          if sw then
            (⟨pairOrdinal 5 p2, (show ∀ p : Pair 5, pairOrdinal 5 p < 10 by decide +kernel) p2⟩,
             ⟨pairOrdinal 5 p1, (show ∀ p : Pair 5, pairOrdinal 5 p < 10 by decide +kernel) p1⟩)
          else
            (⟨pairOrdinal 5 p1, (show ∀ p : Pair 5, pairOrdinal 5 p < 10 by decide +kernel) p1⟩,
             ⟨pairOrdinal 5 p2, (show ∀ p : Pair 5, pairOrdinal 5 p < 10 by decide +kernel) p2⟩)
        let holeSw (h0 : Fin 4) (a : Fin 3) : Bool :=
          decide ((embedPair (Fin.succAboveOrderEmb h0.castSucc) (firstPair a)).val.2.val < 4)
        let virtPair (v0 : Fin 5) (h0 : Fin 4) (a b : Fin 3) (c : Bool) : Fin 10 × Fin 10 :=
          virtPairSw v0 (holeSw h0 a) b c
        have hterm_eval (a b : Fin 3) (c : Bool) :
            let hp := holePair h0 a
            let vp := virtPair v0 h0 a b c
            let i : Fin 40 := ⟨10 * (3 - hp.1.val) + (9 - vp.1.val), by have := hp.1.isLt; have := vp.1.isLt; omega⟩
            let j : Fin 60 := ⟨10 * hp.2.val + vp.2.val, by have := hp.2.isLt; have := vp.2.isLt; omega⟩
            MvPolynomial.eval z (ccdPolyTerm hEmb vEmb (a, b, c)) =
              (if (decide (a = 1) ^^ decide (b = 1)) = true then (-1 : ℂ) else 1) * x j * y i := by
          dsimp only [ccdPolyTerm]
          have hfactors :
              let hp := holePair h0 a
              let vp := virtPair v0 h0 a b c
              let i : Fin 40 := ⟨10 * (3 - hp.1.val) + (9 - vp.1.val), by have := hp.1.isLt; have := vp.1.isLt; omega⟩
              let j : Fin 60 := ⟨10 * hp.2.val + vp.2.val, by have := hp.2.isLt; have := vp.2.isLt; omega⟩
              ((quadFactors hEmb vEmb a b c).1 = xEmb55 j ∧ (quadFactors hEmb vEmb a b c).2 = yEmb55 i) ∨
              ((quadFactors hEmb vEmb a b c).1 = yEmb55 i ∧ (quadFactors hEmb vEmb a b c).2 = xEmb55 j) := by
            have hall : ∀ (h0 : Fin 4) (v0 : Fin 5) (a b : Fin 3) (c : Bool),
                let H := Fin.succAboveOrderEmb h0.castSucc
                let V := Fin.succAboveOrderEmb v0
                let hp := holePair h0 a
                let vp := virtPair v0 h0 a b c
                let i : Fin 40 := ⟨10 * (3 - hp.1.val) + (9 - vp.1.val), by have := hp.1.isLt; have := vp.1.isLt; omega⟩
                let j : Fin 60 := ⟨10 * hp.2.val + vp.2.val, by have := hp.2.isLt; have := vp.2.isLt; omega⟩
                ((quadFactors H V a b c).1 = xEmb55 j ∧ (quadFactors H V a b c).2 = yEmb55 i) ∨
                ((quadFactors H V a b c).1 = yEmb55 i ∧ (quadFactors H V a b c).2 = xEmb55 j) := by
              decide +kernel
            exact hall h0 v0 a b c
          have hxz (j : Fin 60) : z (excIndexEquiv 5 5 (xEmb55 j)) = x j := by
            have hsp : splitIdx (Fin.castAdd 40 j) = xEmb55 j := by
              have hlt : (Fin.castAdd 40 j).val < 60 := j.isLt
              simp only [splitIdx, Equiv.coe_fn_mk, dite_eq_left hlt]; rfl
            change z (excIndexEquiv 5 5 (xEmb55 j)) = z (excIndexEquiv 5 5 (splitIdx (Fin.castAdd 40 j)))
            rw [hsp]
          have hyz (i : Fin 40) : z (excIndexEquiv 5 5 (yEmb55 i)) = y i := by
            have hsp : splitIdx (Fin.natAdd 60 i) = yEmb55 i := by
              have hge : ¬ (Fin.natAdd 60 i).val < 60 := by simp [Fin.natAdd]
              simp only [splitIdx, Equiv.coe_fn_mk, dite_eq_right hge]
              congr 1; exact Fin.ext (by dsimp only [Fin.natAdd]; omega)
            change z (excIndexEquiv 5 5 (yEmb55 i)) = z (excIndexEquiv 5 5 (splitIdx (Fin.natAdd 60 i)))
            rw [hsp]
          rcases hfactors with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · split_ifs <;> simp only [map_neg, map_mul, eval_X, h1, h2, hxz, hyz] <;> ring
          · split_ifs <;> simp only [map_neg, map_mul, eval_X, h1, h2, hxz, hyz] <;> ring
        -- Factor the `M510 x *ᵥ y` sum over `(i, j)` into hole `(ih, jh)` × virtual `(iv, jv)`!
        let fHole (h0 : Fin 4) (a : Fin 3) : Fin 4 × Fin 6 :=
          let hp := holePair h0 a
          (⟨3 - hp.1.val, by omega⟩, hp.2)
        have hfHole_inj : ∀ (h0 : Fin 4) (a₁ a₂ : Fin 3), fHole h0 a₁ = fHole h0 a₂ → a₁ = a₂ := by
          decide +kernel
        have hfHole_val : ∀ (h0 : Fin 4) (a : Fin 3),
            let p := fHole h0 a
            invSign4 h0 ⟨3 - p.1.val, by omega⟩ (pair4List p.2).val.1 (pair4List p.2).val.2 =
            (if h0.val % 2 = 1 then -1 else 1) * (if a = 1 then -1 else 1) := by decide +kernel
        have hfHole_supp : ∀ (h0 ih : Fin 4) (jh : Fin 6),
            invSign4 h0 ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 ≠ 0 →
            ∃ a : Fin 3, fHole h0 a = (ih, jh) := by decide +kernel
        let fVirtSw (v0 : Fin 5) (sw : Bool) (b : Fin 3) (c : Bool) : Fin 10 × Fin 10 :=
          let vp := virtPairSw v0 sw b c
          (⟨9 - vp.1.val, by omega⟩, vp.2)
        have hfVirt_inj : ∀ (v0 : Fin 5) (sw : Bool) (b₁ b₂ : Fin 3) (c₁ c₂ : Bool),
            fVirtSw v0 sw b₁ c₁ = fVirtSw v0 sw b₂ c₂ → b₁ = b₂ ∧ c₁ = c₂ := by decide +kernel
        have hfVirt_val : ∀ (v0 : Fin 5) (sw : Bool) (b : Fin 3) (c : Bool),
            let q := fVirtSw v0 sw b c
            invSign5 v0 (pair5List ⟨9 - q.1.val, by omega⟩).val.1 (pair5List ⟨9 - q.1.val, by omega⟩).val.2
              (pair5List q.2).val.1 (pair5List q.2).val.2 =
            (if v0.val % 2 = 1 then -1 else 1) * (if b = 1 then -1 else 1) := by decide +kernel
        have hfVirt_supp : ∀ (v0 : Fin 5) (sw : Bool) (iv jv : Fin 10),
            invSign5 v0 (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
              (pair5List jv).val.1 (pair5List jv).val.2 ≠ 0 →
            ∃ b : Fin 3, ∃ c : Bool, fVirtSw v0 sw b c = (iv, jv) := by decide +kernel
        -- Rewrite LHS `(M510 x *ᵥ y) m` as sum over `ih, jh, iv, jv`
        let e40 : Fin 4 × Fin 10 ≃ Fin 40 :=
          { toFun := fun ⟨ih, iv⟩ => ⟨10 * ih.val + iv.val, by have := ih.isLt; have := iv.isLt; omega⟩
            invFun := fun i => (⟨i.val / 10, by omega⟩, ⟨i.val % 10, by omega⟩)
            left_inv := fun ⟨ih, iv⟩ => Prod.ext (Fin.ext (by dsimp only; have := iv.isLt; omega))
              (Fin.ext (by dsimp only; have := iv.isLt; omega))
            right_inv := fun i => Fin.ext (by dsimp only; omega) }
        let e60 : Fin 6 × Fin 10 ≃ Fin 60 :=
          { toFun := fun ⟨jh, jv⟩ => ⟨10 * jh.val + jv.val, by have := jh.isLt; have := jv.isLt; omega⟩
            invFun := fun j => (⟨j.val / 10, by omega⟩, ⟨j.val % 10, by omega⟩)
            left_inv := fun ⟨jh, jv⟩ => Prod.ext (Fin.ext (by dsimp only; have := jv.isLt; omega))
              (Fin.ext (by dsimp only; have := jv.isLt; omega))
            right_inv := fun j => Fin.ext (by dsimp only; omega) }
        have hlhs_exp : (M510 x *ᵥ y) m =
            ∑ ih : Fin 4, ∑ jh : Fin 6,
              (invSign4 h0 ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 : ℂ) *
              (∑ iv : Fin 10, ∑ jv : Fin 10,
                (invSign5 v0 (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
                  (pair5List jv).val.1 (pair5List jv).val.2 : ℂ) *
                x (e60 (jh, jv)) * y (e40 (ih, iv))) := by
          simp only [Matrix.mulVec, dotProduct, M510, Matrix.of_apply, Finset.sum_mul]
          rw [← e40.sum_comp, Fintype.sum_prod_type]
          simp_rw [← e60.sum_comp, Fintype.sum_prod_type]
          have h40_div (ih : Fin 4) (iv : Fin 10) : (⟨(e40 (ih, iv)).val / 10, by omega⟩ : Fin 4) = ih :=
            Fin.ext (by dsimp only [e40, Equiv.coe_fn_mk]; have := iv.isLt; omega)
          have h40_mod (ih : Fin 4) (iv : Fin 10) : (⟨(e40 (ih, iv)).val % 10, by omega⟩ : Fin 10) = iv :=
            Fin.ext (by dsimp only [e40, Equiv.coe_fn_mk]; have := iv.isLt; omega)
          have h60_div (jh : Fin 6) (jv : Fin 10) : (⟨(e60 (jh, jv)).val / 10, by omega⟩ : Fin 6) = jh :=
            Fin.ext (by dsimp only [e60, Equiv.coe_fn_mk]; have := jv.isLt; omega)
          have h60_mod (jh : Fin 6) (jv : Fin 10) : (⟨(e60 (jh, jv)).val % 10, by omega⟩ : Fin 10) = jv :=
            Fin.ext (by dsimp only [e60, Equiv.coe_fn_mk]; have := jv.isLt; omega)
          apply Finset.sum_congr rfl; intro ih _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro jh _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro iv _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro jv _
          have hd40 : (e40 (ih, iv)).val / 10 = ih.val := congrArg Fin.val (h40_div ih iv)
          have hm40 : (e40 (ih, iv)).val % 10 = iv.val := congrArg Fin.val (h40_mod ih iv)
          have hd60 : (e60 (jh, jv)).val / 10 = jh.val := congrArg Fin.val (h60_div jh jv)
          have hm60 : (e60 (jh, jv)).val % 10 = jv.val := congrArg Fin.val (h60_mod jh jv)
          simp only [hd40, hm40, hd60, hm60]
          ring
        rw [hlhs_exp, map_sum, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        -- Collapse the outer `Fin 4 × Fin 6` sum to the 3 terms `a : Fin 3`
        rw [← Fintype.sum_prod_type']
        let S3 : Finset (Fin 4 × Fin 6) := Finset.univ.image (fHole h0)
        rw [← Finset.sum_subset (Finset.subset_univ S3)]
        · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hfHole_inj h0 a₁ a₂ h), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          -- Collapse the inner `Fin 10 × Fin 10` sum to the 6 terms `(b, c) : Fin 3 × Bool`
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          let S6 : Finset (Fin 10 × Fin 10) := Finset.univ.image (fun bc : Fin 3 × Bool => fVirtSw v0 (holeSw h0 a) bc.1 bc.2)
          rw [← Finset.sum_subset (Finset.subset_univ S6)]
          · rw [Finset.sum_image (by
              rintro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ h
              have ⟨hb, hc⟩ := hfVirt_inj v0 (holeSw h0 a) b₁ b₂ c₁ c₂ h
              exact Prod.ext hb hc)]
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; rintro ⟨b, c⟩ _
            have hvH := congrArg (Int.cast : ℤ → ℂ) (hfHole_val h0 a)
            have hvV := congrArg (Int.cast : ℤ → ℂ) (hfVirt_val v0 (holeSw h0 a) b c)
            simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hvH hvV
            have hte := hterm_eval a b c
            dsimp only at hte
            rw [hvH, hvV, hte]
            have h60_eq : e60 ((fHole h0 a).2, (fVirtSw v0 (holeSw h0 a) b c).2) =
                ⟨10 * (holePair h0 a).2.val + (virtPair v0 h0 a b c).2.val,
                  by have := (holePair h0 a).2.isLt; have := (virtPair v0 h0 a b c).2.isLt; omega⟩ := rfl
            have h40_eq : e40 ((fHole h0 a).1, (fVirtSw v0 (holeSw h0 a) b c).1) =
                ⟨10 * (3 - (holePair h0 a).1.val) + (9 - (virtPair v0 h0 a b c).1.val),
                  by have := (holePair h0 a).1.isLt; have := (virtPair v0 h0 a b c).1.isLt; omega⟩ := rfl
            rw [h60_eq, h40_eq]
            have hsgn_eq :
                ((if h0.val % 2 = 1 then (-1 : ℂ) else 1) * (if a = 1 then -1 else 1)) *
                ((if v0.val % 2 = 1 then (-1 : ℂ) else 1) * (if b = 1 then -1 else 1)) =
                (if (h0.val + v0.val) % 2 = 1 then (-1 : ℂ) else 1) *
                (if (decide (a = 1) ^^ decide (b = 1)) = true then (-1 : ℂ) else 1) := by
              have hmod : (h0.val + v0.val) % 2 = 1 ↔ ¬ (h0.val % 2 = 1 ↔ v0.val % 2 = 1) := by omega
              by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
                by_cases hh : h0.val % 2 = 1 <;> by_cases hv : v0.val % 2 = 1 <;>
                simp [hmod, ha, hb, hh, hv]
            linear_combination hsgn_eq * (x ⟨10 * (holePair h0 a).2.val + (virtPair v0 h0 a b c).2.val, _⟩ *
              y ⟨10 * (3 - (holePair h0 a).1.val) + (9 - (virtPair v0 h0 a b c).1.val), _⟩)
          · rintro ⟨iv, jv⟩ _ hnot
            have hz : invSign5 v0 (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
                (pair5List jv).val.1 (pair5List jv).val.2 = 0 := by
              by_contra hne
              obtain ⟨b, c, hbc⟩ := hfVirt_supp v0 (holeSw h0 a) iv jv hne
              exact hnot (Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, hbc⟩)
            rw [hz, Int.cast_zero, zero_mul, zero_mul]
        · rintro ⟨ih, jh⟩ _ hnot
          have hz : invSign4 h0 ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 = 0 := by
            by_contra hne
            obtain ⟨a, ha⟩ := hfHole_supp h0 ih jh hne
            exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          rw [hz, Int.cast_zero, zero_mul]
      rw [hmatch, hquad0, mul_zero]; rfl
    -- Build the incidence cone `I_cone ⊆ Point (60 + 20)` and bound its dimension `≤ 55`
    let I_cone : Set (Point (60 + 20)) :=
      {z | let x : Point 60 := fun j => z (Fin.castAdd 20 j)
           let α : Point 20 := fun m => z (Fin.natAdd 60 m)
           α ≠ 0 ∧ (M510 x)ᵀ *ᵥ α = 0}
    let flip60_20 : Point (60 + 20) ≃ₗ[ℂ] Point (20 + 60) :=
      { toFun := fun z => Fin.append (fun m : Fin 20 => z (Fin.natAdd 60 m))
                                     (fun j : Fin 60 => z (Fin.castAdd 20 j))
        invFun := fun w => Fin.append (fun j : Fin 60 => w (Fin.natAdd 20 j))
                                      (fun m : Fin 20 => w (Fin.castAdd 60 m))
        map_add' := fun a b => by funext k; cases k using Fin.addCases <;> simp
        map_smul' := fun c a => by funext k; cases k using Fin.addCases <;> simp
        left_inv := fun z => by funext k; cases k using Fin.addCases <;> simp
        right_inv := fun w => by funext k; cases k using Fin.addCases <;> simp }
    have hflip_sub : flip60_20 '' I_cone ⊆ linearFiber {α : Point 20 | α ≠ 0} w510Matrix := by
      rintro w ⟨z, ⟨hα0, hmul⟩, rfl⟩
      let x : Point 60 := fun j => z (Fin.castAdd 20 j)
      let α : Point 20 := fun m => z (Fin.natAdd 60 m)
      refine ⟨α, hα0, x, ?_, rfl⟩
      funext i
      have hi := congrFun hmul i
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct, w510Matrix, M510, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul]
      let e20 : Fin 4 × Fin 5 ≃ Fin 20 :=
        { toFun := fun ⟨h0, v0⟩ => ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩
          invFun := fun m => (⟨m.val / 5, by omega⟩, ⟨m.val % 5, by omega⟩)
          left_inv := fun ⟨h0, v0⟩ => Prod.ext (Fin.ext (by dsimp only; have := v0.isLt; omega))
            (Fin.ext (by dsimp only; have := v0.isLt; omega))
          right_inv := fun m => Fin.ext (by dsimp only; omega) }
      symm
      rw [← e20.sum_comp, Fintype.sum_prod_type]
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)) (t := Finset.univ (α := Fin 60))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro h0 _
      apply Finset.sum_congr rfl; intro v0 _
      have hdiv : (e20 (h0, v0)).val / 5 = h0.val := by dsimp only [e20, Equiv.coe_fn_mk]; have := v0.isLt; omega
      have hmod : (e20 (h0, v0)).val % 5 = v0.val := by dsimp only [e20, Equiv.coe_fn_mk]; have := v0.isLt; omega
      simp only [hdiv, hmod, Fin.eta]
      dsimp only [x, α, e20, Equiv.coe_fn_mk]
      ring
    -- Stratify `α ≠ 0` by `4 × 5` matrix rank `r ∈ {1, 2, 3, 4}`
    let orbSet (r : Fin 4) : Set (Point 20) :=
      {α : Point 20 | ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ),
        P.det ≠ 0 ∧ Q.det ≠ 0 ∧ Pᵀ * mat45 α * Q = stdMat45 (r.val + 1)}
    have hw510_poly : ∀ (i : Fin 40) (j : Fin 60), ∃ p : Poly 20,
        ∀ α, MvPolynomial.eval α p = w510Matrix α i j := by
      intro i j
      refine ⟨∑ h0 : Fin 4, ∑ v0 : Fin 5,
        X ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
        C ((invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
           (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)), ?_⟩
      intro α
      simp only [map_sum, map_mul, eval_X, eval_C, w510Matrix, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro h0 _; apply Finset.sum_congr rfl; intro v0 _; ring
    have hK_bound : krullDim I_cone ≤ 55 := by
      rw [← krullDim_linearEquiv_image flip60_20 I_cone]
      apply (krullDim_mono hflip_sub).trans
      apply krullDim_cover (fun r : Fin 4 => linearFiber (orbSet r) w510Matrix)
      · rintro _ ⟨α, hα0, x, hx, rfl⟩
        obtain ⟨P, Q, r, hP, hQ, hr4, hcongr⟩ := exists_rect45_normal_form (mat45 α)
        have hrpos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          subst hr0
          have hstd0 : stdMat45 0 = 0 := by ext i j; simp [stdMat45]
          rw [hstd0] at hcongr
          have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
          have hm0 : mat45 α = 0 := by
            calc
              mat45 α = (Pᵀ⁻¹ * Pᵀ) * mat45 α * (Q * Q⁻¹) := by
                rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
                  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), Matrix.one_mul, Matrix.mul_one]
              _ = Pᵀ⁻¹ * (Pᵀ * mat45 α * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hcongr, Matrix.mul_zero, Matrix.zero_mul]
          apply hα0; funext m
          have hm := congrFun (congrFun hm0 ⟨m.val / 5, by omega⟩) ⟨m.val % 5, by omega⟩
          simp only [mat45, Matrix.of_apply, Matrix.zero_apply] at hm
          have hidx : (⟨5 * (m.val / 5) + m.val % 5, by omega⟩ : Fin 20) = m :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at hm
        exact ⟨⟨r - 1, by omega⟩, α, ⟨P, Q, hP, hQ, by rwa [show r - 1 + 1 = r by omega]⟩, x, hx, rfl⟩
      · intro r
        have hrank_orb : ∀ α ∈ orbSet r, z510OrbitRankLower r ≤ (w510Matrix α).rank := by
          rintro α ⟨P, Q, hP, hQ, hcongr⟩
          apply (w510Matrix_std_rank r).trans
          have hcongr' : Pᵀ * mat45 α * Q = mat45 (stdMat45Alpha (r.val + 1)) := by
            rw [hcongr, mat45_stdMat45Alpha]
          exact (w510Matrix_rank_congr P Q hP hQ α (stdMat45Alpha (r.val + 1)) hcongr').le
        have hfib := linear_fiber_krullDim_le (orbSet r) w510Matrix hw510_poly
          (d := 60 - z510OrbitRankLower r) (Nat.sub_le _ _) (fun α hα => by
            have := hrank_orb α hα
            omega)
        fin_cases r
        · dsimp only at hfib ⊢
          have hdim : krullDim (orbSet ⟨0, by decide⟩) ≤ 9 := rect45_rank_krullDim_le 1 (by omega)
          have hrk : z510OrbitRankLower ⟨0, by decide⟩ = 18 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim (orbSet ⟨1, by decide⟩) ≤ 18 := rect45_rank_krullDim_le 2 (by omega)
          have hrk : z510OrbitRankLower ⟨1, by decide⟩ = 27 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim (orbSet ⟨2, by decide⟩) ≤ 20 := krullDim_le_ambient 20 _
          have hrk : z510OrbitRankLower ⟨2, by decide⟩ = 34 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim (orbSet ⟨3, by decide⟩) ≤ 20 := krullDim_le_ambient 20 _
          have hrk : z510OrbitRankLower ⟨3, by decide⟩ = 40 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
    have hM510_poly : ∀ (m : Fin 20) (i : Fin 40), ∃ p : Poly 60,
        ∀ x, MvPolynomial.eval x p = M510 x m i := by
      intro m i
      refine ⟨∑ j : Fin 60, X j *
        C ((invSign4 ⟨m.val / 5, by omega⟩ ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
           (invSign5 ⟨m.val % 5, by omega⟩
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)), ?_⟩
      intro x
      simp only [map_sum, map_mul, eval_X, eval_C, M510, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro j _; ring
    have hmain := linear_fiber_corank_bound (n := 60) (m := 40) (q := 20) (K := 55) (by omega)
      (ccdZeroLocus 4 5 : Set (Point 60)) M510 hM510_poly I_cone (fun x _ α hα0 hmul => ⟨by simpa using hα0, by
        simpa [I_cone] using hmul⟩) hK_bound
    have hbase55 : krullDim (ccdZeroLocus 4 5 : Set (Point 60)) = 55 :=
      z49_complete_intersection_krullDim
    have hle75 : krullDim (linearFiber (ccdZeroLocus 4 5 : Set (Point 60)) M510) ≤ 75 := by
      exact hmain.trans (max_le (Nat.add_le_add_right hbase55.le 20) le_rfl)
    change krullDim (ccdZeroLocus 5 5) ≤ 75
    rw [← krullDim_linearEquiv_image coordEquiv (ccdZeroLocus 5 5)]
    exact (krullDim_mono hsub_fib).trans hle75
  · exact expected 5 5

end FormalChemResearch.CoupledCluster.Ordered.Incidence
