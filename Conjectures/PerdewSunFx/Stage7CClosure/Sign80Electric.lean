import Stage7CClosure.Sign80Groups

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

variable {a U : Box} {t u : ℝ}

theorem electric_term {g : Gaussian} {n : ℕ} (hn : n ≤ 13)
    {p : ℝ} {w : Fin n → ℝ} (h : Model g p n w) (hp : 0 ≤ p)
    (hu : Holds U u) (hd : (mul80 U U).hi.toNat ≤ 2^102) (hg : fits (roundedG g) = true) :
    Includes (evaluate (pack (roundedG g)) (mul80 U U).lo.toNat (mul80 U U).hi.toNat)
      (∑ k, w k * hermiteSingle6 p k.val u) := by
  let f := fun j => s6Pi32 p * ∑ k, w k * (lag k.val).coeff j
  have hc (k) (hk : k < (roundedG g).degree) : Holds ((roundedG g).coeff k) (f k) := by
    simp only [roundedG,tab_eq]
    exact narrow_has (h.2.2 k (lt_of_lt_of_eq hk h.2.1))
  have he : (roundedG g).degree = n := h.2.1
  obtain ⟨hl,hr⟩ := endpoints (hu.mul hu) (mul_self_nonneg _)
  have hv := enclosed hg (he.le.trans hn) hc (narrow_has h.1) hp hl hr hd
  rw [he,← sq] at hv
  have eq : (∑ k, w k * hermiteSingle6 p k.val u) =
      (∑ j : Fin n, f j.val * (p*u^2)^j.val)*Real.exp (-(p*u^2)) := by
    simp only [f,Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hermiteSingle6,s6Pi32,Polynomial.eval_eq_sum_range'
      ((lag_natDegree_le k.val).trans_lt k.isLt),Finset.sum_range,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact hv

theorem electric_group (h : Time a t) (hu : Holds U u)
    (hd : (mul80 U U).hi.toNat ≤ 2^102) (i : Fin 8)
    (hg : (electric (rounded (frame a)) i).all fits = true) :
    Includes (applyAll ((electric (rounded (frame a)) i).map pack)
      (mul80 U U).lo.toNat (mul80 U U).hi.toNat) (rowE t u i) := by
  let m := amplitude blocksE (waves blocksE a)
  have hp : 0 < rateE i := certificate.p_pos i
  have h1 : Model (Phase.direct m i.val) (rateE i) 7 (fun k => matrixE t (ix i.val k.val) 0) := by
    unfold Phase.direct
    simp only [tab_eq]
    refine poly_has (by decide) (gaussian_has i) hp.le ?_
    intro k
    exact amplitude_has blocksE h _ _
  have h2 : Model (reverseCol m a i.val) (rateE i*t^2) 7
      (fun k => matrixE t 0 (ix i.val k.val)) := by
    have hw := (gaussian_has i).mul (h.1.mul h.1)
    rw [← sq] at hw
    unfold reverseCol
    simp only [tab_eq]
    refine poly_has (by decide) hw (by positivity) ?_
    intro k
    exact amplitude_has blocksE h _ _
  simp only [electric,List.all_cons,Bool.and_eq_true,rounded,frame,bankE,cached_eq,tab_eq] at hg
  have he := electric_term (by decide) h1 hp.le hu hd hg.1
  have hr := electric_term (by decide) h2 (by positivity) hu hd hg.2.1
  have hj (j : Fin 8) := electric_term le_rfl (pair_model h i j) (joint_nn _ _ _) hu hd
    (List.all_eq_true.mp hg.2.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  have hs := terms (f := fun j : Fin 8 => roundedG (pair m a i j))
    (v := fun j => ∑ r, pairCoeff t i j r * hermiteSingle6 (joint t i j) r.val u) hj
  simp only [electric,rounded,frame,bankE,cached_eq,tab_eq,List.map_cons,rowE,add_assoc]
  exact he.plus (hr.plus hs)

theorem electric_sum (h : Time a t) (hu : Holds U u)
    (hd : (mul80 U U).hi.toNat ≤ 2^102)
    (hg : ∀ i : Fin 8, (electric (rounded (frame a)) i).all fits = true) :
    Holds (mul80 (unpack (applyAll (build (rounded (frame a))).g.flatten
      (mul80 U U).lo.toNat (mul80 U U).hi.toNat)) U) (gaussian t u) := by
  rw [← rowE_eq]
  exact (groups (f := fun i : Fin 8 => (electric (rounded (frame a)) i).map pack)
    (v := rowE t u) (fun i => electric_group h hu hd i (hg i))).unpack.mul hu

end Stage7C.Sign80.Packed
