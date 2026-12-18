import BoundaryTail
import BoundaryTailData
namespace RefinedBMV.AllNCubic
open SparseTerm BoundaryTable
noncomputable section

private theorem falling_eq (n d : ℕ) : falling n d = n.descFactorial d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [falling,Nat.descFactorial_succ,ih]

private theorem loss_cast (t : SparseTerm) : ((lossQ t:ℚ):ℝ) = baseLoss t.pow.rate t.pow.step t.pow.gap := by
  simp [lossQ,baseLoss]

private theorem rho_cast (t : SparseTerm) : ((rhoQ t:ℚ):ℝ) = tailRatio t.pow.rate t.pow.step t.pow.gap := by
  simp [rhoQ,tailRatio,loss_cast]

private theorem cap_cast (t : SparseTerm) : ((capQ t:ℚ):ℝ) =
    (1/36:ℝ)^t.pow.eps * momentRatio 400 t.pow.rate t.pow.step t.pow.gap := by
  by_cases h : t.pow.gap ≤ 6 <;> simp [capQ,momentRatio,h,falling_eq,rho_cast,mul_assoc]

private theorem charge_sum : (squareTerms.map charge).sum < 72000000 := by
  simp only [squareTerms,List.map_append,List.sum_append]
  rw [charge_block0, charge_block1, charge_block2, charge_block3, charge_block4, charge_block5, charge_block6, charge_block7, charge_block8, charge_block9, charge_block10, charge_block11, charge_block12, charge_block13, charge_block14, charge_block15, charge_block16, charge_block17, charge_block18, charge_block19, charge_block20, charge_block21, charge_block22, charge_block23, charge_block24, charge_block25, charge_block26, charge_block27, charge_block28, charge_block29, charge_block30, charge_block31, charge_block32, charge_block33, charge_block34, charge_block35, charge_block36]
  decide +kernel

private theorem term_guard (t : SparseTerm) (ht : t ∈ squareTerms) :
    t.pow.eps ≤ t.pow.gap ∧ t.pow.gap ≤ 400 ∧
    0 < 21-(t.pow.rate:ℝ)/3-((t.pow.step:ℝ)+t.pow.gap)/36 ∧
    (t.coeff < 0 → 0 ≤ baseLoss t.pow.rate t.pow.step t.pow.gap ∧
       0 ≤ tailRatio t.pow.rate t.pow.step t.pow.gap ∧
       (6 < t.pow.gap → tailRatio t.pow.rate t.pow.step t.pow.gap*395 ≤ 401-(t.pow.gap:ℝ))) := by
  have h := List.all_eq_true.mp tail_guards t ht
  simp only [tailOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,?_,?_⟩
  · have hh := Rat.cast_pos_of_pos (K := ℝ) h.1.2
    push_cast at hh
    exact hh
  · intro hn
    rcases h.2 with hp|h
    · omega
    · refine ⟨?_,?_,?_⟩
      · rw [← loss_cast t]; exact_mod_cast h.1.1
      · rw [← rho_cast t]; exact_mod_cast h.1.2
      · intro hd
        rcases h.2 with he|he
        · omega
        · rw [← rho_cast t]; exact_mod_cast he

theorem squareTerms_degrees (t : SparseTerm) (ht : t ∈ squareTerms) : t.pow.eps ≤ t.pow.gap :=
  (term_guard t ht).1

private def axisWeight (N : ℝ) (k : ℕ) (p : Powers) :=
    N⁻¹^p.eps * axisMoment N k p.rate p.step p.gap

private theorem term_charge_bound (N : ℝ) (hN : 36 ≤ N) (k : ℕ) (hk : 400 ≤ k) (t : SparseTerm)
    (ht : t ∈ squareTerms) :
    -((charge t:ℤ):ℝ)/1000000 * axisMoment N k 2 0 6 ≤ t.coeff*axisWeight N k t.pow := by
  obtain ⟨_,hd,hb,hother⟩ := term_guard t ht
  have hn : 0 < N := by linarith
  by_cases hc : t.coeff < 0
  · obtain ⟨hl,hr,hs⟩ := hother hc
    have h := charged_axis_le hN k t.pow.rate t.pow.step t.pow.gap t.pow.eps hk
      (max_le hd (by decide +kernel)) hl hr hb (by simpa only [show (400:ℝ)-5=395 by norm_num] using
        (fun h6 => (hs h6).trans_eq (by ring)))
    have h' := mul_le_mul_of_nonpos_left h (Int.cast_nonpos.mpr hc.le : (t.coeff:ℝ) ≤ 0)
    have ceilbound : 1000000 * (-(t.coeff:ℝ)) * (capQ t:ℝ) ≤ (charge t:ℝ) := by
      unfold charge
      simp only [hc,ite_true]
      have hr : (1000000:ℚ)*(-t.coeff:ℚ)*capQ t ≤
          (((1000000:ℚ)*(-t.coeff:ℚ)*capQ t).ceil:ℚ) := Rat.le_ceil
      exact_mod_cast hr
    rw [cap_cast] at ceilbound
    apply le_trans _ h'
    have hw := (axis_lead_pos N hN (by omega : 6 ≤ k)).le
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw
    linarith
  · simp only [charge,hc,ite_false,Int.cast_zero,neg_zero,zero_div,zero_mul]
    exact mul_nonneg (by exact_mod_cast (le_of_not_gt hc)) (mul_nonneg (pow_nonneg (inv_pos.mpr hn).le _)
      (axis_nonneg N hN _ _ _ _ hb.le))

theorem boundary_tail_strict (N : ℝ) (hN : 36 ≤ N) (k : ℕ) (hk : 400 ≤ k) :
    0 < score (expandedRates squareTerms) (rateMoment N 21 k) := by
  rw [expandedRates_moment]
  have hn : 0 < N := by linarith
  have ha : score squareTerms (fun p => N^(p.gap-p.eps) *
      finiteDiff p.gap (fun t => (21-(p.rate:ℝ)/3-t/N)^k) p.step) =
      score squareTerms (axisWeight N k) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact congrArg ((t.coeff:ℝ) * ·) (raw_axis N hn k t.pow ((term_guard t ht).2.1.trans hk) (squareTerms_degrees t ht))
  rw [ha]
  let M := axisMoment N k 2 0 6
  have hp : 0 < M := axis_lead_pos N hN (by omega)
  have rem := List.perm_cons_erase lead_present
  let xs := squareTerms.erase leadTerm
  have full : score squareTerms (axisWeight N k) =
      72*M + score xs (axisWeight N k) := by
    unfold score
    rw [(rem.map _).sum_eq]
    simp [xs,leadTerm,axisWeight,M]
  have budget : ((xs.map charge).sum:ℝ) < 72000000 := by
    have h := charge_sum
    rw [(rem.map charge).sum_eq] at h
    rw [List.map_cons, List.sum_cons, show charge leadTerm = 0 by decide, zero_add] at h
    exact_mod_cast h
  have bound (ys : List SparseTerm) (hy : ys ⊆ squareTerms) :
      -((ys.map charge).sum:ℝ)/1000000*M ≤ score ys (axisWeight N k) := by
    induction ys with
    | nil => simp [score]
    | cons t ys ih =>
      have h₁ := term_charge_bound N hN k hk t (hy (by simp))
      have h₂ := ih (fun _ h => hy (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons, Int.cast_add, score] at *
      dsimp only [M] at *
      linarith
  have h := bound xs (List.erase_subset ..)
  clear_value xs
  rw [full]
  have finish (x y : ℝ) (hx : x < 72000000) (hy : -x / 1000000 * M ≤ y) :
      0 < 72 * M + y := by
    linarith only [hy, mul_pos (sub_pos.mpr hx) hp]
  exact finish _ _ budget h

end
end RefinedBMV.AllNCubic
