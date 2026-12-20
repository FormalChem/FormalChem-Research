import Stage7CClosure.FactoredTaylor

noncomputable section
namespace Stage7C.Factored
open Signed
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

theorem inside_has {x y : Range} {v : ℝ} (h : inside x y = true) (hv : Has x v) : Has y v := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr h.1) upos.le).trans hv.1,
    hv.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) upos.le)⟩

theorem row_at {m r n start : ℕ} {rows : List Coeff} (h : verifyRows m r n start rows = true)
    (j : ℕ) (hj : j < rows.length) :
    rowOK m r n (start+j) (rows[j]?.getD (0,0)) = true := by
  induction rows generalizing j start with
  | nil => simp at hj
  | cons x xs ih =>
    rw [verifyRows,Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [show start+j.succ = start+1+j by omega]
      exact ih h.2 j (by simpa using hj)

theorem approximation {w : Table} {f : Family} {t : ℝ} (hw : w.ok = true)
    (hd : |displacement w.m t| ≤ val w.r) (hf : ratesOK f = true) (i : ℕ) :
    ∃ c : ℕ → ℝ, (∀ j, j < w.rows.length → Has (term f w.m w.r w.rows.length i j) (c j)) ∧
      combined f i t = ∑ j : Fin w.rows.length, c j.val * displacement w.m t ^ j.val := by
  simp only [Table.ok,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hm,hn⟩,hr⟩,_⟩ := hw
  let n := w.rows.length
  let x := displacement w.m t
  let c := fun j => ∑ b : Fin f.blocks.length, phaseCoeff f w.m i j b.val
  let z := combined f i t - ∑ j : Fin n, c j.val * x^j.val
  have hz : |z| ≤ val (err f w.r n i) := by
    have hs (b : Fin f.blocks.length) : (f.freq b.val : ℝ)*val w.r / (n+1:ℝ) ≤ 1/2 := by
      have hk : f.freq b.val ≤ 89 := of_decide_eq_true (each_lt hf b.isLt)
      have ht : (2:ℝ)*f.freq b.val*w.r ≤ (n+1:ℝ)*unit := by
        exact_mod_cast (show 2*f.freq b.val*w.r ≤ (n+1)*unit from
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)).trans hr)
      have := upos
      unfold val
      push_cast
      field_simp
      linarith only [ht]
    simp only [z,c,Finset.sum_mul,combined]
    conv => lhs; arg 1; rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun (b : Fin f.blocks.length) _ => wave_error f w.m i b.val n hd (hs b))).trans ?_)
    rw [← Finset.sum_div,← Finset.sum_mul,← Finset.sum_mul,← total_fin (fun b =>
      ((unpack (f.table b) false i).natAbs + (unpack (f.table b) true i).natAbs) *
        f.freq b ^ n) f.blocks.length]
    let W := weight f i n
    have hu := Dyad.up_spec (W*w.r^n*2*unit) (2^116*unit^n*Dyad.factorialN n)
      (by rw [Dyad.factorial_eq]; have := Nat.factorial_pos n; unfold unit; positivity)
    unfold Dyad.up at hu
    change (W:ℝ)*(val w.r)^n*2 / (2^116*n.factorial) ≤ val (err f w.r n i)
    change (↑(W*w.r^n*2*unit) : ℝ) ≤ (↑(err f w.r n i) : ℝ) * (↑(2^116*unit^n*Dyad.factorialN n : ℕ) : ℝ) at hu
    rw [Dyad.factorial_eq] at hu
    have := upos
    have hp : 0 < (n.factorial:ℝ) := by positivity
    unfold val
    push_cast at hu ⊢
    rw [div_pow]
    field_simp
    linarith only [hu]
  refine ⟨fun j => c j + if j = 0 then z else 0, ?_, ?_⟩
  · intro j _
    have h : Has (if j%4 < 2 then Signed.moment f w.m i j else (Signed.moment f w.m i j).neg)
        (c j) := by
      have a := moment_has hm hf i j
      by_cases hp : j%4 < 2
      · simpa only [c,phaseCoeff,hp,↓reduceIte] using a
      · simpa only [c,phaseCoeff,hp,↓reduceIte,Finset.sum_neg_distrib] using a.neg
    by_cases hj : j = 0
    · simp only [term,hj,beq_self_eq_true,↓reduceIte]
      subst j
      exact h.inflate (by rw [add_sub_cancel_left]; exact hz)
    · simp only [term,beq_eq_false_iff_ne.mpr hj,Bool.false_eq_true,hj,↓reduceIte,add_zero]
      exact h
  · have hh : ∑ j : Fin n, (if j.val = 0 then z else 0) * x^j.val = z := by
      rw [Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
      · simp
      · intro j _ hj
        simp [show j.val ≠ 0 from fun h => hj (Fin.ext h)]
      · simp
    change _ = ∑ j : Fin n, (c j.val + if j.val = 0 then z else 0) * x^j.val
    simp only [add_mul,Finset.sum_add_distrib,hh]
    unfold z
    abel

end Stage7C.Factored
