import BoxSeries
import BoxNormalize

namespace RefinedBMV.AllNCubic.Interior
open BoxExpr BoxNorm

noncomputable def BoxMonomial.value (a : BoxMonomial) (e β q : ℝ) : ℝ :=
  Real.exp (((a.betaRate:ℝ)+a.betaSlope*e)*β + ((a.qRate:ℝ)+a.qSlope*e)*q) *
    e^a.eps * gapL e β^a.betaGap * gapL e q^a.qGap

private theorem join_value (a b : BoxMonomial) (e β q : ℝ) :
    (a.join b).value e β q = a.value e β q * b.value e β q := by
  unfold BoxMonomial.join BoxMonomial.value
  push_cast
  simp only [pow_add]
  rw [show (((a.betaRate:ℝ)+b.betaRate + (a.betaSlope+b.betaSlope)*e)*β +
      ((a.qRate:ℝ)+b.qRate + (a.qSlope+b.qSlope)*e)*q) =
      (((a.betaRate:ℝ)+a.betaSlope*e)*β+((a.qRate:ℝ)+a.qSlope*e)*q) +
      (((b.betaRate:ℝ)+b.betaSlope*e)*β+((b.qRate:ℝ)+b.qSlope*e)*q) by ring, Real.exp_add]
  ring

private noncomputable def termValue (e β q : ℝ) (a : BoxMonomial × ℚ) := (a.2:ℝ)*a.1.value e β q

noncomputable def boxTermsValue (e β q : ℝ) (a : BoxTerms) := (a.map (termValue e β q)).sum

private theorem value_cons (u : BoxMonomial × ℚ) (s : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (u::s) = termValue e β q u + boxTermsValue e β q s := rfl

private theorem value_append (l r : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (l++r) = boxTermsValue e β q l + boxTermsValue e β q r := by simp [boxTermsValue]

private theorem merge_value (n : ℕ) (l r : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (mergeTerms n l r) = boxTermsValue e β q l + boxTermsValue e β q r := by
  induction n generalizing l r with
  | zero => exact value_append _ _ _ _ _
  | succ n ih =>
    cases l with
    | nil => simp [mergeTerms,boxTermsValue]
    | cons a l =>
      cases r with
      | nil => simp [mergeTerms,boxTermsValue]
      | cons b r =>
        simp only [mergeTerms]
        split <;> simp [value_cons,ih,add_comm,add_left_comm,add_assoc]

private theorem sort_value (n : ℕ) (s : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (sortTerms n s) = boxTermsValue e β q s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rcases s with _ | ⟨a, _ | ⟨b,t⟩⟩
    · rfl
    · rfl
    · simp only [sortTerms,merge_value,ih,← value_append,List.take_append_drop]

private theorem insert_value (a : BoxMonomial × ℚ) (s : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (insertCoeff a s) = termValue e β q a + boxTermsValue e β q s := by
  cases s with
  | nil => simp [insertCoeff,boxTermsValue]
  | cons b t =>
    by_cases h : a.1 = b.1
    · simp [insertCoeff,h,termValue,boxTermsValue,add_mul,add_assoc]
    · simp [insertCoeff,h,boxTermsValue,add_assoc]

private theorem compact_value (a : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (compactTerms a) = boxTermsValue e β q a := by
  have filt (s : BoxTerms) : boxTermsValue e β q (s.filter (fun v => v.2 != 0)) =
      boxTermsValue e β q s := by
    induction s with
    | nil => rfl
    | cons b t ih =>
      by_cases h : b.2 = 0
      · simpa [List.filter_cons,h,boxTermsValue,termValue] using ih
      · simpa [List.filter_cons,h,boxTermsValue] using congrArg (termValue e β q b + ·) ih
  have fold (s : BoxTerms) : boxTermsValue e β q (s.foldr insertCoeff []) = boxTermsValue e β q s := by
    induction s with
    | nil => rfl
    | cons b t ih =>
      rw [List.foldr_cons,insert_value,ih]
      rfl
  rw [compactTerms,filt,fold]
  exact sort_value _ _ e β q

private theorem mul_value (a b : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (mulTerms a b) = boxTermsValue e β q a * boxTermsValue e β q b := by
  have one (u : BoxMonomial × ℚ) :
      boxTermsValue e β q (b.map fun v => (u.1.join v.1,u.2*v.2)) =
        termValue e β q u * boxTermsValue e β q b := by
    induction b with
    | nil => simp [boxTermsValue]
    | cons v t ih =>
      simp only [List.map_cons,boxTermsValue,List.sum_cons] at ih ⊢
      rw [ih]
      simp [termValue,join_value]
      ring
  induction a with
  | nil => simp [mulTerms,boxTermsValue]
  | cons u s ih =>
    change boxTermsValue e β q ((b.map _) ++ mulTerms s b) = _
    rw [show ∀ (c f : BoxTerms), boxTermsValue e β q (c++f) =
      boxTermsValue e β q c+boxTermsValue e β q f from fun c f => by simp [boxTermsValue]]
    rw [one,ih]
    simp [boxTermsValue,add_mul]

theorem box_expr_terms_value (a : BoxExpr) (e β q : ℝ) :
    boxTermsValue e β q (boxExprTerms a) = value e β q a := by
  have neg (s : BoxTerms) : boxTermsValue e β q (s.map fun v => (v.1,-v.2)) = -boxTermsValue e β q s := by
    induction s with
    | nil => simp [boxTermsValue]
    | cons v t ih =>
      simp only [boxTermsValue,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      simp [termValue]
      ring
  have app (a b : BoxTerms) : boxTermsValue e β q (a++b) =
      boxTermsValue e β q a + boxTermsValue e β q b := by simp [boxTermsValue]
  induction a with
  | add a b ha hb => simp only [boxExprTerms,compact_value,app,ha,hb,value]
  | sub a b ha hb => simp only [boxExprTerms,compact_value,app,neg,ha,hb,value,sub_eq_add_neg]
  | mul a b ha hb => simp only [boxExprTerms,compact_value,mul_value,ha,hb,value]
  | _ => simp [boxExprTerms,boxTermsValue,termValue,BoxMonomial.value,value]

theorem box_compact_value (s : BoxTerms) (e β q : ℝ) :
    boxTermsValue e β q (BoxNorm.compactTerms s) = boxTermsValue e β q s := compact_value s e β q

theorem box_terms_append_value (e β q : ℝ) (l r : BoxTerms) :
    boxTermsValue e β q (l++r) = boxTermsValue e β q l + boxTermsValue e β q r := value_append l r e β q

theorem box_terms_mul_value (e β q : ℝ) (l r : BoxTerms) :
    boxTermsValue e β q (BoxNorm.mulTerms l r) = boxTermsValue e β q l * boxTermsValue e β q r :=
  mul_value l r e β q

end RefinedBMV.AllNCubic.Interior
