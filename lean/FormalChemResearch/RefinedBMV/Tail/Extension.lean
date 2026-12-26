module

public import FormalChemResearch.RefinedBMV.Tail.Source
public import FormalChemResearch.RefinedBMV.Tail.Axes

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
noncomputable section

theorem basis_append (xs ys : List ℝ) (k : ℕ) (hk : k < xs.length) :
    basis (xs ++ ys) k = basis xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons r xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.cons_append,basis,basis,ih k (by simpa using hk)]

theorem Adjacent.append {xs : List ℝ} {k : ℕ} {c : ℝ} (h : Adjacent xs k c)
    (hk : k+2 < xs.length) (ys : List ℝ) : Adjacent (xs ++ ys) k c := by
  intro t ht
  rw [basis_append xs ys (k+1) (by omega),basis_append xs ys k (by omega),basis_append xs ys _ hk]
  exact h t ht

theorem Fits.append {xs ys : List ℝ} {z : Allocation} (h : Fits xs ys z)
    (x y : List ℝ) : Fits (xs ++ x) (ys ++ y) z := by
  obtain ⟨hv,hs,hk,hl,hr,hj,hd⟩ := h
  simp only [Fits,List.length_append]
  refine ⟨hv,?_,by omega,by omega,by omega,by omega,hd⟩
  simp only [Certificate.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rcases hs with ⟨a,b,h₁⟩|⟨a,b,h₁,h₂⟩
  · exact Or.inl ⟨a,b,h₁.append (by omega) _⟩
  · exact Or.inr ⟨a,b,h₁.append (by omega) _,h₂.append (by omega) _⟩

def complete (xs : Axis) (p : Source) (r : Exponent → ℕ × ℕ) :=
  xs ++ ((p.support.toList.map r).filter fun z => z ∉ xs)

theorem covered (xs : Axis) (p : Source) (r : Exponent → ℕ × ℕ)
    (M : ℝ) (e : Exponent) (he : e ∈ p.support) :
    value M (r e) ∈ (complete xs p r).map (value M) := by
  refine List.mem_map.mpr ⟨r e,?_,rfl⟩
  by_cases h : r e ∈ xs
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨e,Finset.mem_toList.mpr he,rfl⟩,decide_eq_true h⟩)

def nodesX (q : Fin 7) (i : Fin 6) (M : ℝ) :=
  (complete (axes q i).1 (source q i) rateX).map (value M)

def nodesY (q : Fin 7) (i : Fin 6) (M : ℝ) :=
  (complete (axes q i).2 (source q i) rateY).map (value M)

def Residuals (q : Fin 7) (i : Fin 6) : Prop :=
  ∀ M s v w : ℝ, 0 ≤ M → 0 ≤ s → 0 ≤ v → 0 ≤ w →
    ∀ k < (nodesX q i M).length, ∀ l < (nodesY q i M).length,
      ((tailMoves (moves q i)).map (change ![s,v,w,M])).sum k l ≤
      cell (source q i).support (amplitude (source q i) s v w M)
        (value M ∘ rateX) (value M ∘ rateY) (nodesX q i M) (nodesY q i M) k l

theorem tail_expression {q : Fin 7} {i : Fin 6} (h : Residuals q i)
    {M s v w t u : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ Clearing.expression q i (51+M) (Real.exp (5*t)) (Real.exp (5*u))
      (Real.exp ((51+M)*t)) (Real.exp ((51+M)*u)) s v w := by
  rw [source_expansion]
  have hf : ∀ z ∈ tailMoves (moves q i), Fits (nodesX q i M) (nodesY q i M) z := by
    intro z hz
    simp only [nodesX,nodesY,complete,List.map_append]
    exact (all_fits q i M z hz).append _ _
  exact residual_nonneg (a := value M ∘ rateX) (b := value M ∘ rateY) _
    (covered _ _ _ M) (covered _ _ _ M)
    (x := ![s,v,w,M]) (by intro j; fin_cases j <;> simp [hs,hv,hw,hM])
    ht hu _ hf (h M s v w hM hs hv hw)

theorem tail_chart {q : Fin 7} {i : Fin 6} (h : Residuals q i)
    {n : ℕ} (hn : 51 ≤ n) : Clearing.ClearedBound n q i := by
  apply Clearing.of_expression
  intro r z s v w hr hz hs hv hw
  have hM : 0 ≤ (n:ℝ)-51 := sub_nonneg.mpr (by exact_mod_cast hn)
  have e := tail_expression h hM hs hv hw (Real.log_nonneg hr.le) (Real.log_nonneg hz.le)
  rw [add_sub_cancel,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by linarith : 0 < r),
    Real.exp_log (by linarith : 0 < z)] at e
  simpa only [show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < r),Real.exp_log (by linarith : 0 < z)] using e

end
end FormalChemResearch.RefinedBMV.Newton
