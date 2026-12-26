module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Octahedron

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

variable {n : ℕ}

theorem twice (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * ∑ p ∈ unorderedPairs n, f p.1 p.2 + ∑ i, f i i := by
  have aux (i : Fin n) : ∑ j, f i j =
      (∑ j, if i < j then f i j else 0) + (∑ j, if j < i then f j i else 0) + f i i := by
    have hdiag : f i i = ∑ j, if i = j then f i j else 0 := by simp
    rw [hdiag, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h,h.ne]
    · simp
    · simp [h, not_lt_of_gt h,hs i j,h.ne']
  simp_rw [aux]
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := fun i j => if j < i then f j i else 0)]
  simp only [unorderedPairs, sum_filter, Fintype.sum_prod_type, two_mul]

theorem energy_perm (X : Config n) (σ : Equiv.Perm (Fin n)) :
    ljEnergy (X ∘ σ) = ljEnergy X := by
  let F (Z : Config n) (i j : Fin n) := ljPair (sqDist Z i j)
  have ht (Z : Config n) : ∑ i, ∑ j, F Z i j = 2 * ljEnergy Z := by
    rw [twice _ (fun i j => congrArg ljPair (sq_symm Z i j))]
    simp [sqDist,ljPair,ljEnergy]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [← ht, ← ht]
  change (∑ i, ∑ j, F X (σ i) (σ j)) = _
  simp_rw [Equiv.sum_comp σ]
  exact Equiv.sum_comp σ (fun i => ∑ j, F X i j)

abbrev Vec := Fin 6 → ℝ
def prod (v : Vec) (p : Pair) := v p.1 * v p.2

structure Null (X : Config 6) (v : Vec) : Prop where
  zero : ∑ i, v i = 0
  unit : ∑ i, v i ^ 2 = 1
  affine : ∀ k, ∑ i, v i * X i k = 0

/-- One additional linear constraint can be imposed on the affine dependence. -/
theorem null_exists (X : Config 6) (l : Vec) : ∃ v, Null X v ∧ ∑ i, v i * l i = 0 := by
  let f (i : Fin 6) : ℝ × (Fin 3 → ℝ) × ℝ := (1,X i,l i)
  have dep : ¬LinearIndependent ℝ f := by
    intro h
    have hh := h.fintype_card_le_finrank
    norm_num [Module.finrank_prod] at hh
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have h0 := congrArg Prod.fst hu
  have h1 := congrArg Prod.fst (congrArg Prod.snd hu)
  have h2 := congrArg Prod.snd (congrArg Prod.snd hu)
  simp [f,Fin.sum_univ_succ] at h0 h1 h2
  have hp : 0 < ∑ j, (u j)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  let v : Vec := fun j => u j / Real.sqrt (∑ k, (u k)^2)
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · simp [v, ← sum_div, Fin.sum_univ_succ,h0]
  · simp only [v,div_pow,Real.sq_sqrt hp.le, ← sum_div,div_self hp.ne']
  · intro k
    have hk := congrFun h1 k
    simp at hk
    simp [v,div_mul_eq_mul_div,← sum_div, Fin.sum_univ_succ,hk]
  · simp [v,div_mul_eq_mul_div,← sum_div, Fin.sum_univ_succ,h2]

theorem moment {X : Config 6} {v : Vec} (h : Null X v) :
    ∑ p ∈ unorderedPairs 6, (q X p - 1) * prod v p = 1/2 := by
  have aux (k : Fin 3) : ∑ i, ∑ j, (X i k - X j k)^2 * (v i * v j) = 0 := by
    have e (i j : Fin 6) : (X i k - X j k)^2 * (v i * v j) =
        (v i * (X i k)^2) * v j + v i * (v j * (X j k)^2) -
          2 * (v i * X i k) * (v j * X j k) := by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.zero, h.affine, mul_zero,
      zero_add, sub_zero, ← sum_mul, zero_mul]
  have a := twice (fun i j => sqDist X i j * (v i * v j))
    (fun i j => by rw [sq_symm, mul_comm (v i)])
  have b := twice (fun i j => v i * v j) (fun _ _ => mul_comm _ _)
  simp only [← mul_sum,h.zero,mul_zero,sum_const_zero,← sq,h.unit] at b
  simp [sqDist,sum_mul] at a
  rw [show (∑ i, ∑ j, ∑ k, (X i k - X j k)^2 * (v i * v j)) = 0 from by
    simp only [Fin.sum_univ_three, sum_add_distrib, aux, add_zero]] at a
  simp only [sub_mul,one_mul,sum_sub_distrib,q,prod,sqDist,sum_mul]
  linarith only [a,b]

theorem pair_norm {v : Fin n → ℝ} (h : ∑ i, v i = 0) {i j : Fin n} (hij : i ≠ j)
    (r : ℝ) :
    2 * (v i + v j) ≤ ∑ k, v k ^ 2 + 2 - 4*r + n*r^2 := by
  let e (a k : Fin n) : ℝ := if a = k then 1 else 0
  have H := sum_nonneg (s := univ) (fun k _ => sq_nonneg (v k + r - e i k - e j k))
  have E (k : Fin n) : (v k + r - e i k - e j k)^2 =
      v k ^ 2 + 2*r*v k + r^2 + (1-2*r-2*v k)*e i k + (1-2*r-2*v k)*e j k := by
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact (hij (hi.trans hj.symm)).elim
    all_goals simp [e,hi,hj]; ring
  simp only [E,sum_add_distrib,← mul_sum,h] at H
  simp [e] at H
  linarith

theorem projection_cap {X : Config 6} {u v : Vec} (hu : Null X u) (hv : Null X v)
    (ho : ∑ i, v i * u i = 0) {i j : Fin 6} (hne : i ≠ j) :
    u i * u j + v i * v j ≤ 1/3 := by
  let a := u i + u j
  let b := v i + v j
  let w (k : Fin 6) := a * u k + b * v k
  have hw : ∑ k, w k = 0 := by simp [w,sum_add_distrib,← mul_sum,hu.zero,hv.zero]
  have hn : ∑ k, w k ^ 2 = a^2 + b^2 := by
    have e (k : Fin 6) : w k ^ 2 = a^2 * u k ^ 2 + b^2 * v k ^ 2 +
        2*a*b*(v k * u k) := by unfold w; ring
    simp only [e,sum_add_distrib,← mul_sum,ho,hu.unit,hv.unit]; ring
  have hh := pair_norm hw hne (1/3)
  rw [hn] at hh
  norm_num [w,a,b] at hh
  linarith only [hh,sq_nonneg (u i-u j),sq_nonneg (v i-v j)]

theorem cap {X : Config 6} {v : Vec} (hv : Null X v) {i j : Fin 6} (hne : i ≠ j) :
    v i * v j ≤ 1/3 := by
  let a := v i + v j
  have hz : ∑ k, a * v k = 0 := by rw [← mul_sum,hv.zero,mul_zero]
  have hh := pair_norm hz hne (1/3)
  simp only [mul_pow,← mul_sum,hv.unit] at hh
  norm_num [a] at hh
  linarith only [hh,sq_nonneg (v i-v j)]

theorem projection (X : Config 6) :
    ∃ w : Pair → ℝ, (∀ p ∈ unorderedPairs 6, w p ≤ 1/3) ∧
      (∑ p ∈ unorderedPairs 6, w p ^ 2) ≤ 2/3 ∧
      (∑ p ∈ unorderedPairs 6, (q X p - 1) * w p) = 1 := by
  obtain ⟨u,hu,_⟩ := null_exists X 0
  obtain ⟨v,hv,ho⟩ := null_exists X u
  let w (i j : Fin 6) := u i * u j + v i * v j
  refine ⟨fun p => w p.1 p.2, fun p hp => projection_cap hu hv ho (mem_filter.mp hp).2.ne, ?_, ?_⟩
  · have ht := twice (fun i j => w i j ^ 2) (fun i j => by simp [w,mul_comm])
    have e (i j : Fin 6) : w i j ^ 2 = u i ^ 2 * u j ^ 2 + v i ^ 2 * v j ^ 2 +
        2*(v i * u i)*(v j * u j) := by unfold w; ring
    have hs : (∑ i, ∑ j, w i j ^ 2) = 2 := by
      simp only [e,sum_add_distrib,← mul_sum,hu.unit,hv.unit,ho,mul_zero,mul_one,
        sum_const_zero]; norm_num
    have hd : ∑ i, w i i = 2 := by simp [w,sum_add_distrib,← sq,hu.unit,hv.unit]; norm_num
    have hn := sum_nonneg (s := univ) (fun i _ => sq_nonneg (w i i - 1/3))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hd] at hn
    norm_num at hn
    linarith only [ht,hs,hn]
  · simp only [w,mul_add,sum_add_distrib]
    have h := moment hu
    have h' := moment hv
    unfold prod at h h'
    linarith

end
end Pure3DLJ6
