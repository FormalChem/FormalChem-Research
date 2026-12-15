import FormSound

set_option autoImplicit false
namespace RefinedBMV.AllNCubicFinite
open AllNCubic MvPolynomial Finset

private theorem sumRange {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ,sum_range_succ,ih]

private theorem triangle_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ × ℕ → R) :
    ((triangle n).map f).sum = ∑ k ∈ range (n+1), ∑ j ∈ range (k+1), f (k,j) := by
  suffices ∀ l : List ℕ, ((l.flatMap fun k => (List.range (k+1)).map fun j => (k,j)).map f).sum =
      (l.map fun k => ∑ j ∈ range (k+1), f (k,j)).sum by
    rw [triangle,this,sumRange]
  intro l
  induction l with
  | nil => simp
  | cons k l ih => simp [List.map_map,Function.comp_def,sumRange,ih]

private theorem compositions_triangle (n r : ℕ) (v : Fin 3 → CubicPoly) :
    (∑ e ∈ compositions n 3, ∏ j, (v j)^(r*e j)) =
    ∑ k ∈ range (n+1), ∑ j ∈ range (k+1),
      v 0^(r*(k-j))*v 1^(r*j)*v 2^(r*(n-k)) := by
  rw [Finset.sum_sigma']
  have total {e : Fin 3 → ℕ} (he : e ∈ compositions n 3) : e 0 + e 1 + e 2 = n := by
    simpa [Fin.sum_univ_three] using mem_compositions.mp he
  apply Finset.sum_bij (fun (e : Fin 3 → ℕ) _ => (⟨e 0 + e 1,e 1⟩ : Σ _ : ℕ, ℕ))
  · intro e he
    simp only [mem_sigma,mem_range]
    have := total he; omega
  · intro e he f hf h
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    dsimp at h₁ h₂
    have := total he
    have := total hf
    funext i; fin_cases i <;> dsimp <;> omega
  · rintro ⟨k,j⟩ h
    simp only [mem_sigma,mem_range] at h
    refine ⟨![k-j,j,n-k],mem_compositions.mpr ?_,?_⟩
    · rw [Fin.sum_univ_three]
      change k-j+j+(n-k)=n; omega
    · change (⟨k-j+j,j⟩ : Σ _ : ℕ, ℕ) = ⟨k,j⟩
      rw [Nat.sub_add_cancel (by omega : j ≤ k)]
  · intro e he
    rw [Fin.prod_univ_three]
    dsimp
    rw [Nat.add_sub_cancel,show n-(e 0+e 1)=e 2 by have := total he; omega]

noncomputable def sliceVars (a : Slice) : Fin 3 → CubicPoly :=
  match a with
  | .full => ![X 0,X 1,X 2]
  | .left => ![X 0,X 0,X 2]
  | .right => ![X 1,X 1,X 2]

private theorem slice_value (a : Slice) (w : ℤ) (i j k : ℕ) :
    let e := sliceTerm a w i j k
    (e.weight:CubicPoly)*X 0^e.c*X 1^e.s*X 2^e.t =
    (w:CubicPoly)*sliceVars a 0^i*sliceVars a 1^j*sliceVars a 2^k := by
  cases a <;> simp [sliceTerm,sliceVars,pow_add,mul_assoc]

theorem kernel_form_eq (n r : ℕ) (a : Slice) :
    (kernelForm n r a).physical = kernelPoly n r (sliceVars a) := by
  have hc : (compositions n 3).card = (n+1)*(n+2)/2 := by
    rw [card_compositions _ _ (by decide +kernel),Nat.choose_two_right]
    simp [Nat.mul_comm]
  rw [kernelPoly,compositions_triangle]
  simp only [kernelForm,Form.physical,Form.interpret,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,triangle_sum,hc,Fin.prod_univ_three]
  simp only [slice_value,Int.cast_one,one_mul,Int.cast_neg,Int.cast_natCast,mul_pow]
  ring

end RefinedBMV.AllNCubicFinite
