module

public import FormalChemResearch.RefinedBMV.Kernel
public import FormalChemResearch.RefinedBMV.Walks

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open PowerSeries
noncomputable section

def signature (i j k l s : Fin 3) : ℕ := digit i + digit j + digit k + digit l + digit s

def mon {R : Type} [CommMonoid R] (x : Fin 3 → R) (c : ℕ) : R :=
  x 0 ^ (c/100) * x 1 ^ (c/10%10) * x 2 ^ (c%10)

private theorem digit_decomp (i : Fin 3) :
    digit i / 100 ≤ 1 ∧ digit i / 10 % 10 ≤ 1 ∧ digit i % 10 ≤ 1 := by
  fin_cases i <;> decide

theorem mon_signature {R : Type} [CommMonoid R] (x : Fin 3 → R) (i j k l s : Fin 3) :
    mon x (signature i j k l s) = x i*x j*x k*x l*x s := by
  have e (a : Fin 3) : mon x (digit a) = x a := by fin_cases a <;> norm_num [mon,digit]
  have add (c d : ℕ) (h : c%10+d%10 < 10) (g : c/10%10 + d/10%10 < 10) :
      mon x (c+d) = mon x c * mon x d := by
    unfold mon
    rw [show (c+d)/100 = c/100+d/100 by omega,
      show (c+d)/10%10 = c/10%10+d/10%10 by omega,
      show (c+d)%10 = c%10+d%10 by omega,pow_add,pow_add,pow_add]
    ac_rfl
  have hi := digit_decomp i
  have hj := digit_decomp j
  have hk := digit_decomp k
  have hl := digit_decomp l
  have hs := digit_decomp s
  have step (c d t : ℕ) (ht : t ≤ 4) (h : c%10 ≤ t) (g : c/10%10 ≤ t)
      (hd : d%10 ≤ 1) (gd : d/10%10 ≤ 1) :
      (c+d)%10 ≤ t+1 ∧ (c+d)/10%10 ≤ t+1 := by omega
  have u := step _ _ 1 (by decide) hi.2.2 hi.2.1 hj.2.2 hj.2.1
  have v := step _ _ 2 (by decide) u.1 u.2 hk.2.2 hk.2.1
  have w := step _ _ 3 (by decide) v.1 v.2 hl.2.2 hl.2.1
  unfold signature
  rw [add _ _ (by omega) (by omega),add _ _ (by omega) (by omega),
    add _ _ (by omega) (by omega),add _ _ (by omega) (by omega),e,e,e,e,e]

def realised (c : ℕ) := ∃ i j k l s : Fin 3, signature i j k l s = c

def quinticWeight (a : Fin 3 → ℝ) (n : ℕ) (c : ℕ) : ℝ := by
  classical
  exact if realised c then
    coeff n (mon (geom ∘ a) c) / ((n+4).choose 4:ℝ) - (mon a c)^((n:ℝ)/5)
  else 0

theorem weight_on_walk (a : Fin 3 → ℝ) (n : ℕ) (i j k l s : Fin 3) :
    quinticWeight a n (signature i j k l s) =
      defectKernel (m := 4) ![a i,a j,a k,a l,a s] n := by
  rw [quinticWeight,ite_eq_left (show realised (signature i j k l s) from ⟨i,j,k,l,s,rfl⟩),
    mon_signature,mon_signature,defectKernel]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem quinticWeight_nonneg {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (n c : ℕ) :
    0 ≤ quinticWeight a n c := by
  by_cases h : realised c
  · obtain ⟨i,j,k,l,s,rfl⟩ := h
    rw [weight_on_walk]
    apply kernel_nonneg
    intro t
    fin_cases t <;> simp [ha]
  · rw [quinticWeight,ite_eq_right h]

theorem quinticWeight_mono_vertex {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) (i : Fin 3) :
    quinticWeight a n (signature i i i i i) = 0 := by
  rw [weight_on_walk,show (![a i,a i,a i,a i,a i] : Fin 5 → ℝ) = fun _ => a i by
    funext j; fin_cases j <;> rfl]
  exact kernel_constant (ha i) n 4

end
end FormalChemResearch.RefinedBMV
