import PerdewSunSchurPSD6Cert.M1IntWitness
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set
open PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor

def along (t u x y : ℝ) : ℕ → List Term → ℝ → ℝ
  | 0,P => path P t u x y
  | n+1,P => fun s => x * along t u x y n (stepT P) s + y * along t u x y n (stepU P) s

theorem along_deriv {t u x y s : ℝ} (ht : 0 < t+s*x) (hu : 0 < u+s*y)
    (n : ℕ) (P : List Term) :
    HasDerivAt (along t u x y n P) (along t u x y (n+1) P s) s := by
  induction n generalizing P with
  | zero => exact path_slope P _ _ _ _ _ ht hu
  | succ n ih =>
    exact ((ih (stepT P)).const_mul x).add ((ih (stepU P)).const_mul y)

def moving (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f 0
  | n+1 => fun s => moving f n s + (1-s)^(n+1)*f (n+1) s/(n+1).factorial

theorem moving_deriv {f : ℕ → ℝ → ℝ} {s : ℝ}
    (hf : ∀ n, HasDerivAt (f n) (f (n+1) s) s) (n : ℕ) :
    HasDerivAt (moving f n) ((1-s)^n*f (n+1) s/n.factorial) s := by
  induction n with
  | zero => simpa [moving] using hf 0
  | succ n ih =>
    have dh := (hasDerivAt_id' s).const_sub (1:ℝ)
    convert! ih.add (((dh.pow (n+1)).mul (hf (n+1))).div_const
      ((n+1).factorial:ℝ)) using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one]
    have hp : (0:ℝ)<n.factorial := by positivity
    field_simp
    ring

theorem directional_bound (f : ℕ → ℝ → ℝ) (n : ℕ) (M : ℝ)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, HasDerivAt (f k) (f (k+1) s) s)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, f (n+1) s ≤ M) :
    f 0 1 ≤ moving f n 0 + M/(n+1).factorial := by
  let G : ℝ → ℝ := fun s => -(moving f n s + (1-s)^(n+1)*M/(n+1).factorial)
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt G ((1-s)^n*(M-f (n+1) s)/n.factorial) s := by
    have dh := (hasDerivAt_id' s).const_sub (1:ℝ)
    convert! ((moving_deriv (hf s hs) n).add (((dh.pow (n+1)).mul_const M).div_const
      ((n+1).factorial:ℝ))).neg using 1
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hp : (0:ℝ)<n.factorial := by positivity
    field_simp
    ring
  have hmono : MonotoneOn G (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have h := interior_subset hs
    exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr h.2) _)
      (sub_nonneg.mpr (hm s h))) (by positivity)
  have he (j : ℕ) : moving f j 1 = f 0 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [moving,ih]
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [G,he] using h

theorem high_degree_upper (P : List Term) (t u x y : ℝ) (d : ℕ) (M : ℝ)
    (ht : ∀ s ∈ Icc (0:ℝ) 1, 0 < t+s*x) (hu : ∀ s ∈ Icc (0:ℝ) 1, 0 < u+s*y)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, along t u x y (d+1) P s ≤ M) :
    value P (t+x) (u+y) ≤ moving (fun n => along t u x y n P) d 0 + M/(d+1).factorial := by
  have h := directional_bound (fun n => along t u x y n P) d M
    (fun s hs k => along_deriv (ht s hs) (hu s hs) k P) hm
  simpa only [along,path,one_mul] using h

end PerdewSunSchurPSD6Cert.HermiteTaylor
