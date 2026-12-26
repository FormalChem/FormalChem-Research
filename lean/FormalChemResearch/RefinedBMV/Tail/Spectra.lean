module

public import FormalChemResearch.RefinedBMV.Tail.Blocks

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Radix Finset Real

def fitsAxis (xs : Axis) (x d j : ℕ) :=
  (List.range (d+1)).all fun r => decide (node x (j+r) ∈ xs)

def covers (xs ys : Axis) (z : Block) :=
  (List.range (z.g+1)).all fun r =>
    fitsAxis xs z.x z.a (z.b+z.h+r) && fitsAxis ys z.y z.b (z.k+r)

noncomputable section

def integrate (M : ℝ) (xs : Axis) (t : ℝ) (v : ℕ → ℝ) :=
  ∑ i ∈ range xs.length, v i * basis (xs.map (value M)) i t

def plane (M : ℝ) (xs ys : Axis) (t u : ℝ) (v : ℕ → ℕ → ℝ) :=
  integrate M xs t fun i => integrate M ys u (v i)

theorem delta_map {ι : Type} (s : Finset ι) (p : ι → ℕ → ℝ) (w : ι → ℝ)
    (v : ℕ → ℝ) (x : ℝ) (d j : ℕ)
    (h : ∀ r ≤ d, ∑ i ∈ s, p i (j+r)*w i = v (j+r))
    (hv : ∀ n, v (n+1) = v n * x) :
    ∑ i ∈ s, delta (p i) d j*w i = v j * (x-1)^d := by
  induction d generalizing j with
  | zero => simpa [delta] using h 0 (by omega)
  | succ d ih =>
    simp only [delta,sub_mul,sum_sub_distrib]
    rw [ih (j+1) (by intro r hr; rw [Nat.add_assoc,Nat.add_comm 1 r]; exact h _ (by omega)),
      ih j (fun r hr => h r (by omega)),hv j,pow_succ]
    ring

theorem wing_sum (M : ℝ) (xs : Axis) (t : ℝ) (x d j : ℕ)
    (h : fitsAxis xs x d j = true) :
    integrate M xs t (fun i => wing M xs i x d j) =
      exp ((51+M)*t)^x * exp (5*t)^j * (exp (5*t)-1)^d := by
  refine delta_map _ (fun i n => pivot (value M (node x n)) (xs.map (value M)) i) _
    (fun n => exp ((51+M)*t)^x * exp (5*t)^n) _ _ _ ?_ ?_
  · intro r hr
    have e := of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr (by omega)))
    have he := expansion (List.mem_map_of_mem (f := value M) e) t
    rw [List.length_map] at he
    rw [← he,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    simp [value,node]
    ring
  · intro n
    rw [pow_succ,mul_assoc]

def term (N b c X Y : ℝ) (z : Block) :=
  factor N z * ((X^z.x*b^(z.b+z.h)*(b-1)^z.a) *
    (Y^z.y*c^z.k*(c-1)^z.b) * (b*c-1)^z.g)

theorem product_plane (M : ℝ) (xs ys : Axis) (t u : ℝ) (p q : ℕ → ℝ) :
    plane M xs ys t u (fun i j => p i * q j) = integrate M xs t p * integrate M ys u q := by
  unfold plane integrate
  rw [sum_mul_sum]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem plane_delta (M : ℝ) (xs ys : Axis) (t u : ℝ) (p : ℕ → ℕ → ℕ → ℝ)
    (v : ℕ → ℝ) (x : ℝ) (d j : ℕ)
    (h : ∀ r ≤ d, plane M xs ys t u (fun i l => p i l (j+r)) = v (j+r))
    (hv : ∀ n, v (n+1) = v n * x) :
    plane M xs ys t u (fun i l => delta (p i l) d j) = v j * (x-1)^d := by
  induction d generalizing j with
  | zero => simpa [delta] using h 0 (by omega)
  | succ d ih =>
    have a := ih (j+1) (by intro r hr; rw [Nat.add_assoc,Nat.add_comm 1 r]; exact h _ (by omega))
    have b := ih j (fun r hr => h r (by omega))
    simp only [plane,integrate,delta,sub_mul,sum_sub_distrib] at a b ⊢
    rw [a,b,hv j,pow_succ]
    ring

theorem plane_mul (M : ℝ) (xs ys : Axis) (t u c : ℝ) (p : ℕ → ℕ → ℝ) :
    plane M xs ys t u (fun i j => c*p i j) = c*plane M xs ys t u p := by
  simp only [plane,integrate,mul_sum,mul_assoc,sum_mul]

theorem slice_sum (M : ℝ) (xs ys : Axis) (t u : ℝ) (z : Block)
    (h : covers xs ys z = true) :
    plane M xs ys t u (fun i j => slice M xs ys i j z) =
      term (51+M) (exp (5*t)) (exp (5*u)) (exp ((51+M)*t)) (exp ((51+M)*u)) z := by
  unfold slice term
  rw [plane_mul]
  congr 1
  let v := fun n : ℕ =>
    (exp ((51+M)*t)^z.x * exp (5*t)^(z.b+z.h+n) * (exp (5*t)-1)^z.a) *
    (exp ((51+M)*u)^z.y * exp (5*u)^(z.k+n) * (exp (5*u)-1)^z.b)
  refine plane_delta M xs ys t u (fun i j r =>
    wing M xs i z.x z.a (z.b+z.h+r) * wing M ys j z.y z.b (z.k+r)) v _ z.g 0 ?_ ?_
  · intro r hr
    have hr' := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at hr'
    obtain ⟨hx,hy⟩ := hr'
    simp only [zero_add]
    rw [product_plane,wing_sum _ _ _ _ _ _ hx,wing_sum _ _ _ _ _ _ hy]
  · intro n
    simp only [v,← Nat.add_assoc,pow_succ]
    ring

def polynomial (N b c X Y : ℝ) (zs : List Block) := (zs.map (term N b c X Y)).sum

theorem weight_sum (M : ℝ) (xs ys : Axis) (t u : ℝ) (zs : List Block)
    (h : zs.all (covers xs ys) = true) :
    plane M xs ys t u (fun i j => weight M xs ys i j zs) =
      polynomial (51+M) (exp (5*t)) (exp (5*u)) (exp ((51+M)*t)) (exp ((51+M)*u)) zs := by
  induction zs with
  | nil => simp [weight,polynomial,plane,integrate]
  | cons z zs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have a := slice_sum M xs ys t u z h.1
    have b := ih h.2
    simp only [plane,integrate,weight,polynomial,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at a b ⊢
    rw [a,b]

end
end FormalChemResearch.RefinedBMV.Sweep
