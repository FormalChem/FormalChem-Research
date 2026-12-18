import TailTable

namespace RefinedBMV.Phase7H.Newton.Sweep
set_option maxHeartbeats 1200000

def Bound (B : ℕ) (M : ℝ) (d h : ℕ) (z : ℤ) (v : ℝ) :=
  ∀ s : ℕ, Sound s B ⟨M,0⟩ ⟨d,0⟩ h z v

variable {B d h a b : ℕ} {M v w : ℝ} {z t : ℤ}

theorem Bound.const (k : ℤ) : Bound B M 0 k.natAbs k k := by
  intro s
  simpa [Exponents.key, mon] using
    (Sound.mono (stride:=s) (B:=B) (r:=⟨M,0⟩) ⟨0,0⟩ k)

theorem Bound.weaken (e : Bound B M d h z v) (hd : d ≤ a) (hh : h ≤ b) :
    Bound B M a b z v :=
  fun s => .weaken (e s) ⟨hd,le_rfl⟩ hh

theorem Bound.add (e : Bound B M d h z v) (g : Bound B M d b t w) :
    Bound B M d (h+b) (z+t) (v+w) :=
  fun s => .add (e s) (g s)

theorem Bound.mul (e : Bound B M d h z v) (g : Bound B M a b t w) :
    Bound B M (d+a) (h*b) (z*t) (v*w) :=
  fun s => (e s).mul (g s)

theorem Bound.sum {α : Type} (l : List α) (m : α → ℕ) (f : α → ℤ) (g : α → ℝ)
    (p : ∀ x ∈ l, Bound B M d (m x) (f x) (g x)) :
    Bound B M d (l.map m).sum (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => simpa using (Bound.const (B:=B) (M:=M) 0).weaken (Nat.zero_le d) (le_refl _)
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (p _ List.mem_cons_self).add (ih (fun y hy => p y (List.mem_cons_of_mem _ hy)))

theorem Bound.x : Bound B M 1 1 B M := by
  intro s
  simpa [Exponents.key, mon] using
    (Sound.mono (stride:=s) (B:=B) (r:=⟨M,0⟩) ⟨1,0⟩ 1)

theorem Bound.affine (x y : ℤ) :
    Bound B M 1 (x.natAbs + y.natAbs) (x*B+y) (x*M+y) := by
  simpa only [mul_one] using
    ((Bound.const (B:=B) (M:=M) x).mul Bound.x).add
      ((Bound.const y).weaken (by decide) le_rfl)

theorem Bound.of_horner (l : List ℤ) :
    Bound B M l.length ((l.map Int.natAbs).sum * 52^l.length)
      (horner (B+51) l) (evalPoly (51+M) l) := by
  induction l with
  | nil => simpa [horner,evalPoly] using (Bound.const (B:=B) (M:=M) 0)
  | cons x l ih =>
    have hn : Bound B M 1 52 (↑(B+51:ℕ)) (51+M) := by
      simpa [add_comm] using (Bound.affine (B:=B) (M:=M) 1 51)
    rw [List.length_cons, List.map_cons, List.sum_cons, horner,evalPoly]
    have he := hn.mul ih
    rw [Nat.add_comm 1] at he
    refine (((Bound.const x).weaken (Nat.zero_le _) le_rfl).add he).weaken le_rfl ?_
    rw [add_mul, pow_succ', Nat.mul_left_comm ((List.map Int.natAbs l).sum) 52]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _

def bounded (r : Rate) : Bool := r.1 ≤ 10 && r.2 ≤ 600

theorem Bound.falling (rs : List Rate) (x : Rate) (hx : bounded x = true)
    (hr : rs.all bounded = true) (i : ℕ) :
    Bound B M i (1024^i) (product (rs.map (rate B)) (rate B x) i)
      (factor (rs.map (rateValue M)) (rateValue M x) i) := by
  induction i generalizing rs with
  | zero => simpa [product,factor] using (Bound.const (B:=B) (M:=M) 1)
  | succ i ih =>
    cases rs with
    | nil =>
      simpa [product,factor] using (Bound.const (B:=B) (M:=M) 1).weaken
        (Nat.zero_le (i+1)) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (i+1) (by decide : 1024 ≠ 0)))
    | cons y rs =>
      simp only [List.all_cons,Bool.and_eq_true] at hr
      have hl : Bound B M 1 1024 ((rate B x:ℤ) - rate B y) (rateValue M x - rateValue M y) := by
        have hh := Bound.affine (B:=B) (M:=M) ((x.1:ℤ)-y.1) ((x.2:ℤ)-y.2)
        have hc := hr.1
        simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at hx hc
        convert hh.weaken le_rfl (b:=1024) (by omega) using 1 <;>
          simp only [rate,rateValue] <;> push_cast <;> ring
      rw [pow_succ']
      have hmul := hl.mul (ih _ hr.2)
      rw [Nat.add_comm 1] at hmul
      simpa only [product,factor,List.map_cons,List.take_succ_cons,List.prod_cons] using
        hmul

end RefinedBMV.Phase7H.Newton.Sweep
