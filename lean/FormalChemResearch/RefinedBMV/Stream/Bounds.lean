module

public import FormalChemResearch.RefinedBMV.Stream.Source

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Newton Radix

def Bound (f : Format) (M : ℝ) (z : ℤ) (v : ℝ) (d b : ℕ) :=
  ∃ p : Packed, Represents f p M 0 v ∧ p.raw = z ∧ p.dx ≤ d ∧ p.dy = 0 ∧ p.mass ≤ b

variable {f : Format} {M v u : ℝ} {z t : ℤ} {d b e c : ℕ}

theorem Bound.mono (h : Bound f M z v d b) (hd : d ≤ e) (hb : b ≤ c) :
    Bound f M z v e c := by
  obtain ⟨p,h,rfl,hp,hq,hm⟩ := h
  exact ⟨p,h,rfl,hp.trans hd,hq,hm.trans hb⟩

theorem Bound.add (h : Bound f M z v d b) (g : Bound f M t u e c) :
    Bound f M (z+t) (v+u) (max d e) (b+c) := by
  obtain ⟨p,h,rfl,hp,hq,hm⟩ := h
  obtain ⟨q,g,rfl,he,hr,hc⟩ := g
  exact ⟨_,h.add g,rfl,max_le_max hp he,by simp [plus,hq,hr],Nat.add_le_add hm hc⟩

theorem Bound.mul (h : Bound f M z v d b) (g : Bound f M t u e c) :
    Bound f M (z*t) (v*u) (d+e) (b*c) := by
  obtain ⟨p,h,rfl,hp,hq,hm⟩ := h
  obtain ⟨q,g,rfl,he,hr,hc⟩ := g
  exact ⟨_,h.mul g,rfl,Nat.add_le_add hp he,by simp [times,hq,hr],Nat.mul_le_mul hm hc⟩

theorem literal (f : Format) (M : ℝ) (z : ℤ) : Bound f M z z 0 z.natAbs :=
  ⟨atom f z 0 0,by simpa using atom_rep f M 0 z 0 0,by simp [Radix.atom],le_rfl,rfl,le_rfl⟩

theorem zero_bound (f : Format) (M : ℝ) (d b : ℕ) : Bound f M 0 0 d b := by
  simpa using (literal f M 0).mono (Nat.zero_le d) (Nat.zero_le b)

theorem affine (f : Format) (M : ℝ) (a b : ℤ) :
    Bound f M (a*base f.bits+b) (a*M+b) 1 (a.natAbs+b.natAbs) := by
  have h : Bound f M (a*base f.bits) (a*M) 1 a.natAbs :=
    ⟨atom f a 1 0,by simpa using atom_rep f M 0 a 1 0,by simp [Radix.atom],le_rfl,rfl,le_rfl⟩
  exact h.add (literal f M b)

def rate (B : ℕ) (r : ℕ × ℕ) := Nat.add (Nat.mul B r.1) r.2
def small (r : ℕ × ℕ) := decide (r.1 ≤ 16 ∧ r.2 ≤ 1008)

theorem factor_bound (f : Format) (M : ℝ) {x y : ℕ × ℕ}
    (hx : small x = true) (hy : small y = true) :
    Bound f M ((rate (base f.bits) x:ℤ)-rate (base f.bits) y) (value M x-value M y) 1 1024 := by
  obtain ⟨ha,hb⟩ := of_decide_eq_true hx
  obtain ⟨hc,hd⟩ := of_decide_eq_true hy
  have e := affine f M ((x.1:ℤ)-y.1) ((x.2:ℤ)-y.2)
  convert e.mono le_rfl (show ((x.1:ℤ)-y.1).natAbs + ((x.2:ℤ)-y.2).natAbs ≤ 1024 by omega) using 1
  · simp only [rate,Nat.mul_eq,Nat.add_eq,Nat.cast_add,Nat.cast_mul]
    ring
  · simp only [value,Int.cast_sub,Int.cast_natCast]
    ring

def poly (N : ℕ) : List ℤ → ℤ
  | [] => 0
  | z::l => z + (N:ℤ)*poly N l

def size : List ℤ → ℕ
  | [] => 0
  | z::l => z.natAbs + 52 * size l

theorem poly_bound (f : Format) (M : ℝ) (l : List ℤ) :
    Bound f M (poly (base f.bits+51) l) (polynomial (51+M) l) l.length (size l) := by
  induction l with
  | nil => exact zero_bound _ _ _ _
  | cons a l ih =>
    have h : Bound f M (↑(base f.bits+51:ℕ)) (51+M) 1 52 := by
      simpa [add_comm] using affine f M 1 51
    simpa [poly,polynomial,size,add_comm 1] using (literal f M a).add (h.mul ih)

def product (x : ℕ) : List ℕ → ℤ
  | [] => 1
  | a::l => if x == a then 0 else ((x:ℤ)-a)*product x l

theorem product_eq (x : ℕ) (l : List ℕ) :
    product x l = (l.map fun (a : ℕ) => (x:ℤ)-a).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [product,List.map_cons,List.prod_cons,ih]
    split
    · simp_all
    · rfl

theorem product_bound (f : Format) (M : ℝ) {x : ℕ × ℕ} {l : Axis}
    (hx : small x = true) (hl : l.all small = true) :
    Bound f M (product (rate (base f.bits) x) (l.map (rate (base f.bits))))
      ((l.map fun t => value M x - value M t).prod) l.length (1024^l.length) := by
  rw [product_eq]
  induction l with
  | nil => simpa using literal f M 1
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hl
    rw [List.map_cons,List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
      List.length_cons,pow_succ',Nat.add_comm l.length]
    exact (factor_bound f M hx hl.1).mul (ih hl.2)

end FormalChemResearch.RefinedBMV.Stream
