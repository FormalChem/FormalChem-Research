module

public import FormalChemResearch.FancherHorowitz.PolynomialFlow
public import FormalChemResearch.FancherHorowitz.Certificates.Orthants

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset
abbrev Fan (r c : ℕ) := Fin r → Fin c → ℤ
variable {n m : ℕ}
def bend (A : Fan n m) (i j : Fin n) : Fan n m := fun k =>
  fun a => A k a + (if k = i then A j a else 0)
def Spans (A : Fan n m) (z : Fin m → ℝ) :=
  ∃ t : Fin n → ℝ, (∀ k, 0 ≤ t k) ∧ ∀ i, z i = ∑ k, t k * A k i

theorem Spans.split {A : Fan n m} {z : Fin m → ℝ} (h : Spans A z)
    {i j} (hne : i ≠ j) : Spans (bend A i j) z ∨ Spans (bend A j i) z := by
  obtain ⟨x,hx,he⟩ := h
  have aux (i j : Fin n) (hij : i ≠ j) (hle : x i ≤ x j) : Spans (bend A i j) z := by
    let y (k) := x k - if k = j then x i else 0
    have hy : y i = x i := by simp [y,hij]
    refine ⟨y,fun k => sub_nonneg.mpr (by split <;> subst_vars <;> first | exact hle | exact hx _),?_⟩
    intro a
    rw [he]
    simp only [bend, Int.cast_add, Int.cast_ite, Int.cast_zero, mul_add, sum_add_distrib,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, hy]
    simp [y, sub_mul, ite_mul, sum_sub_distrib]
  exact (le_total (x i) (x j)).imp (aux i j hne) (aux j i hne.symm)

abbrev Left := Fan 4 5
abbrev Right := Fan 3 3
def testPair (x y : Pt) (a : V → ℤ) (b : K → ℤ) :=
  ∑ u, a u * ∑ k, (x.mass * y.mat u k - y.mass * x.mat u k) * b k
inductive Cone
  | leaf : Mix → Cone
  | left : Fin 4 → Fin 4 → Cone → Cone → Cone
  | right : Fin 3 → Fin 3 → Cone → Cone → Cone

def Cone.check (xs : List Pt) (x : Pt) (t : Cone) (L : Left) (R : Right) : Bool :=
  match t with
  | .left i j a b => i != j && a.check xs x (bend L i j) R && b.check xs x (bend L j i) R
  | .right i j a b => i != j && a.check xs x L (bend R i j) && b.check xs x L (bend R j i)
  | .leaf l =>
    let y := mix xs l
    proper xs l && decide (0 < y.mass) && decide (∀ i j, 0 ≤ testPair x y (L i) (R j))

variable {u : V → ℝ} {d : K → ℝ} {b : ℝ} {A : Left} {C : Right}

private theorem compare_points (p q : Pt) (hu : Spans A u) (hd : Spans C d)
    (h : ∀ i j, 0 ≤ testPair p q (A i) (C j)) :
    (q.mass : ℝ) * value u d b p ≤ (p.mass : ℝ) * value u d b q := by
  obtain ⟨x,hx,hu⟩ := hu
  obtain ⟨y,hy,hd⟩ := hd
  let R (a : V) (k : K) : ℝ := p.mass * (q.mat a k : ℝ) - q.mass * (p.mat a k : ℝ)
  have eq (i j) : (testPair p q (A i) (C j) : ℝ) =
      ∑ a, (A i a : ℝ) * ∑ k, R a k * C j k := by simp [testPair,R]
  have hn : 0 ≤ ∑ i, x i * ∑ j, y j * (testPair p q (A i) (C j) : ℝ) :=
    sum_nonneg fun i _ => mul_nonneg (hx _) (sum_nonneg fun j _ =>
      mul_nonneg (hy _) (by exact_mod_cast h i j))
  have hj (i) : (∑ j, y j * (testPair p q (A i) (C j) : ℝ)) =
      ∑ a, (A i a : ℝ) * ∑ k, R a k * d k := by
    simp only [eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp only [hd, mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  have hn' : 0 ≤ ∑ a, u a * ∑ k, R a k * d k := by
    apply hn.trans_eq
    simp only [hj]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, hu]
    simp only [sum_mul, mul_assoc]
  rw [← sub_nonneg]
  apply hn'.trans_eq
  simp only [value, R, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, mul_sub]
  have pull (M : Mat) (n : ℤ) :
      (∑ a, u a * (n * ∑ k, (M a k : ℝ) * d k)) =
      n * ∑ a, u a * ∑ k, (M a k : ℝ) * d k := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [pull, pull]
  ring

theorem Cone.sound {B : List Pt} {p : Pt} (t : Cone) (ht : t.check B p A C)
    (hp : 0 < p.mass) (hu : Spans A u) (hd : Spans C d)
    (hl : Loss u d b B) : value u d b p < 0 := by
  induction t generalizing A C with
  | leaf w =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hq := loss_mix _ _ _ hl w ht.1.1
    exact neg_of_mul_neg_right ((compare_points p _ hu hd ht.2).trans_lt
      (mul_neg_of_pos_of_neg (by exact_mod_cast hp) hq)) (by exact_mod_cast ht.1.2.le)
  | left i j l r il ir =>
    simp only [check, Bool.and_eq_true, bne_iff_ne] at ht
    exact (hu.split ht.1.1).elim (fun h => il ht.1.2 h hd) fun h => ir ht.2 h hd
  | right i j l r il ir =>
    simp only [check, Bool.and_eq_true, bne_iff_ne] at ht
    exact (hd.split ht.1.1).elim (fun h => il ht.1.2 hu h) fun h => ir ht.2 hu h

def sgn : Bool → ℤ := fun b => if b then -1 else 1
def leftFan (v : Fin 4 → Bool) : Left := fun i j =>
  if j = 0 then -sgn (v i) else if i.succ = j then sgn (v i) else 0
def rightFan (v : K → Bool) : Right := fun i j => if i = j then sgn (v i) else 0
def certify (xs : List Pt) (x : Pt) (cs : List Cone) :=
  decide (0 < x.mass) && decide (∀ a b c d e f g : Bool,
    let k := 32*(b ^^ a).toNat + 16*(c ^^ a).toNat + 8*(d ^^ a).toNat +
      4*(e ^^ a).toNat + 2*(f ^^ a).toNat + (g ^^ a).toNat
    (cs[k]?.getD (.leaf [])).check xs x (leftFan (tuple4 a b c d)) (rightFan (three e f g)))

theorem certified {B : List Pt} {p : Pt} {trees : List Cone} (h : certify B p trees)
    (hu : ∑ a, u a = 0) (hl : Loss u d b B) : value u d b p < 0 := by
  have rep (z : ℝ) : |z| * (sgn (decide (z < 0)) : ℝ) = z := by
    by_cases hz : z < 0
    · simp [sgn,hz,abs_of_neg hz]
    simp [sgn,hz,abs_of_nonneg (le_of_not_gt hz)]
  let t (i : Fin 4) := decide (u i.succ < 0)
  let s (j : K) := decide (d j < 0)
  have h1 : Spans (leftFan t) u := by
    refine ⟨fun i => |u i.succ|,fun _ => abs_nonneg _,?_⟩
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ] at hu
      simp [leftFan,t,rep]
      exact eq_neg_of_add_eq_zero_left hu
    · simp [leftFan, t, mul_ite, rep]
  have h2 : Spans (rightFan s) d := by
    refine ⟨fun j => |d j|, fun _ => abs_nonneg _, fun k => ?_⟩
    simp [rightFan,s,mul_ite,rep]
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv := h.2 (t 0) (t 1) (t 2) (t 3) (s 0) (s 1) (s 2)
  rw [show tuple4 (t 0) (t 1) (t 2) (t 3) = t by funext i; fin_cases i <;> rfl,
      show three (s 0) (s 1) (s 2) = s by funext i; fin_cases i <;> rfl] at hv
  exact Cone.sound _ hv h.1 h1 h2 hl

def convertCell : Certificates.Five.Partition → Cone
  | .weights l => .leaf l
  | .bisect true i j a b => .left (Fin.ofNat 4 i) (Fin.ofNat 4 j) (convertCell a) (convertCell b)
  | .bisect false i j a b => .right (Fin.ofNat 3 i) (Fin.ofNat 3 j) (convertCell a) (convertCell b)

def readPt (p : Certificates.Five.Point) : Pt :=
  ⟨(p[0]?.getD 0 : ℕ), fun i j => (p[1+3*i.val+j.val]?.getD 0 : ℕ)⟩

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
