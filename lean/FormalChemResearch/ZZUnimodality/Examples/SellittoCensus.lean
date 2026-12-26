module

public import FormalChemResearch.ZZUnimodality.Examples.Sellitto
public import FormalChemResearch.ZZUnimodality.Blocks.Identity

@[expose] public section
namespace FormalChemResearch.ZZ.Sellitto
open Blocks Polynomial

/-- A drawing fixes which angular child is present at every one-child node. -/
inductive Drawing where
  | tip
  | left (c : Drawing)
  | right (c : Drawing)
  | fork (l r : Drawing)

namespace Drawing

def cells (a : Cell) (i : Fin 6) : Drawing → System
  | tip => {a}
  | left c => insert a (c.cells (a+dir (i+2)) (i+2+3))
  | right c => insert a (c.cells (a+dir (i+4)) (i+4+3))
  | fork c d => insert a (c.cells (a+dir (i+2)) (i+2+3) ∪ d.cells (a+dir (i+4)) (i+4+3))

theorem growth (a : Cell) (i : Fin 6) (c : Drawing) : Growth a i (c.cells a i) := by
  induction c generalizing a i with
  | tip => exact .leaf
  | left c h => exact .left (h _ _)
  | right c h => exact .right (h _ _)
  | fork c d h k => exact .fork (h _ _) (k _ _)

def plus : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | a::xs, b::ys => (a+b)::plus xs ys

def times (ys : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a::xs => plus (ys.map (a * ·)) (0::times ys xs)

noncomputable def evalList : List ℕ → ℕ[X]
  | [] => 0
  | a::xs => C a + X * evalList xs

theorem lookup (xs : List ℕ) (n : ℕ) : (evalList xs).coeff n = xs[n]?.getD 0 := by
  induction xs generalizing n with
  | nil => simp [evalList]
  | cons a xs ih =>
    cases n with
    | zero => simp [evalList]
    | succ n => simp [evalList,coeff_X_mul,ih]

theorem add (xs ys : List ℕ) : evalList (plus xs ys) = evalList xs + evalList ys := by
  induction xs generalizing ys with
  | nil => simp [plus,evalList]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,evalList]
    | cons b ys => rw [plus,evalList,evalList,evalList,ih,map_add]; ring

theorem scale (xs : List ℕ) (a : ℕ) : evalList (xs.map (a * ·)) = C a * evalList xs := by
  induction xs with
  | nil => simp [evalList]
  | cons b xs ih => rw [List.map_cons,evalList,evalList,map_mul,ih]; ring

theorem mul (xs ys : List ℕ) : evalList (times ys xs) = evalList xs * evalList ys := by
  induction xs with
  | nil => simp [times,evalList]
  | cons a xs ih => rw [times,add,scale,evalList,evalList,ih,map_zero]; ring

def compute : Drawing → List ℕ × List ℕ
  | tip => ([1],[1,1])
  | left c | right c =>
    let z := compute c
    (plus z.1 z.2, times z.1 [1,1])
  | fork c d =>
    let x := compute c
    let y := compute d
    (times (plus y.1 y.2) (plus x.1 x.2), times (times y.1 x.1) [1,1])

theorem profile (a : Cell) (i : Fin 6) (c : Drawing) (h : Catacondensed (c.cells a i)) :
    usingSide (c.cells a i) (side a i) = evalList c.compute.1 ∧
    avoidingSide (c.cells a i) (side a i) = evalList c.compute.2 := by
  have one : evalList [1,1] = 1+X := by simp [evalList]
  induction c generalizing a i with
  | tip => simpa [compute,cells,evalList] using leaf_profile a i
  | left c ih =>
    have b := c.growth (a+dir (i+2)) (i+2+3)
    have e := angular_profile (a := a) (i := i) (k := 2) (Or.inl rfl) b h
    obtain ⟨u,v⟩ := ih _ _ (b.catacondensed_of_subset h (Finset.subset_insert ..))
    rw [side_add_opposite] at u v
    simpa only [compute,cells,add,mul,one,u,v] using e
  | right c ih =>
    have b := c.growth (a+dir (i+4)) (i+4+3)
    have e := angular_profile (a := a) (i := i) (k := 4) (Or.inr rfl) b h
    obtain ⟨u,v⟩ := ih _ _ (b.catacondensed_of_subset h (Finset.subset_insert ..))
    rw [side_add_opposite] at u v
    simpa only [compute,cells,add,mul,one,u,v] using e
  | fork c d ih jh =>
    have b := c.growth (a+dir (i+2)) (i+2+3)
    have f := d.growth (a+dir (i+4)) (i+4+3)
    have e := fork_profile (a := a) (i := i) b f h
    obtain ⟨u,v⟩ := ih _ _ (b.catacondensed_of_subset h (Finset.subset_union_left.trans (Finset.subset_insert ..)))
    obtain ⟨w,z⟩ := jh _ _ (f.catacondensed_of_subset h (Finset.subset_union_right.trans (Finset.subset_insert ..)))
    rw [side_add_opposite] at u v w z
    simpa only [compute,cells,add,mul,one,u,v,w,z] using e

theorem census (a : Cell) (i : Fin 6) (c : Drawing) (h : Catacondensed (c.cells a i)) (n : ℕ) :
    (zzPoly (c.cells a i)).coeff n = (plus c.compute.1 c.compute.2)[n]?.getD 0 := by
  obtain ⟨u,v⟩ := c.profile a i h
  rw [split_on_edge _ (side a i),u,v,← add,lookup]

end Drawing
open Drawing

def drawing : Drawing :=
  (left (left (fork (right tip) (right (left (right (fork (fork (fork (right (left (right (fork (left tip) (left tip))))) (left (right (left (fork (right tip) (right tip)))))) (fork (right (left (right (fork (right tip) (left tip))))) (left (right (left (fork (right tip) (left tip))))))) (right (left (right (fork (right tip) (left tip))))))))))))

set_option maxRecDepth 20000 in
theorem same_system : drawing.cells (-3,1) 4 = sellittoC52 := by decide +kernel

theorem sellitto_coeff (n : ℕ) :
    (zzPoly sellittoC52).coeff n = (plus drawing.compute.1 drawing.compute.2)[n]?.getD 0 := by
  rw [← same_system]
  exact drawing.census _ _ (same_system.symm ▸ sellitto_geometry.2.1) n

set_option maxRecDepth 20000 in
theorem sellitto_tail : (zzPoly sellittoC52).coeff 25 ≥ 57957 ∧
    (zzPoly sellittoC52).coeff 26 ≤ 201 ∧ (zzPoly sellittoC52).coeff 27 = 1 := by
  simp only [sellitto_coeff]
  decide +kernel

private theorem obstruction (p : ℕ[X]) (l : p.coeff 25 ≥ 57957) (m : p.coeff 26 ≤ 201)
    (r : p.coeff 27 = 1) : ¬ LogConcave p := by
  intro h
  have e := h 25
  change p.coeff 25 * p.coeff 27 ≤ p.coeff 26 ^ 2 at e
  rw [r,mul_one] at e
  have bound := Nat.pow_le_pow_left m 2
  omega

theorem sellitto_not_log_concave : ¬LogConcave (zzPoly sellittoC52) :=
  obstruction _ sellitto_tail.1 sellitto_tail.2.1 sellitto_tail.2.2

end FormalChemResearch.ZZ.Sellitto
