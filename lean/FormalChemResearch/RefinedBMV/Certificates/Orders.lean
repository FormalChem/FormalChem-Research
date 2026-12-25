module

public import FormalChemResearch.RefinedBMV.Charts.Expression
public import FormalChemResearch.RefinedBMV.Certificates.UnitCharts

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open PowerSeries Clearing
noncomputable section

def unscaled (n : ℕ) (r z : ℝ) (u : ℕ) :=
  coeff n (poles (r^5) (z^5) (u/100) (u/10%10) (u%10)) -
    ((n+4).choose 4:ℝ) * ((r^n)^(u/10%10+u%10)*(z^n)^(u%10))

theorem clear_order (n : ℕ) (r z : ℝ) (u : ℕ) (h : u/100+u/10%10+u%10=5) :
    cleared (n:ℝ) (r^5) (z^5) (r^n) (z^n) u =
      24*discr (r^5) (z^5)^4*unscaled n r z u := by
  rw [cleared,pow_right_comm r n 5,pow_right_comm z n 5,
    divided_value _ _ _ _ _ _ _ _ (by decide) h,
    endpoint_value _ _ _ _ _ (by decide),Nat.add_zero,unscaled]
  ring

def completeCode (f : Format) : List Packed → ℕ → Packed
  | [] => fun n => if n = 0 then atom f 1 0 0 else atom f 0 0 0
  | p::ps => Nat.rec (atom f 1 0 0)
      (fun n prev => plus (times p prev) (completeCode f ps (n+1)))

theorem complete_rep {f : Format} {x y : ℝ} {ps : List Packed} {vs : List ℝ}
    (h : List.Forall₂ (fun p v => Represents f p x y v) ps vs) (n : ℕ) :
    Represents f (completeCode f ps n) x y (coeff n (vs.map geom).prod) := by
  induction h generalizing n with
  | nil =>
    cases n with
    | zero => simpa [completeCode] using atom_rep f x y 1 0 0
    | succ n => simpa [completeCode] using atom_rep f x y 0 0 0
  | @cons p v ps vs hp _ ih =>
    induction n with
    | zero =>
      have e : ∀ l : List ℝ, constantCoeff (l.map geom).prod = 1 := by
        intro l
        induction l <;> simp_all [geom]
      rw [coeff_zero_eq_constantCoeff,e]
      simpa [completeCode] using atom_rep f x y 1 0 0
    | succ n jh =>
      rw [List.map_cons,List.prod_cons,geom_step]
      exact (hp.mul jh).add (ih _)

def orderCode (f : Format) (n u : ℕ) :=
  let r := plus (atom f 1 0 0) (atom f 1 1 0)
  let z := plus (atom f 1 0 0) (atom f 1 0 1)
  let i := u/100
  let j := u/10%10
  let k := u%10
  let b := power f r 5
  let c := power f z 5
  let ps := List.replicate i (atom f 1 0 0) ++ List.replicate j b ++ List.replicate k (times b c)
  plus (completeCode f ps n)
    (times (atom f (-((n+4).choose 4:ℤ)) 0 0)
      (times (power f (power f r n) (j+k)) (power f (power f z n) k)))

private theorem join {r : Packed → ℝ → Prop} {a b : List Packed} {c d : List ℝ}
    (h : List.Forall₂ r a c) (g : List.Forall₂ r b d) : List.Forall₂ r (a++b) (c++d) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem order_rep (f : Format) (x y : ℝ) (n u : ℕ) :
    Represents f (orderCode f n u) x y (unscaled n (1+x) (1+y) u) := by
  have a (v : ℤ) : Represents f (atom f v 0 0) x y v := by
    simpa using atom_rep f x y v 0 0
  have h : Represents f (atom f 1 0 0) x y 1 := by simpa using a 1
  have hr : Represents f (plus (atom f 1 0 0) (atom f 1 1 0)) x y (1+x) := by
    simpa using h.add (atom_rep f x y 1 1 0)
  have hz : Represents f (plus (atom f 1 0 0) (atom f 1 0 1)) x y (1+y) := by
    simpa using h.add (atom_rep f x y 1 0 1)
  have rep {p : Packed} {v : ℝ} (g : Represents f p x y v) (k : ℕ) :
      List.Forall₂ (fun p v => Represents f p x y v) (List.replicate k p) (List.replicate k v) := by
    induction k with
    | zero => exact .nil
    | succ k ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons g ih
  have hb := hr.pow 5
  have hc := hz.pow 5
  have hh := complete_rep (join (join (rep h (u/100)) (rep hb (u/10%10)))
    (rep (hb.mul hc) (u%10))) n
  have he := hh.add ((a (-((n+4).choose 4:ℤ))).mul
    (((hr.pow n).pow (u/10%10+u%10)).mul ((hz.pow n).pow (u%10))))
  simpa only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    Int.cast_neg,Int.cast_natCast,neg_mul,← sub_eq_add_neg,orderCode,unscaled,poles] using he

theorem row_unscaled (n : ℕ) (r z x y w : ℝ) (i : Fin 6) :
    row (scale (cleared (n:ℝ) (r^5) (z^5) (r^n) (z^n)) x y w) i =
      24*discr (r^5) (z^5)^4 * row (scale (unscaled n r z) x y w) i := by
  fin_cases i <;> simp only [row,scale,clear_order n r z 014 (by decide),clear_order n r z 023 (by decide),clear_order n r z 032 (by decide),
    clear_order n r z 041 (by decide),clear_order n r z 104 (by decide),clear_order n r z 113 (by decide),
    clear_order n r z 122 (by decide),clear_order n r z 131 (by decide),clear_order n r z 140 (by decide),
    clear_order n r z 203 (by decide),clear_order n r z 212 (by decide),clear_order n r z 221 (by decide),
    clear_order n r z 230 (by decide),clear_order n r z 302 (by decide),clear_order n r z 311 (by decide),
    clear_order n r z 320 (by decide),clear_order n r z 401 (by decide),clear_order n r z 410 (by decide)] <;> ring

def orderFormat (n : ℕ) : Format := ⟨10*n+39,5*n+1,5*n+1⟩

def direct (n : ℕ) (table : Grid) :=
  checkGrid (orderFormat n) (orderCode (orderFormat n) n) table

theorem direct_sound {n : ℕ} {table : Grid} {q : Fin 7} {i : Fin 6}
    (eqn : ∀ (w : Weight) (g : Gaps) (s v z : ℝ),
      let t := chart g q s v z
      row (scale w t.1 t.2.1 t.2.2) i = homogeneous w s v z table)
    (h : direct n table = true) : ClearedBound n q i := by
  intro hn r z hr hz s v w hs hv hw
  dsimp only
  rw [row_unscaled,eqn]
  have hp := grid_sound (order_rep (orderFormat n) (r-1) (z-1) n) (by linarith)
    (by linarith) h hs hv hw
  rw [add_sub_cancel,add_sub_cancel] at hp
  exact mul_nonneg (by positivity) hp

end
end FormalChemResearch.RefinedBMV.Radix
