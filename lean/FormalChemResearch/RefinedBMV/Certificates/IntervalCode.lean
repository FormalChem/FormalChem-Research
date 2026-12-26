module

public import FormalChemResearch.RefinedBMV.Certificates.Bounds

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open PowerSeries Clearing
noncomputable section

def constant (f : Format) (c : ℤ) := atom f c 0 0

theorem const_rep (f : Format) (x y : ℝ) (c : ℤ) :
    Represents f (constant f c) x y c := by simpa [constant] using atom_rep f x y c 0 0

def hornerCode (f : Format) (p : Packed) : List ℕ → Packed
  | [] => constant f 0
  | c::cs => plus (constant f c) (times p (hornerCode f p cs))

theorem horner_rep {f : Format} {p : Packed} {x y a : ℝ} (h : Represents f p x y a)
    (cs : List ℕ) : Represents f (hornerCode f p cs) x y (horner a cs) := by
  induction cs with
  | nil => simpa [hornerCode,horner] using const_rep f x y 0
  | cons c cs ih =>
    simpa [hornerCode,horner] using (const_rep f x y c).add (h.mul ih)

def encCode (f : Format) (p : Packed) (m : ℕ) (u : Bool) :=
  times (power f (plus (constant f 1) p) (height m)) (hornerCode f p (bracket (m%5) u))

theorem enc_rep {f : Format} {p : Packed} {x y a : ℝ} (h : Represents f p x y (a^5-1))
    (m : ℕ) (u : Bool) : Represents f (encCode f p m u) x y (enclosure a m u) := by
  have hp : Represents f (plus (constant f 1) p) x y (a^5) := by
    simpa using (const_rep f x y 1).add h
  exact (hp.pow _).mul (horner_rep h _)

def scaledCode (f : Format) (n u : ℕ) (upper : Bool) :=
  let i := u/100
  let j := u/10%10
  let k := u%10
  let x := atom f 1 1 0
  let y := atom f 1 0 1
  let b := plus (constant f 1) x
  let c := plus (constant f 1) y
  let ps := List.replicate i (constant f 1) ++ List.replicate j b ++ List.replicate k (times b c)
  plus (times (constant f (denominator^2)) (completeCode f ps n))
    (times (constant f (-((n+4).choose 4:ℤ)))
      (times (encCode f x (n*(j+k)) upper) (encCode f y (n*k) upper)))

private theorem concat {r : Packed → ℝ → Prop} {a b : List Packed} {c d : List ℝ}
    (h : List.Forall₂ r a c) (g : List.Forall₂ r b d) : List.Forall₂ r (a++b) (c++d) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem scaled_rep (f : Format) (r z : ℝ) (n u : ℕ) (upper : Bool) :
    Represents f (scaledCode f n u upper) (r^5-1) (z^5-1) (compareWeight n r z u upper) := by
  let x := r^5-1
  let y := z^5-1
  have hx : Represents f (atom f 1 1 0) x y (r^5-1) := by simpa using atom_rep f x y 1 1 0
  have hy : Represents f (atom f 1 0 1) x y (z^5-1) := by simpa using atom_rep f x y 1 0 1
  have h : Represents f (constant f 1) x y 1 := by simpa using const_rep f x y 1
  have hb : Represents f (plus (constant f 1) (atom f 1 1 0)) x y (r^5) := by simpa using h.add hx
  have hc : Represents f (plus (constant f 1) (atom f 1 0 1)) x y (z^5) := by simpa using h.add hy
  have rep {p : Packed} {v : ℝ} (g : Represents f p x y v) (k : ℕ) :
      List.Forall₂ (fun p v => Represents f p x y v) (List.replicate k p) (List.replicate k v) := by
    induction k with
    | zero => exact .nil
    | succ k ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons g ih
  have hh := complete_rep (concat (concat (rep h (u/100)) (rep hb (u/10%10)))
    (rep (hb.mul hc) (u%10))) n
  have he := ((const_rep f x y (denominator^2)).mul hh).add
    ((const_rep f x y (-((n+4).choose 4:ℤ))).mul
      ((enc_rep hx (n*(u/10%10+u%10)) upper).mul (enc_rep hy (n*(u%10)) upper)))
  cases upper <;> simpa only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    Int.cast_neg,Int.cast_natCast,Int.cast_pow,neg_mul,← sub_eq_add_neg,scaledCode,compareWeight,
    poles,envelope,Bool.false_eq_true,↓reduceIte] using he

def lowerCode (f : Format) (n : ℕ) : Linear → Packed
  | [] => constant f 0
  | (c,u)::t => plus (times (constant f c) (scaledCode f n u (decide (0 ≤ c)))) (lowerCode f n t)

noncomputable def lowerForm (n : ℕ) (r z : ℝ) : Linear → ℝ
  | [] => 0
  | (c,u)::t => c*compareWeight n r z u (decide (0 ≤ c)) + lowerForm n r z t

theorem lower_rep (f : Format) (n : ℕ) (r z : ℝ) (t : Linear) :
    Represents f (lowerCode f n t) (r^5-1) (z^5-1) (lowerForm n r z t) := by
  induction t with
  | nil => simpa [lowerCode,lowerForm] using const_rep f (r^5-1) (z^5-1) 0
  | cons a t ih =>
    rcases a with ⟨c,u⟩
    exact ((const_rep _ _ _ c).mul (scaled_rep _ _ _ _ _ _)).add ih

theorem lower_le {n : ℕ} (hn : 25 ≤ n) {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z) (t : Linear) :
    lowerForm n r z t ≤ (denominator:ℝ)^2 * form (unscaled n r z) t := by
  induction t with
  | nil => simp [lowerForm,form]
  | cons a t ih =>
    rcases a with ⟨c,u⟩
    rw [lowerForm,form,mul_add]
    exact add_le_add (compare_bound hn hr hz u c) ih

def lowerGrid (f : Format) (n : ℕ) (g : Grid) :=
  g.all fun t => accept f (lowerCode f n t.2.2.2)

theorem lower_sound {f : Format} {n : ℕ} (hn : 25 ≤ n) {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z)
    {g : Grid} (ok : lowerGrid f n g = true) {s v w : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ homogeneous (unscaled n r z) s v w g := by
  induction g with
  | nil => exact le_rfl
  | cons a g ih =>
    rcases a with ⟨i,j,k,t⟩
    simp only [lowerGrid,List.all_cons,Bool.and_eq_true] at ok
    have ht := sound (lower_rep f n r z t) (sub_nonneg.mpr (one_le_pow₀ hr))
      (sub_nonneg.mpr (one_le_pow₀ hz)) ok.1
    have hp := nonneg_of_mul_nonneg_right (ht.trans (lower_le hn hr hz t))
      (by norm_num [denominator] : (0:ℝ) < (denominator:ℝ)^2)
    rw [homogeneous]
    exact add_nonneg (by positivity) (ih ok.2)

def narrow (n : ℕ) (g : Grid) := lowerGrid ⟨2*n+100,n+2,n+2⟩ n g

theorem narrow_sound {n : ℕ} (hn : 25 ≤ n) {table : Grid} {q : Fin 7} {i : Fin 6}
    (eqn : ∀ (w : Weight) (g : Gaps) (s v z : ℝ),
      let t := chart g q s v z
      row (scale w t.1 t.2.1 t.2.2) i = homogeneous w s v z table)
    (h : narrow n table = true) : ClearedBound n q i := by
  intro hp r z hr hz s v w hs hv hw
  dsimp only
  rw [row_unscaled,eqn]
  exact mul_nonneg (by positivity) (lower_sound hn hr.le hz.le h hs hv hw)

end
end FormalChemResearch.RefinedBMV.Radix
