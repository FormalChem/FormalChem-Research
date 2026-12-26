module

public import FormalChemResearch.RefinedBMV.Finite.Six

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Finite
open Radix
noncomputable section

def op (f : Format) : Ops Packed :=
  ⟨plus,fun n p => times (atom f n 0 0) p⟩

def reads (f : Format) (x y : ℝ) (p : Packed) (a : ℝ) := Represents f p x y a

theorem rules (f : Format) (x y : ℝ) : Models (op f) (reads f x y) := by
  constructor
  · exact fun hp hq => Represents.add hp hq
  · intro n p a h
    simpa only [pow_zero,mul_one,Int.cast_natCast] using!
      ((atom_rep f x y n 0 0).mul h)

def combine (f : Format) (p : ℕ → Packed) (a b c : Packed) : Grid → Packed
  | [] => atom f 0 0 0
  | (i,j,k,t)::g =>
    plus (times (times (times (collect f p t) (power f a i)) (power f b j)) (power f c k))
      (combine f p a b c g)

theorem combine_rep {f : Format} {p : ℕ → Packed} {w : Weight} {x y : ℝ}
    (h : ∀ i, Represents f (p i) x y (w i)) {A B C : Packed} {a b c : ℝ}
    (ha : Represents f A x y a) (hb : Represents f B x y b) (hc : Represents f C x y c)
    (g : Grid) : reads f x y (combine f p A B C g) (homogeneous w a b c g) := by
  induction g with
  | nil => simpa [combine,reads,homogeneous] using atom_rep f x y 0 0 0
  | cons u g ih =>
    rcases u with ⟨i,j,k,t⟩
    exact ((((collect_rep h t).mul (ha.pow i)).mul (hb.pow j)).mul (hc.pow k)).add ih

abbrev Sheet := Six (Six Grid)

def check (f : Format) (p : ℕ → Packed) (a b c : Packed) (g : Sheet) (d e : ℕ) :=
  split (columns (op f)) (split (op f) (accept f) e) d
    (g.map (Six.map (combine f p a b c)))

def interpret (g : Sheet) (w : Weight) (a b c s v z : ℝ) :=
  eval (g.map fun u => eval (u.map (homogeneous w a b c)) v z) s 1

theorem rel_map {α β : Type} {R : β → ℝ → Prop} {p : α → β} {v : α → ℝ}
    (h : ∀ t, R (p t) (v t)) (g : Six α) : Rel R (g.map p) (g.map v) :=
  ⟨h _,h _,h _,h _,h _,h _⟩

theorem check_sound {f : Format} {p : ℕ → Packed} {w : Weight} {x y : ℝ}
    (h : ∀ i, Represents f (p i) x y (w i)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {A B C : Packed} {a b c : ℝ}
    (ha : Represents f A x y a) (hb : Represents f B x y b) (hc : Represents f C x y c)
    {g : Sheet} {d e : ℕ} (ok : check f p A B C g d e = true)
    {s v z : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ interpret g w a b c s v z := by
  have test {t : Six Packed} {r : ℝ} (ht : At (reads f x y) v z t r)
      (he : split (op f) (accept f) e t = true) : 0 ≤ r := by
    obtain ⟨b',h',rfl⟩ := ht
    exact split_sound (rules f x y) (fun hp => Radix.sound hp hx hy) e h' he hv hz
  have hr (t : Six Grid) : At (reads f x y) v z
      (t.map (combine f p A B C)) (eval (t.map (homogeneous w a b c)) v z) :=
    ⟨_,rel_map (combine_rep h ha hb hc) t,rfl⟩
  exact split_sound ((rules f x y).columns_model v z) test d (rel_map hr g) ok hs zero_le_one

end
end FormalChemResearch.RefinedBMV.Finite
