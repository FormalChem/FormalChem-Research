module

public import FormalChemResearch.RefinedBMV.Tail.Panel

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton

def key (u : ℕ × ℕ) := u.1 + 16*u.2

def bits : Axis → ℕ
  | [] => 0
  | r::rs => if r.1 < 16 then 2^key r ||| bits rs else bits rs

theorem hit {r : ℕ × ℕ} (hr : r.1 < 16) (xs : Axis) (h : (bits xs).testBit (key r) = true) :
    r ∈ xs := by
  induction xs with
  | nil => simp [bits] at h
  | cons t ts ih =>
    rw [bits] at h
    split at h
    · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with e|e
      · have : t = r := by unfold key at e; exact Prod.ext (by omega) (by omega)
        exact List.mem_cons.mpr (Or.inl this.symm)
      · exact List.mem_cons_of_mem _ (ih e)
    · exact List.mem_cons_of_mem _ (ih h)

def spanTest (mask x j d : ℕ) :=
  decide (x < 16) && (List.range (d+1)).all fun k => mask.testBit (key (node x (j+k)))

theorem span_sound {xs : Axis} {x j d : ℕ} (h : spanTest (bits xs) x j d = true)
    (r a : ℕ) (hr : r+a ≤ d) : fitsAxis xs x a (j+r) = true := by
  simp only [spanTest,Bool.and_eq_true,decide_eq_true_eq] at h
  refine List.all_eq_true.mpr fun k hk => decide_eq_true ?_
  rw [Nat.add_assoc]
  exact hit h.1 xs (List.all_eq_true.mp h.2 (r+k) (List.mem_range.mpr
    (by have := List.mem_range.mp hk; omega)))

def within (x y : ℕ) (z : Block) :=
  spanTest x z.x (z.b+z.h) (z.g+z.a) && spanTest y z.y z.k (z.g+z.b)

theorem within_sound {xs ys : Axis} {z : Block} (h : within (bits xs) (bits ys) z = true) :
    covers xs ys z = true := by
  simp only [within,Bool.and_eq_true] at h
  refine List.all_eq_true.mpr fun r hr => ?_
  have e := List.mem_range.mp hr
  simp only [Bool.and_eq_true]
  exact ⟨span_sound h.1 r z.a (by omega),span_sound h.2 r z.b (by omega)⟩

def screen (x y : ℕ) (t : Twist) (u : ℕ) :=
  [014,023,032,041,104,113,122,131,140,203,212,221,230,302,311,320,401,410].contains u &&
  (table u).all fun z => within x y (shift t z)

def enough (xs ys : Axis) (p : Panel) :=
  p.all fun z => z.l.all fun u => screen (bits xs) (bits ys) z.t u.2

theorem enough_sound {xs ys : Axis} {p : Panel} (h : enough xs ys p = true) :
    supported xs ys p = true := by
  refine List.all_eq_true.mpr fun z hz => List.all_eq_true.mpr fun u hu => ?_
  have e := List.all_eq_true.mp (List.all_eq_true.mp h z hz) u hu
  simp only [screen,Bool.and_eq_true,List.all_eq_true] at e
  simp only [available,Bool.and_eq_true,List.all_eq_true]
  refine ⟨e.1,?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  exact within_sound (e.2 a ha)

end FormalChemResearch.RefinedBMV.Sweep
