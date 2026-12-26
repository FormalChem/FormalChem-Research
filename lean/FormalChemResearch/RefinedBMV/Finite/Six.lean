module

public import FormalChemResearch.RefinedBMV.Certificates.Orders

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Finite
open Radix

structure Six (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  c4 : α
  c5 : α

structure Ops (α : Type) where
  add : α → α → α
  mul : ℕ → α → α

structure Models {α : Type} (o : Ops α) (R : α → ℝ → Prop) : Prop where
  add : ∀ {p q x y}, R p x → R q y → R (o.add p q) (x+y)
  mul : ∀ n, ∀ {p x}, R p x → R (o.mul n p) (n*x)

variable {α : Type} {o : Ops α} {R : α → ℝ → Prop}

def Six.zip (g : α → α → α) (p q : Six α) : Six α :=
  ⟨g p.c0 q.c0,g p.c1 q.c1,g p.c2 q.c2,g p.c3 q.c3,g p.c4 q.c4,g p.c5 q.c5⟩

def Six.map {β : Type} (g : α → β) (p : Six α) : Six β :=
  ⟨g p.c0,g p.c1,g p.c2,g p.c3,g p.c4,g p.c5⟩

def columns (op : Ops α) : Ops (Six α) :=
  ⟨Six.zip op.add,fun n => Six.map (op.mul n)⟩

def eval (p : Six ℝ) (x y : ℝ) :=
  p.c0*x^0*y^5 + p.c1*x^1*y^4 + p.c2*x^2*y^3 + p.c3*x^3*y^2 + p.c4*x^4*y^1 + p.c5*x^5*y^0

structure Rel (R : α → ℝ → Prop) (p : Six α) (a : Six ℝ) : Prop where
  c0 : R p.c0 a.c0
  c1 : R p.c1 a.c1
  c2 : R p.c2 a.c2
  c3 : R p.c3 a.c3
  c4 : R p.c4 a.c4
  c5 : R p.c5 a.c5

def At (R : α → ℝ → Prop) (x y : ℝ) (p : Six α) (a : ℝ) :=
  ∃ b, Rel R p b ∧ eval b x y = a

theorem Models.columns_model (h : Models o R) (x y : ℝ) :
    Models (columns o) (At R x y) := by
  constructor
  · rintro p q u v ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨Six.zip (·+·) a b,⟨h.add ha.c0 hb.c0,
      h.add ha.c1 hb.c1,
      h.add ha.c2 hb.c2,
      h.add ha.c3 hb.c3,
      h.add ha.c4 hb.c4,
      h.add ha.c5 hb.c5⟩,?_⟩
    simp only [eval,Six.zip]
    ring
  · rintro n p u ⟨a,ha,rfl⟩
    refine ⟨Six.map (fun z => n*z) a,⟨h.mul n ha.c0,
      h.mul n ha.c1,
      h.mul n ha.c2,
      h.mul n ha.c3,
      h.mul n ha.c4,
      h.mul n ha.c5⟩,?_⟩
    simp only [eval,Six.map]
    ring

def realOps : Ops ℝ := ⟨(·+·),fun n a => n*a⟩

def high (op : Ops α) (p : Six α) : Six α :=
  ⟨op.add (p.c0) (op.add (p.c1) (op.add (p.c2) (op.add (p.c3) (op.add (p.c4) (p.c5))))),
   op.add (p.c1) (op.add (op.mul 2 p.c2) (op.add (op.mul 3 p.c3) (op.add (op.mul 4 p.c4) (op.mul 5 p.c5)))),
   op.add (p.c2) (op.add (op.mul 3 p.c3) (op.add (op.mul 6 p.c4) (op.mul 10 p.c5))),
   op.add (p.c3) (op.add (op.mul 4 p.c4) (op.mul 10 p.c5)),
   op.add (p.c4) (op.mul 5 p.c5),
   p.c5⟩

theorem Rel.high_rel (h : Models o R) {p a} (hp : Rel R p a) :
    Rel R (high o p) (high realOps a) :=
  ⟨h.add (hp.c0) (h.add (hp.c1) (h.add (hp.c2) (h.add (hp.c3) (h.add (hp.c4) (hp.c5))))),
   h.add (hp.c1) (h.add (h.mul 2 hp.c2) (h.add (h.mul 3 hp.c3) (h.add (h.mul 4 hp.c4) (h.mul 5 hp.c5)))),
   h.add (hp.c2) (h.add (h.mul 3 hp.c3) (h.add (h.mul 6 hp.c4) (h.mul 10 hp.c5))),
   h.add (hp.c3) (h.add (h.mul 4 hp.c4) (h.mul 10 hp.c5)),
   h.add (hp.c4) (h.mul 5 hp.c5),
   hp.c5⟩

theorem high_eval (p : Six ℝ) (x y : ℝ) :
    eval (high realOps p) x y = eval p (x+y) y := by
  norm_num [eval,high,realOps]
  ring

def low (op : Ops α) (p : Six α) : Six α :=
  ⟨p.c0,
   op.add (op.mul 5 p.c0) (p.c1),
   op.add (op.mul 10 p.c0) (op.add (op.mul 4 p.c1) (p.c2)),
   op.add (op.mul 10 p.c0) (op.add (op.mul 6 p.c1) (op.add (op.mul 3 p.c2) (p.c3))),
   op.add (op.mul 5 p.c0) (op.add (op.mul 4 p.c1) (op.add (op.mul 3 p.c2) (op.add (op.mul 2 p.c3) (p.c4)))),
   op.add (p.c0) (op.add (p.c1) (op.add (p.c2) (op.add (p.c3) (op.add (p.c4) (p.c5)))))⟩

theorem Rel.low_rel (h : Models o R) {p a} (hp : Rel R p a) :
    Rel R (low o p) (low realOps a) :=
  ⟨hp.c0,
   h.add (h.mul 5 hp.c0) (hp.c1),
   h.add (h.mul 10 hp.c0) (h.add (h.mul 4 hp.c1) (hp.c2)),
   h.add (h.mul 10 hp.c0) (h.add (h.mul 6 hp.c1) (h.add (h.mul 3 hp.c2) (hp.c3))),
   h.add (h.mul 5 hp.c0) (h.add (h.mul 4 hp.c1) (h.add (h.mul 3 hp.c2) (h.add (h.mul 2 hp.c3) (hp.c4)))),
   h.add (hp.c0) (h.add (hp.c1) (h.add (hp.c2) (h.add (hp.c3) (h.add (hp.c4) (hp.c5)))))⟩

theorem low_eval (p : Six ℝ) (x y : ℝ) :
    eval (low realOps p) x y = eval p x (x+y) := by
  norm_num [eval,low,realOps]
  ring


def every (test : α → Bool) (p : Six α) :=
  test p.c0 && test p.c1 && test p.c2 && test p.c3 && test p.c4 && test p.c5

def split (op : Ops α) (test : α → Bool) : ℕ → Six α → Bool
  | 0, p => every test p
  | n+1, p => every test p ||
      (split op test n (high op p) && split op test n (low op p))

theorem split_sound {test : α → Bool} (h : Models o R)
    (ht : ∀ {p a}, R p a → test p = true → 0 ≤ a) (n : ℕ)
    {p : Six α} {a : Six ℝ} (hp : Rel R p a) (hc : split o test n p = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ eval a x y := by
  have direct {b : Six ℝ} {q : Six α} (hq : Rel R q b) (he : every test q = true)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ eval b u v := by
    simp only [every,Bool.and_eq_true] at he
    obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := he
    have h0 := ht hq.c0 h₀
    have h1 := ht hq.c1 h₁
    have h2 := ht hq.c2 h₂
    have h3 := ht hq.c3 h₃
    have h4 := ht hq.c4 h₄
    have h5 := ht hq.c5 h₅
    unfold eval
    positivity
  induction n generalizing p a x y with
  | zero => exact direct hp hc hx hy
  | succ n ih =>
    simp only [split,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with he|⟨hl,hr⟩
    · exact direct hp he hx hy
    rcases le_total y x with hxy|hxy
    · simpa only [high_eval,sub_add_cancel] using
        ih (hp.high_rel h) hl (sub_nonneg.mpr hxy) hy
    · simpa only [low_eval,add_sub_cancel] using
        ih (hp.low_rel h) hr hx (sub_nonneg.mpr hxy)

end FormalChemResearch.RefinedBMV.Finite
