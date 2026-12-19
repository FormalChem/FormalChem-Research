import Stage8Universal.Core.LeafDefs

namespace Stage8Universal.Core

abbrev Interval := Nat × Nat

def contiguous : Nat → List Interval → Bool
  | a, [] => a == Q
  | a, (l,r) :: xs => a == l && decide (l < r) && contiguous r xs

def rootBox (x y : Interval) (inv : Bool) : Box := ⟨x.1,x.2,y.1,y.2,inv⟩

def rootRow (x : Interval) (ys : List Interval) :=
  (ys.map fun y => rootBox x y false) ++ (ys.map fun y => rootBox x y true)

def roots (xs ys : List Interval) := xs.flatMap fun x => rootRow x ys

set_option genCtorIdx false in
inductive Method
  | simple | tail | coarse | profile

set_option genCtorIdx false in
inductive Tree
  | leaf (method : Method)
  | fork (vertical : Bool) (left right : Tree)

def Box.child (b : Box) (vertical right : Bool) : Box :=
  if vertical then
    let m := (b.u+b.v)/2
    { b with u := if right then m else b.u, v := if right then b.v else m }
  else
    let m := (b.r+b.t)/2
    { b with r := if right then m else b.r, t := if right then b.t else m }

def Box.even (b : Box) (vertical : Bool) :=
  (if vertical then b.u+b.v else b.r+b.t) % 2 == 0

def Tree.valid : Tree → Box → Bool
  | .leaf _, _ => true
  | .fork axis l r, b =>
    b.even axis && l.valid (b.child axis false) && r.valid (b.child axis true)

def Tree.size : Tree → Nat
  | .leaf _ => 1
  | .fork _ l r => l.size + r.size

def matched : List Box → List Tree → Bool
  | [], [] => true
  | b :: bs, t :: ts => t.valid b && matched bs ts
  | _, _ => false

theorem matched_mem {bs : List Box} {ts : List Tree} (h : matched bs ts = true)
    {b : Box} (hb : b ∈ bs) : ∃ t, (b,t) ∈ bs.zip ts ∧ t.valid b = true := by
  induction bs generalizing ts with
  | nil => simp at hb
  | cons c cs ih =>
    cases ts with
    | nil => simp [matched] at h
    | cons t ts =>
      simp only [matched, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl|hm
      · exact ⟨t, List.mem_cons_self, h.1⟩
      · obtain ⟨s,hs,hv⟩ := ih h.2 hm
        exact ⟨s, List.mem_cons_of_mem _ hs, hv⟩

end Stage8Universal.Core
