module

public import FormalChemResearch.RefinedBMV.Tail.Packet

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix FormalChemResearch.RefinedBMV.Finite

def tab {α : Type} (p : ℕ → α) : Six α := ⟨p 0,p 1,p 2,p 3,p 4,p 5⟩

def count (a b i j : ℕ) := if i = a ∧ b ≤ j then a.choose (j-b) else 0

def bucket (f : Format) (i j : ℕ) : List Piece → Packed
  | [] => atom f 0 0 0
  | z::zs => plus (times (atom f (count z.a z.b i j) 0 0) z.p) (bucket f i j zs)

def tile (f : Format) (zs : List Piece) := tab fun i => tab fun j => bucket f i j zs

def graded (zs : List Piece) := zs.all fun z => decide (z.a+z.b+z.c=5)

def passes (f : Format) (d e : ℕ) (zs : List Piece) :=
  graded zs && split (columns (op f)) (split (op f) (accept f) e) d (tile f zs)

noncomputable section

def realize (p : ℕ → ℕ → ℝ) (s v w : ℝ) :=
  eval (tab fun i => eval (tab (p i)) v w) s 1

theorem realize_add (p q : ℕ → ℕ → ℝ) (s v w : ℝ) :
    realize (fun i j => p i j + q i j) s v w = realize p s v w + realize q s v w := by
  have he (a b : ℕ → ℝ) (x y : ℝ) : eval (tab fun i => a i + b i) x y =
      eval (tab a) x y + eval (tab b) x y := by
    unfold eval tab
    ring
  unfold realize
  simp_rw [he]

set_option maxHeartbeats 5000000 in
theorem realize_one (a b c : ℕ) (h : a+b+c=5) (x s v w : ℝ) :
    realize (fun i j => (count a b i j:ℝ)*x) s v w =
      x*(s*(v+w))^a*v^b*w^c := by
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5-a := by omega
  obtain rfl : c = 5-(a+b) := by omega
  interval_cases a <;> norm_num at hb
  all_goals first | subst b | interval_cases b
  all_goals norm_num [realize,eval,tab,count,Nat.choose]
  all_goals ring

variable {f : Format} {M : ℝ} {zs : List Piece} {u : Value}

theorem coefficients (hp : Encodes f M zs u) (hg : graded zs = true) :
    ∃ p : ℕ → ℕ → ℝ, (∀ i j, Represents f (bucket f i j zs) M 0 (p i j)) ∧
      ∀ s v w, realize p s v w = u (s*(v+w)) v w := by
  induction hp with
  | nil =>
    refine ⟨fun _ _ => 0,fun i j => ?_,fun s v w => ?_⟩
    · simpa [bucket] using atom_rep f M 0 0 0 0
    · simp [realize,eval,tab]
  | @cons z zs x v hx _ ih =>
    simp only [graded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨p,hp,he⟩ := ih hg.2
    refine ⟨fun i j => count z.a z.b i j * x + p i j,fun i j => ?_,fun s b c => ?_⟩
    · exact ((rules f M 0).mul (count z.a z.b i j) hx).add (hp i j)
    · rw [realize_add (fun i j => count z.a z.b i j * x) p,realize_one _ _ _ hg.1,he]

theorem pass_sound (hp : Encodes f M zs u) (hM : 0 ≤ M)
    {d e : ℕ} (hc : passes f d e zs = true)
    {s v w : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ u (s*(v+w)) v w := by
  simp only [passes,Bool.and_eq_true] at hc
  obtain ⟨p,h,he⟩ := coefficients hp hc.1
  have r (i : ℕ) : At (reads f M 0) v w (tab fun j => bucket f i j zs) (eval (tab (p i)) v w) :=
    ⟨tab (p i),⟨h i 0,h i 1,h i 2,h i 3,h i 4,h i 5⟩,rfl⟩
  have test {t : Six Packed} {a : ℝ} (ht : At (reads f M 0) v w t a)
      (ok : split (op f) (accept f) e t = true) : 0 ≤ a := by
    obtain ⟨b,hb,rfl⟩ := ht
    exact split_sound (rules f M 0) (fun hh => sound hh hM le_rfl) e hb ok hv hw
  rw [← he]
  exact split_sound ((rules f M 0).columns_model v w) test d
    (p := tile f zs) (a := tab fun i => eval (tab (p i)) v w)
    ⟨r 0,r 1,r 2,r 3,r 4,r 5⟩ hc.2 hs zero_le_one

end
end FormalChemResearch.RefinedBMV.Sweep
