module

public import FormalChemResearch.RefinedBMV.Tail.Panel
public import FormalChemResearch.RefinedBMV.Finite.Checker

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix Newton Certificate

structure Piece where
  a : ℕ
  b : ℕ
  c : ℕ
  p : Packed

def bundle (f : Format) (xs ys : Axis) (p : Panel) : List Piece :=
  p.map fun z => ⟨z.s,z.v,z.w,collect f (weighted f xs ys z.t) z.l⟩

def debit (f : Format) (i j k l a b c d : ℕ) (v : ℤ) : List Piece :=
  if k=i ∧ l=j then [⟨a,b,c,Radix.atom f v d 0⟩] else []

def account (f : Format) (i j : ℕ) (z : Allocation) :=
  let m := z.move
  debit f i j (m.k-1) m.left m.ls m.lv m.lw z.leftDegree (-(m.a:ℤ)) ++
  debit f i j (m.k+1) m.right m.rs m.rv m.rw z.rightDegree (-(m.b:ℤ)) ++
  debit f i j m.k m.j m.s m.v m.w m.orderField m.c

def remainder (f : Format) (xs ys : Axis) (p : Panel) (qs : List Allocation) (i j : ℕ) :=
  bundle f (xs.take i) (ys.take j) p ++ qs.flatMap (account f i j)

noncomputable section
abbrev Value := ℝ → ℝ → ℝ → ℝ

inductive Encodes (f : Format) (M : ℝ) : List Piece → Value → Prop
  | nil : Encodes f M [] 0
  | cons {z : Piece} {zs : List Piece} {x : ℝ} {v : Value}
      (hx : Represents f z.p M 0 x) (hv : Encodes f M zs v) :
      Encodes f M (z::zs) (fun a b c => x*a^z.a*b^z.b*c^z.c + v a b c)

variable {f : Format} {M : ℝ}

theorem Encodes.append {ps qs : List Piece} {u v : Value}
    (hp : Encodes f M ps u) (hq : Encodes f M qs v) : Encodes f M (ps++qs) (u+v) := by
  induction hp with
  | nil => simpa using hq
  | cons hx _ ih =>
    rw [List.cons_append]
    convert Encodes.cons hx ih using 1
    ext
    simp [add_assoc]

theorem bundle_encodes (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (p : Panel) :
    Encodes f M (bundle f (xs.take i) (ys.take j) p) (sample p (adjusted M xs ys i j)) := by
  induction p with
  | nil => exact Encodes.nil
  | cons z p ih =>
    simp only [bundle,List.map_cons]
    convert Encodes.cons (z := ⟨z.s,z.v,z.w,collect f (weighted f (xs.take i) (ys.take j) z.t) z.l⟩)
      (collect_rep (fun u => weighted_rep f M xs ys i j z.t u) z.l) ih using 1 <;> rfl

theorem debit_encodes (f : Format) (M : ℝ) (i j k l a b c d : ℕ) (v : ℤ) :
    Encodes f M (debit f i j k l a b c d v) (fun s t w =>
      Newton.atom k l ((v:ℝ)*monomial ![s,t,w,M] ![a,b,c,d]) i j) := by
  unfold debit Newton.atom
  split
  · rename_i h
    convert Encodes.cons (z := ⟨a,b,c,Radix.atom f v d 0⟩)
      (atom_rep f M 0 v d 0) Encodes.nil using 1
    ext
    simp [monomial,Fin.prod_univ_succ]
    ring
  · exact Encodes.nil

theorem account_encodes (f : Format) (M : ℝ) (i j : ℕ) (z : Allocation) :
    Encodes f M (account f i j z) (fun s v w => -change ![s,v,w,M] z i j) := by
  unfold account
  dsimp only
  convert ((debit_encodes f M i j (z.move.k-1) z.move.left z.move.ls z.move.lv z.move.lw
    z.leftDegree (-(z.move.a:ℤ))).append (debit_encodes f M i j (z.move.k+1) z.move.right
      z.move.rs z.move.rv z.move.rw z.rightDegree (-(z.move.b:ℤ)))).append
        (debit_encodes f M i j z.move.k z.move.j z.move.s z.move.v z.move.w
          z.move.orderField z.move.c) using 1
  ext
  simp [change,Newton.atom]
  split_ifs <;> ring

theorem accounts_encodes (f : Format) (M : ℝ) (i j : ℕ) (qs : List Allocation) :
    Encodes f M (qs.flatMap (account f i j))
      (fun s v w => -(qs.map (change ![s,v,w,M])).sum i j) := by
  induction qs with
  | nil => simp only [List.flatMap_nil,List.map_nil,List.sum_nil,Pi.zero_apply,neg_zero]; exact Encodes.nil
  | cons z qs ih =>
    rw [List.flatMap_cons]
    convert (account_encodes f M i j z).append ih using 1
    ext
    simp [add_comm]

theorem remainder_encodes (f : Format) (M : ℝ) (xs ys : Axis) (p : Panel)
    (qs : List Allocation) (i j : ℕ) :
    Encodes f M (remainder f xs ys p qs i j) (fun s v w =>
      sample p (adjusted M xs ys i j) s v w - (qs.map (change ![s,v,w,M])).sum i j) :=
  (bundle_encodes f M xs ys i j p).append (accounts_encodes f M i j qs)

theorem direct {p : List Piece} {u : Value} (hp : Encodes f M p u) (hM : 0 ≤ M)
    (ok : (p.all fun z => accept f z.p) = true) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ u a b c := by
  induction hp with
  | nil => exact le_rfl
  | cons hx _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have ht := sound hx hM le_rfl ok.1
    exact add_nonneg (by positivity) (ih ok.2)

end
end FormalChemResearch.RefinedBMV.Sweep
