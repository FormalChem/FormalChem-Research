module

public import FormalChemResearch.ZZUnimodality.Certificates.Rules

@[expose] public section
namespace FormalChemResearch.ZZ.Enclosure
noncomputable section

def odds (cs : List Sample) (t : ℝ) := t * (cs.map fun x => 1-x.p).prod
def angularPart (cs : List Sample) (t : ℝ) := odds cs t / (1 + odds cs t)
def delta (cs : List Sample) := 1 - (cs.map Sample.chi).sum
def fullFloor (cs : List Sample) := (cs.map fun x => scaled x.row.fLo).sum
def exposedFloor (cs : List Sample) := (cs.map fun x => scaled x.row.hLo).sum

/-- A merge consumes one occurrence, including when both children use the
same row. The list decomposition keeps the other occurrence in the sum. -/
def Next (s : Sheet) (cs : List Sample) (k : ℕ) (p u : ℝ) : Prop :=
  let c := p * delta cs
  let x := c + (1-c)*u
  let f := fullFloor cs
  let a := scaled s.a
  let r := (1-p)*f+p*(a+exposedFloor cs)-p*(1-p)*(delta cs)^2
  ∃ b, member s ⟨b,p+(1-p)*u,x⟩ ∧
    b.nodes = min s.nodeCap (1+(cs.map (fun y => y.row.nodes)).sum) ∧
    b.large = (if s.tail && decide (0 < k) then 1 else 0) ∧ scaled b.hLo ≤ f ∧
    (if s.tail then
      scaled b.fLo ≤ f+x-(10/7)*(if k=16 then 1/2 else cliqueCost (k+1)) ∨
      ∃ xs z ys, cs = xs++z::ys ∧
        scaled b.fLo ≤ fullFloor (xs++ys)+scaled z.row.hLo+z.chi+x-
          (10/7)*((if z.row.large=1 then 1/2 else cliqueCost 2)+
            (if k=16 then 1/2 else cliqueCost k))
    else scaled b.fLo ≤ (1-u)*r+u*(a+f)-u*(1-u)*(1-c)^2)

def Closed (s : Sheet) : Prop :=
  ∀ t, scaled s.lo ≤ t → t ≤ scaled s.hi →
    ∀ cs : List Sample, cs.length ≤ 2 → (∀ z ∈ cs, member s z) →
      ∀ j : Fin 17, ∀ u : ℝ,
        let p := angularPart cs t
        straightPart j t p ≤ u →
        u ≤ (if j.val = 16 then 1 else straightPart j t p) → Next s cs j p u

end
end FormalChemResearch.ZZ.Enclosure

namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure Fraction
noncomputable section

private def pad : Sample := ⟨vacant,0,0⟩

private theorem pad_region : within pad.row pad.p pad.chi := by
  simp [within,pad,vacant,scaled]

theorem close {sl : Sheet} (h : rectangle sl (vacant::sl.cells) (vacant::sl.cells)
    (unitOf sl.lo) (unitOf sl.hi) 0 16) : Closed sl := by
  intro t lo up cs len pts L u
  have valid (c : Sample) (hc : c ∈ cs) : c.row ∈ vacant::sl.cells ∧ within c.row c.p c.chi :=
    ⟨List.mem_cons_of_mem _ (pts c hc).1,(pts c hc).2⟩
  have use (x y : Sample)
      (sx : x.row ∈ vacant::sl.cells ∧ within x.row x.p x.chi)
      (sy : y.row ∈ vacant::sl.cells ∧ within y.row y.p y.chi) :=
    h x y sx.1 sy.1 sx.2 sy.2 L.val (Nat.zero_le _) (by omega) t
      (by simpa using lo) (by simpa using up)
  have zero : pad.row ∈ vacant::sl.cells ∧ within pad.row pad.p pad.chi :=
    ⟨List.mem_cons_self,pad_region⟩
  dsimp only [Next]
  match cs with
  | [] =>
    have aux := use pad pad zero zero
    simp [pointwise,transition,angularPart,odds,delta,fullFloor,exposedFloor,pad,vacant,scaled] at aux ⊢
    exact aux u
  | [x] =>
    have aux := use x pad (valid x (by simp)) zero
    simp [pointwise,transition,angularPart,odds,delta,fullFloor,exposedFloor,pad,vacant,scaled] at aux ⊢
    intro hl hu
    obtain ⟨r,mem,m,f,c,s⟩ := aux u hl hu
    refine ⟨r,mem,m,f,c,?_⟩
    cases kind : sl.tail <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at s ⊢ <;> try assumption
    rcases s with h|⟨_,h⟩
    · exact Or.inl h
    · right
      refine ⟨[],x,[],rfl,?_⟩
      simpa [mergeCost,pad,vacant,scaled] using h
  | [x,y] =>
    have aux := use x y (valid x (by simp)) (valid y (by simp))
    simp only [pointwise,transition,angularPart,odds,delta,fullFloor,exposedFloor,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,add_zero,mul_one,← mul_assoc] at aux ⊢
    intro hl hu
    obtain ⟨r,mem,m,f,c,s⟩ := aux u hl hu
    refine ⟨r,mem,m,f,c,?_⟩
    cases kind : sl.tail <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at s ⊢ <;> try assumption
    rcases s with h|⟨_,h⟩|⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨[],x,[y],rfl,by simpa [mergeCost,← mul_assoc] using h⟩
    · exact Or.inr ⟨[x],y,[],rfl,by simpa [mergeCost,← mul_assoc] using h⟩
  | _::_::_::_ => simp at len

end
end FormalChemResearch.ZZ.Interval
