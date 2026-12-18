import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Extrema

namespace ZZCatacondensedUnimod.Bounds
open Fr
noncomputable section

def region (a : EnclosureRow) (p x : ℝ) :=
  ticks a.pLo ≤ p ∧ p ≤ ticks a.pHi ∧ ticks a.chiLo ≤ x ∧ x ≤ ticks a.chiHi

def inside (a : EnclosureRow) (x : CellPoint) :=
  region a x.p x.chi ∧ x.row.nodes = a.nodes ∧ (x.row.large = 1 → a.large = 1) ∧
    ticks a.fLo ≤ ticks x.row.fLo ∧ ticks a.hLo ≤ ticks x.row.hLo

def covered (sl : Slab) (a : EnclosureRow) :=
  ∀ p x, region a p x → ∃ r, inCell sl ⟨r,p,x⟩ ∧ r.nodes = a.nodes ∧ r.large = a.large ∧
    ticks r.fLo ≤ ticks a.fLo ∧ ticks r.hLo ≤ ticks a.hLo

def altCost (x y : CellPoint) (l : ℕ) (χ : ℝ) :=
  ticks y.row.fLo+ticks x.row.hLo+x.chi+χ-
    (10/7)*((if x.row.large=1 then 1/2 else weight 2)+(if l=16 then 1/2 else weight l))

def moved (sl : Slab) (x y : CellPoint) (l : ℕ) (p δ u : ℝ) : Prop :=
  let c := p*δ
  let χ := c+(1-c)*u
  let A := ticks sl.a
  let F := ticks x.row.fLo+ticks y.row.fLo
  let H := ticks x.row.hLo+ticks y.row.hLo
  let R := (1-p)*F+p*(A+H)-p*(1-p)*δ^2
  ∃ r, inCell sl ⟨r,p+(1-p)*u,χ⟩ ∧ r.nodes = min sl.nodeCap (1+(x.row.nodes+y.row.nodes)) ∧
    r.large = (if sl.tail && decide (0 < l) then 1 else 0) ∧ ticks r.hLo ≤ F ∧
    (if sl.tail then
       ticks r.fLo ≤ F+χ-(10/7)*(if l=16 then 1/2 else weight (l+1)) ∨
       (x.row.nodes ≠ 0 ∧ ticks r.fLo ≤ altCost x y l χ) ∨
       (y.row.nodes ≠ 0 ∧ ticks r.fLo ≤ altCost y x l χ)
     else ticks r.fLo ≤ (1-u)*R+u*(A+F)-u*(1-u)*(1-c)^2)

def step (sl : Slab) (x y : CellPoint) (l : ℕ) (t : ℝ) :=
  let o := t*(1-x.p)*(1-y.p)
  let p := o/(1+o)
  ∀ u, straightU l t p ≤ u → u ≤ (if l=16 then 1 else straightU l t p) →
    moved sl x y l p (1-(x.chi+y.chi)) u

def claim (sl : Slab) (xs ys : List EnclosureRow) (t T : Fr) (L J : ℕ) :=
  ∀ x y : CellPoint, x.row ∈ xs → y.row ∈ ys → region x.row x.p x.chi →
    region y.row y.p y.chi → ∀ l, L ≤ l → l ≤ J → ∀ e, t.val ≤ e → e ≤ T.val →
      step sl x y l e

theorem swap {sl : Slab} {xs ys : List EnclosureRow} {t T : Fr} {L J : ℕ}
    (h : claim sl xs ys t T L J) : claim sl ys xs t T L J := by
  intro y x hy hx ey ex l hl hu e he ht
  have a := h x y hx hy ex ey l hl hu e he ht
  unfold step moved at a ⊢
  dsimp only at a ⊢
  rw [mul_right_comm e,add_comm y.chi, add_comm y.row.nodes,
    add_comm (ticks y.row.fLo),add_comm (ticks y.row.hLo)]
  intro u lo up
  obtain ⟨r,mem,m,f,c,s⟩ := a u lo up
  refine ⟨r,mem,m,f,c,?_⟩
  cases kind : sl.tail <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at s ⊢ <;> tauto

def dummy : EnclosureRow := ⟨0,0,0,0,0,0,0,0,0,0⟩

private def pad : CellPoint := ⟨dummy,0,0⟩

private theorem pad_region : region pad.row pad.p pad.chi := by
  simp [region,pad,dummy,ticks]

theorem close {sl : Slab} (h : claim sl (dummy::sl.cells) (dummy::sl.cells)
    (tick sl.lo) (tick sl.hi) 0 16) : SlabClosed sl := by
  intro t lo up cs len pts L u
  have valid (c : CellPoint) (hc : c ∈ cs) : c.row ∈ dummy::sl.cells ∧ region c.row c.p c.chi :=
    ⟨List.mem_cons_of_mem _ (pts c hc).1,(pts c hc).2⟩
  have use (x y : CellPoint)
      (sx : x.row ∈ dummy::sl.cells ∧ region x.row x.p x.chi)
      (sy : y.row ∈ dummy::sl.cells ∧ region y.row y.p y.chi) :=
    h x y sx.1 sy.1 sx.2 sy.2 L.val (Nat.zero_le _) (by omega) t
      (by simpa using lo) (by simpa using up)
  have zero : pad.row ∈ dummy::sl.cells ∧ region pad.row pad.p pad.chi :=
    ⟨List.mem_cons_self,pad_region⟩
  dsimp only
  match cs with
  | [] =>
    have aux := use pad pad zero zero
    simp [step,moved,angularP,odds,delta,lowerF,lowerH,pad,dummy,ticks] at aux ⊢
    exact aux u
  | [x] =>
    have aux := use x pad (valid x (by simp)) zero
    simp [step,moved,angularP,odds,delta,lowerF,lowerH,pad,dummy,ticks] at aux ⊢
    intro hl hu
    obtain ⟨r,mem,m,f,c,s⟩ := aux u hl hu
    refine ⟨r,mem,m,f,c,?_⟩
    cases kind : sl.tail <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at s ⊢ <;> try assumption
    rcases s with h|⟨_,h⟩
    · exact Or.inl h
    · right
      refine ⟨[],x,[],rfl,?_⟩
      simpa [altCost,pad,dummy,ticks] using h
  | [x,y] =>
    have aux := use x y (valid x (by simp)) (valid y (by simp))
    simp only [step,moved,angularP,odds,delta,lowerF,lowerH,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,add_zero,mul_one,← mul_assoc] at aux ⊢
    intro hl hu
    obtain ⟨r,mem,m,f,c,s⟩ := aux u hl hu
    refine ⟨r,mem,m,f,c,?_⟩
    cases kind : sl.tail <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at s ⊢ <;> try assumption
    rcases s with h|⟨_,h⟩|⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨[],x,[y],rfl,by simpa [altCost,← mul_assoc] using h⟩
    · exact Or.inr ⟨[x],y,[],rfl,by simpa [altCost,← mul_assoc] using h⟩
  | _::_::_::_ => simp at len

end
end ZZCatacondensedUnimod.Bounds
