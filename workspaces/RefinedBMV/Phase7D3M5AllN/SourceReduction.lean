import BoundarySource
import Source
import Exponential
import Ledger

namespace RefinedBMV.Phase7H.Newton
noncomputable section
open Real
set_option maxHeartbeats 1600000

def gaps {α : Type} [CommRing α] (z : Point α) (s v w : α) : Chart → α × α × α
  | .first =>
    let l := (z.b-1)*z.n*z.y*(s+v)
    let m := z.b*(z.c-1)*z.n*z.y*v
    let r := z.b*z.c*w
    (l+m+r,m+r,r)
  | .second =>
    let l := (z.b-1)*z.n*z.y*v
    let m := z.b*(z.c-1)*z.n*z.y*(s+v)
    let r := z.b*z.c*w
    (l+m+r,m+r,r)
  | .c102 =>
    let l := z.b*(z.c-1)*z.y*s
    let m := z.b*(z.c-1)*z.y*v
    let r := (z.b*z.c-1)*w
    (m+r,l+m+r,r)
  | .c120 =>
    let l := z.b*(z.c-1)*s
    let m := (z.b-1)*v
    let r := (z.b-1)*w
    (r,l+m+r,m+r)
  | .c201 => (v+w,w,s+v+w)
  | .c210 => (w,v+w,s+v+w)
  | .c021 => (s+v+w,w,v+w)

def source (q : Chart) (k : BoundaryIndex) (n s v w : ℝ) : Plane :=
  let a := gaps (input n) (scalar s) (scalar v) (scalar w) q
  (input n).poly a.1 a.2.1 a.2.2 k

theorem map_input (t u n : ℝ) : (input n).map (eval t u) = basisPoint n t u := by
  simp [Point.map, input, eval_scalar, eval_expo, basisPoint]

theorem eval_source (q : Chart) (k : BoundaryIndex) (t u n s v w : ℝ) :
    let z := basisPoint n t u
    let p := gaps z s v w q
    series (atomList (source q k n s v w)) t u = k.eval (z.values.scale p.1 p.2.1 p.2.2) := by
  rw [← eval_series]
  unfold source
  dsimp only
  rw [Point.map_poly, map_input, Point.eval_poly]
  cases q <;> simp [gaps, input, eval_scalar, eval_expo, basisPoint]

def Residuals (n M : ℝ) (q : Chart) (k : BoundaryIndex) (xs ys : List ℝ)
    (qs : List Donor) : Prop :=
  (∀ d ∈ qs, donor d = true ∧ d.Spacing xs ys ∧ d.inside xs ys) ∧
  ∀ s v w : ℝ, 0 ≤ s → 0 ≤ v → 0 ≤ w →
    let l := atomList (source q k n s v w)
    Covered xs ys l ∧ ∀ i < xs.length, ∀ j < ys.length, 0 ≤ residual xs ys l qs M s v w i j

def AllRows (n M : ℝ) : Prop :=
  ∀ (q : Chart) (k : BoundaryIndex), ∃ xs ys qs, Residuals n M q k xs ys qs

theorem cleared_of_rows {n M : ℝ} (hM : 0 ≤ M) (h : AllRows n M) : Cleared n := by
  intro t u ht hu q s v w hs hv hw
  let z := basisPoint n t u
  let p := gaps z s v w q
  have hr (k : BoundaryIndex) : 0 ≤ k.eval (z.values.scale p.1 p.2.1 p.2.2) := by
    obtain ⟨xs,ys,qs,hq,hp⟩ := h q k
    obtain ⟨hc,he⟩ := hp s v w hs hv hw
    rw [← eval_source q k t u n s v w]
    exact series_of_residuals xs ys _ qs hc hq hM ht.le hu.le hs hv hw he
  have hb : Boundary (z.values.scale p.1 p.2.1 p.2.2) :=
    ⟨hr .r113, hr .r122, hr .r131, hr .r212, hr .r221, hr .r311⟩
  cases q <;> exact hb

theorem claims_of_residuals
    (hfront : ∀ k : ℕ, 1 ≤ k → k ≤ 50 → AllRows k 0)
    (htail : ∀ M : ℝ, 0 ≤ M → AllRows (51 + M) M) : QuinticClaims :=
  claims_of_cleared (fun k h l => cleared_of_rows le_rfl (hfront k h l))
    (fun M hM => cleared_of_rows hM (htail M hM))

end
end RefinedBMV.Phase7H.Newton
