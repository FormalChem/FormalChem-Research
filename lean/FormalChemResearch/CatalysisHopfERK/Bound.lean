module

public import FormalChemResearch.CatalysisHopfERK.Profile

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open Polynomial

theorem physical_elimination (v : Curve) {u z w s f r : ℝ} (hz : 0 < z) (hf : 0 < f)
    (he : r*f = u*z + v.α.eval u*w) (ht : f = z + v.β.eval u*w)
    (hs : s*u*z = (v.α.eval u + v.β.eval u)*w*u*z + v.η.eval u*w) :
    (v.eliminant s f r).eval u = 0 ∧ 0 ≤ v.d.eval u * (v.n r).eval u := by
  have hw : f*(u-r) = v.d.eval u*w := by
    simp [Curve.d]
    linear_combination u*ht - he
  have hn : f*(v.n r).eval u = z*v.d.eval u := by
    simp [Curve.d,Curve.n]
    linear_combination v.β.eval u*he - v.α.eval u*ht
  constructor
  · apply mul_left_cancel₀ hf.ne'
    simp only [Curve.eliminant,eval_sub,eval_add,eval_mul,eval_C,eval_X]
    linear_combination (v.η.eval u*v.d.eval u + f*u*(v.α.eval u+v.β.eval u)*(v.n r).eval u)*hw +
      (u*(v.α.eval u+v.β.eval u)*v.d.eval u*w - s*u*v.d.eval u)*hn - v.d.eval u^2*hs
  · apply nonneg_of_mul_nonneg_right _ hf
    rw [← mul_assoc, mul_comm f, mul_assoc, hn]
    nlinarith [mul_nonneg hz.le (sq_nonneg (v.d.eval u))]

open RatesCurve in
theorem class_count {k : Rates (Fin 18)} {m : ℕ} (hk : Active k) (h : (curve k).Regular m)
    {c : State} (hc : IsPos c) (S : Finset State)
    (hyp : ∀ x ∈ S, IsPos x ∧ Balance k x ∧ totals x = totals c) : S.card ≤ 2*m+1 := by
  classical
  let R := fun x : State => x 1 / x 2
  have inj : Set.InjOn R (↑S) := by
    intro x hx y hy hr
    obtain ⟨px,bx,tx⟩ := hyp x hx
    obtain ⟨py,by',ty⟩ := hyp y hy
    exact ratio_injective hk px py bx by' (tx.trans ty.symm) hr
  have hf : 0 < (totals c).2.2 := add_pos (add_pos (add_pos (hc 2) (hc 3)) (hc 4)) (hc 5)
  have he : 0 < (totals c).2.1 := add_pos (add_pos (add_pos (hc 1) (hc 6)) (hc 7)) (hc 10)
  rw [← Finset.card_image_of_injOn inj]
  apply h.count (s := (totals c).1) hf (div_pos he hf)
  intro u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨px,bx,tx⟩ := hyp x hx
  have hp : 0 < R x := div_pos (px 1) (px 2)
  obtain ⟨w,ha,hb,hs⟩ := totals_formula hk bx hp (div_mul_cancel₀ _ (px 2).ne').symm
  rw [tx] at ha hb hs
  exact ⟨hp,physical_elimination _ (px 2) hf (by rw [div_mul_cancel₀ _ hf.ne']; exact ha) hb hs⟩

end CatalysisHopfERK.ERK
