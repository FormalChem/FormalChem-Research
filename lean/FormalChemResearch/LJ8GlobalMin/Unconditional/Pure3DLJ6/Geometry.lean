module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Blocks

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

variable {X : Config 6}

theorem mixed {k l m : ℝ} (h : k^2+l^2+m^2 ≤ 9/50) (x y z : ℝ) :
    2*(k*x*y+l*x*z+m*y*z) ≤ 1/2*(x^2+y^2+z^2) := by
  let R := x^2+y^2+z^2
  have hn : 0 ≤ R := by unfold R; positivity
  rcases hn.eq_or_lt with hz|hp
  · unfold R at hz
    have hx : x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z])
    have hy : y = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z])
    simp [hx,hy]; positivity
  apply le_of_mul_le_mul_right _ hp
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg R)
  have he := sq_nonneg (4*k*R-3*x*y)
  have hf := sq_nonneg (4*l*R-3*x*z)
  have hg := sq_nonneg (4*m*R-3*y*z)
  have hr := sq_nonneg R
  unfold R at *
  linarith only [hh,he,hf,hg,hr,sq_nonneg (x^2-y^2),sq_nonneg (x^2-z^2),sq_nonneg (y^2-z^2)]

theorem lower_form (h : Region X) (x y z : ℝ) :
    11/10*(x^2+y^2+z^2) ≤ a X*x^2+b X*y^2+c X*z^2 -
      2*((ab X).k*x*y+(ac X).k*x*z+(bc X).k*y*z) := by
  have hD := h.small
  rw [mass_identity] at hD
  unfold Block.mass at hD
  have hk : (ab X).k^2+(ac X).k^2+(bc X).k^2 ≤ 9/50 := by
    linarith only [hD,sq_nonneg (ab X).m,sq_nonneg (ac X).m,sq_nonneg (bc X).m,
      sq_nonneg (ab X).f,sq_nonneg (ac X).f,sq_nonneg (bc X).f,
      sq_nonneg (ab X).g,sq_nonneg (ac X).g,sq_nonneg (bc X).g]
  have ha : 8/5 ≤ a X := h.long _ (by decide)
  have hb : 8/5 ≤ b X := h.long _ (by decide)
  have hc : 8/5 ≤ c X := h.long _ (by decide)
  linarith only [mixed hk x y z,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y),mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

theorem constrained (X : Config 6) (i j k : ℝ) :
    ∃ u r t x y z : ℝ, u+r+t = 0 ∧ i*u+j*r+k*t = 0 ∧
      2*(u^2+r^2+t^2+x^2+y^2+z^2) = 1 ∧
      a X*x^2+b X*y^2+c X*z^2 - 2*((ab X).k*x*y+(ac X).k*x*z+(bc X).k*y*z) =
        (a X-2*s)*u^2 + (b X-2*s)*r^2 + (c X-2*s)*t^2 +
        (ab X).m*u*r + (ac X).m*u*t + (bc X).m*r*t +
        2*((ab X).f*x*r + (ab X).g*u*y + (ac X).f*x*t + (ac X).g*u*z +
          (bc X).f*y*t + (bc X).g*r*z) := by
  obtain ⟨v,hv,hl⟩ := null_exists X ![i,i,j,j,k,k]
  let u := (v 0+v 1)/2
  let r := (v 2+v 3)/2
  let t := (v 4+v 5)/2
  let x := (v 0-v 1)/2
  let y := (v 2-v 3)/2
  let z := (v 4-v 5)/2
  have he : v = ![u+x,u-x,r+y,r-y,t+z,t-z] := by
    funext n
    fin_cases n <;> simp [u,x,r,y,t,z] <;> ring
  have h0 := hv.zero
  have h1 := hv.unit
  rw [he] at h0 h1 hl
  simp [Fin.sum_univ_succ] at h0 h1 hl
  have hs : u+r+t = 0 := by linarith only [h0]
  exact ⟨u,r,t,x,y,z,hs,by linarith only [hl],by linarith only [h1],null_eq hv he hs⟩

theorem complete_square {d r x y z A B C : ℝ} (hn : 4*r^2+2*(x^2+y^2+z^2) = 1)
    (he : d*r^2 + 11/10*(x^2+y^2+z^2) ≤ 2*r*(A*x+B*y+C*z)) :
    11/10*d ≤ A^2+B^2+C^2 := by
  have hp : 0 < r^2 := by
    by_contra! h
    have hr := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    rw [hr] at hn he
    linarith
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,sq_nonneg (11/10*x-r*A),sq_nonneg (11/10*y-r*B),sq_nonneg (11/10*z-r*C)]

theorem ab_bound (h : Region X) :
    11/10*gapAB X ≤ (ab X).f^2+(ab X).g^2+((ac X).g-(bc X).g)^2 := by
  obtain ⟨u,r,t,x,y,z,hs,hl,hn,he⟩ := constrained X 0 0 1
  rw [show t = 0 by linarith,show r = -u by linarith] at hn he
  rw [← neg_sq (ab X).f]
  apply complete_square (r := u) (x := x) (y := y) (z := z) (by linarith only [hn])
  unfold gapAB Block.gap
  linarith only [he,lower_form h x y z]

theorem ac_bound (h : Region X) :
    11/10*gapAC X ≤ (ac X).f^2+((ab X).g-(bc X).f)^2+(ac X).g^2 := by
  obtain ⟨u,r,t,x,y,z,hs,hl,hn,he⟩ := constrained X 0 1 0
  rw [show r = 0 by linarith,show t = -u by linarith] at hn he
  rw [← neg_sq (ac X).f]
  apply complete_square (r := u) (x := x) (y := y) (z := z) (by linarith only [hn])
  unfold gapAC Block.gap
  linarith only [he,lower_form h x y z]

theorem bc_bound (h : Region X) :
    11/10*gapBC X ≤ ((ab X).f-(ac X).f)^2+(bc X).f^2+(bc X).g^2 := by
  obtain ⟨u,r,t,x,y,z,hs,hl,hn,he⟩ := constrained X 1 0 0
  rw [show u = 0 by linarith,show t = -r by linarith] at hn he
  rw [← neg_sq (bc X).f]
  apply complete_square (r := r) (x := x) (y := y) (z := z) (by linarith only [hn])
  unfold gapBC Block.gap
  linarith only [he,lower_form h x y z]

theorem estimates (h : Region X) :
    11/30*gapSum X + ((ab X).m^2+(ac X).m^2+(bc X).m^2)/4 ≤ variance X ∧
    gapAB X ≤ 1/3 ∧ gapAC X ≤ 1/3 ∧ gapBC X ≤ 1/3 := by
  have hD := h.small
  rw [mass_identity] at hD ⊢
  unfold Block.mass at hD ⊢
  have hf : (ab X).f^2+(ac X).f^2+(bc X).f^2+(ab X).g^2+(ac X).g^2+(bc X).g^2 ≤ 9/50 := by
    linarith only [hD,sq_nonneg (ab X).m,sq_nonneg (ac X).m,sq_nonneg (bc X).m,
      sq_nonneg (ab X).k,sq_nonneg (ac X).k,sq_nonneg (bc X).k]
  refine ⟨?_,?_,?_,?_⟩
  · unfold gapSum
    linarith only [ab_bound h,ac_bound h,bc_bound h,sq_nonneg ((ab X).f+(ac X).f),
      sq_nonneg ((ab X).g+(bc X).f),sq_nonneg ((ac X).g+(bc X).g),
      sq_nonneg (ab X).k,sq_nonneg (ac X).k,sq_nonneg (bc X).k]
  · linarith only [ab_bound h,hf,sq_nonneg ((ac X).g+(bc X).g),sq_nonneg (ab X).f,
      sq_nonneg (ab X).g,sq_nonneg (ac X).f,sq_nonneg (bc X).f]
  · linarith only [ac_bound h,hf,sq_nonneg ((ab X).g+(bc X).f),sq_nonneg (ac X).f,
      sq_nonneg (ac X).g,sq_nonneg (ab X).f,sq_nonneg (bc X).g]
  · linarith only [bc_bound h,hf,sq_nonneg ((ab X).f+(ac X).f),sq_nonneg (bc X).f,
      sq_nonneg (bc X).g,sq_nonneg (ab X).g,sq_nonneg (ac X).g]

theorem block_bound {m d u v : ℝ} (he : d = m-u-v) (hl : 0 ≤ d) (hh : d ≤ 1/3) :
    (u+v)^2 ≤ 5/4*m^2 + 5/3*d := by
  rw [show u+v = m-d by linarith]
  linarith only [sq_nonneg (m+4*d),mul_le_mul_of_nonneg_left hh hl]

theorem geometry (h : Region X) :
    gapSum X ≤ 30/11*variance X ∧ axial X ≤ 5*variance X := by
  obtain ⟨he,hab,hac,hbc⟩ := estimates h
  obtain ⟨hl,hm,hn⟩ := gaps_nonneg X
  constructor
  · linarith only [he,sq_nonneg (ab X).m,sq_nonneg (ac X).m,sq_nonneg (bc X).m]
  · have h1 := block_bound (m := (ab X).m) (u := a X-2*s) (v := b X-2*s)
      (by unfold gapAB Block.gap; ring) hl hab
    have h2 := block_bound (m := (ac X).m) (u := a X-2*s) (v := c X-2*s)
      (by unfold gapAC Block.gap; ring) hm hac
    have h3 := block_bound (m := (bc X).m) (u := b X-2*s) (v := c X-2*s)
      (by unfold gapBC Block.gap; ring) hn hbc
    unfold gapSum at he
    unfold axial
    linarith only [he,h1,h2,h3,hl,hm,hn,sq_nonneg (a X + b X + c X - 6*s)]

end
end Pure3DLJ6
