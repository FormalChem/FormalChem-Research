module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.ThirdAxis

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

def err (X : Config 6) (p : Pair) := q X p - s
def variance (X : Config 6) := ∑ p ∈ sides, err X p ^ 2

structure Region (X : Config 6) : Prop where
  free : CollisionFree X
  long : ∀ p ∈ axes, 8/5 ≤ q X p
  short : ∀ p ∈ sides, q X p ≤ 69/50
  small : variance X ≤ 9/50

theorem region_of_low {X : Config 6} (h : Low X) (o : Ordered X) : Region X := by
  have ha := first_axis h o
  have hb := second_axis h o
  have hc := third_axis h o
  have he := h.budget
  rw [partition,sum_axes] at he
  have hl : ∑ p ∈ sides, loss (q X p) ≤ 383/1000 := by
    have hh : 286/125 - 383/1000 ≤ loss (19/10)+loss (33/20)+loss (8/5) := by norm_num [loss]
    linarith only [he,hh,loss_mono (by norm_num) ha,loss_mono (by norm_num) hb,
      loss_mono (by norm_num) hc]
  have hu (p : Pair) (hp : p ∈ sides) : q X p ≤ 69/50 := by
    by_contra! hx
    have hh : 383/1000 < loss (69/50) := by norm_num [loss]
    exact hh.not_ge ((loss_mono (by norm_num) hx.le).trans
      ((single_le_sum (f := fun r => loss (q X r)) (fun _ _ => sq_nonneg _) hp).trans hl))
  refine ⟨h.free,?_,hu,?_⟩
  · intro p hp
    simp only [axes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> linarith
  · have hh (p : Pair) (hp : p ∈ sides) :
        err X p ^ 2 ≤ 21/50*loss (q X p) + 11/10000 := by
      have ht := loss_scale (h.pos (mem_sdiff.mp hp).1) (hu p hp)
        (k := 53/20) (by norm_num)
      have hs := mul_nonneg (sub_nonneg.mpr s_bounds.1) (sub_nonneg.mpr s_bounds.2)
      unfold err
      linarith only [hs,ht,s_bounds.1,sq_nonneg (q X p - 1 - 10*(1-s)),sq_nonneg (q X p - 1)]
    have ht := sum_le_sum hh
    rw [sum_add_distrib,← mul_sum,sum_const,show sides.card = 12 by decide] at ht
    norm_num at ht
    unfold variance
    linarith only [ht,hl]

/-- The four orthogonal components of the squared-distance errors between
two pairs. The constant component is kept as a sum. -/
structure Block where
  m : ℝ
  f : ℝ
  g : ℝ
  k : ℝ

def block (X : Config 6) (i j k l : Fin 6) : Block :=
  let a := err X (i,k)
  let b := err X (i,l)
  let c := err X (j,k)
  let d := err X (j,l)
  ⟨a+b+c+d, (a+b-c-d)/2, (a-b+c-d)/2, (a-b-c+d)/2⟩

def ab (X : Config 6) := block X 0 1 2 3
def ac (X : Config 6) := block X 0 1 4 5
def bc (X : Config 6) := block X 2 3 4 5
def a (X : Config 6) := q X (0,1)
def b (X : Config 6) := q X (2,3)
def c (X : Config 6) := q X (4,5)

def Block.mass (B : Block) := B.m^2/4 + B.f^2 + B.g^2 + B.k^2
def Block.gap (B : Block) (a b : ℝ) := 4*s + B.m - a - b
def gapAB (X : Config 6) := (ab X).gap (a X) (b X)
def gapAC (X : Config 6) := (ac X).gap (a X) (c X)
def gapBC (X : Config 6) := (bc X).gap (b X) (c X)
def gapSum (X : Config 6) := gapAB X + gapAC X + gapBC X
def axial (X : Config 6) := (a X-2*s)^2 + (b X-2*s)^2 + (c X-2*s)^2

theorem gaps_nonneg (X : Config 6) : 0 ≤ gapAB X ∧ 0 ≤ gapAC X ∧ 0 ≤ gapBC X := by
  simp only [gapAB,gapAC,gapBC,Block.gap,ab,ac,bc,block,a,b,c,err]
  refine ⟨?_,?_,?_⟩ <;> linarith only [opposite_le X 0 1 2 3,opposite_le X 0 1 4 5,
    opposite_le X 2 3 4 5]

theorem mass_identity (X : Config 6) :
    variance X = (ab X).mass + (ac X).mass + (bc X).mass := by
  rw [variance,sum_sides]
  simp only [Block.mass,ab,ac,bc,block]
  ring

theorem gap_identity (X : Config 6) :
    2*((a X-2*s) + (b X-2*s) + (c X-2*s)) - ∑ p ∈ sides, err X p = -gapSum X := by
  rw [sum_sides]
  simp only [gapSum,gapAB,gapAC,gapBC,Block.gap,ab,ac,bc,block]
  ring

theorem null_eq {X : Config 6} {v : Vec} (hv : Null X v) {u r t x y z : ℝ}
    (he : v = ![u+x,u-x,r+y,r-y,t+z,t-z]) (hs : u+r+t = 0) :
    a X*x^2+b X*y^2+c X*z^2 -
      2*((ab X).k*x*y+(ac X).k*x*z+(bc X).k*y*z) =
    (a X-2*s)*u^2 + (b X-2*s)*r^2 + (c X-2*s)*t^2 +
      (ab X).m*u*r + (ac X).m*u*t + (bc X).m*r*t +
      2*((ab X).f*x*r + (ab X).g*u*y + (ac X).f*x*t + (ac X).g*u*z +
        (bc X).f*y*t + (bc X).g*r*z) := by
  have h := moment hv
  have hn := hv.unit
  rw [partition,sum_sides,sum_axes,he] at h
  rw [he] at hn
  simp [prod,Fin.sum_univ_succ] at h hn
  simp only [ab,ac,bc,block,err,a,b,c]
  linarith only [h,hn,congrArg (fun t => (s-1)*t^2) hs,congrArg (fun t => t^2) hs]

end
end Pure3DLJ6
