module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Quadratic

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


-- The three reflection defects measure failure of the equilateral fan identities.
theorem localize (a b c d e f g h i x y z w v r u m n : ℝ)
    (cost : ljPair a+ljPair b+ljPair c+ljPair d+ljPair e+ljPair f+ljPair g+ljPair h+ljPair i+ljPair x+ljPair y+ljPair z+ljPair w+ljPair v+ljPair r ≤ U6)
    (ha : 0 < a ∧ a ≤ 126/100)
    (hb : 0 < b ∧ b ≤ 126/100)
    (hc : 0 < c ∧ c ≤ 126/100)
    (hd : 0 < d ∧ d ≤ 126/100)
    (he : 0 < e ∧ e ≤ 126/100)
    (hf : 0 < f ∧ f ≤ 126/100)
    (hg : 0 < g ∧ g ≤ 126/100)
    (hh : 0 < h ∧ h ≤ 126/100)
    (hi : 0 < i ∧ i ≤ 126/100)
    (hx : 268/100 ≤ x)
    (hy : 268/100 ≤ y)
    (hz : 268/100 ≤ z)
    (hw : 268/100 ≤ w)
    (hv : 268/100 ≤ v)
    (hr : 268/100 ≤ r)
    (hu : 0 ≤ u ∧ u ≤ 8/5*((a-1)^2+(b-1)^2+(e-1)^2+(i-1)^2))
    (hm : 0 ≤ m ∧ m ≤ 8/5*((e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2))
    (hn : 0 ≤ n ∧ n ≤ 8/5*((c-1)^2+(d-1)^2+(g-1)^2+(i-1)^2))
    (ex : -u-n ≤ -a+2*b-c+2*d-e+f-g+h+i-x ∧ -a+2*b-c+2*d-e+f-g+h+i-x ≤ 2*u+3*m+2*n)
    (ey : 0 ≤ 2*b+2*h-y ∧ 2*b+2*h-y ≤ 2*u+2*m)
    (ez : a+b+e-f+i-z = u)
    (ew : 0 ≤ 2*d+2*f-w ∧ 2*d+2*f-w ≤ 2*m+2*n)
    (ev : c+d+g-h+i-v = n)
    (er : e+f+g+h-i-r = m)
    : deviation a b c d e f g h i ≤ 4/1000 ∧
      (x-sqDist fan 0 1)^2+(y-sqDist fan 0 3)^2+(z-sqDist fan 0 4)^2+(w-sqDist fan 1 2)^2+(v-sqDist fan 1 4)^2+(r-sqDist fan 2 3)^2+(a-sqDist fan 0 2)^2+(b-sqDist fan 0 5)^2+(c-sqDist fan 1 3)^2+(d-sqDist fan 1 5)^2+(e-sqDist fan 2 4)^2+(f-sqDist fan 2 5)^2+(g-sqDist fan 3 4)^2+(h-sqDist fan 3 5)^2+(i-sqDist fan 4 5)^2 ≤ 2*(21/100:ℝ)^2 := by
  have ax := end_support hx (show 0 ≤ 2*u+3*m+2*n by linarith only [hu.1,hm.1,hn.1])
    (show -a+2*b-c+2*d-e+f-g+h+i ≤ x+(2*u+3*m+2*n) by linarith only [ex.2])
  have ay := diagonal_support hy (show 0 ≤ (2*b+2*h)-y by linarith only [ey.1])
  rw [add_sub_cancel] at ay
  have az := Five.outer hz (show 0 ≤ (a+b+e-f+i)-z by linarith only [ez,hu.1,hn.1,hm.1])
  rw [add_sub_cancel] at az
  have aw := diagonal_support hw (show 0 ≤ (2*d+2*f)-w by linarith only [ew.1])
  rw [add_sub_cancel] at aw
  have av := Five.outer hv (show 0 ≤ (c+d+g-h+i)-v by linarith only [ev,hu.1,hn.1,hm.1])
  rw [add_sub_cancel] at av
  have ar := Five.outer hr (show 0 ≤ (e+f+g+h-i)-r by linarith only [er,hu.1,hn.1,hm.1])
  rw [add_sub_cancel] at ar
  have low : ljPair a+ljPair b+ljPair c+ljPair d+ljPair e+ljPair f+ljPair g+ljPair h+ljPair i+support a b c d e f g h i ≤ U6 := by
    unfold support
    linear_combination cost + ax + ay + az + aw + av + ar + 13/100 * (ey.2 + ew.2 + ez + ev + er) + 65/100 * (hu.2 + hn.2) + 104/100 * hm.2
  have co := coarse_bound a b c d e f g h i low ha hb hc hd he hf hg hh hi
  have unit (q : ℝ) (l : 0 < q) (s : (q-1)^2 ≤ deviation a b c d e f g h i) : 0 < q ∧ q ≤ 109/100 :=
    ⟨l,by nlinarith only [co,s,sq_nonneg (q-109/100)]⟩
  have fi : 9/10*deviation a b c d e f g h i+3/50*projectedError a b c d e f g h i ≤ 7/2000 := by
    apply fine_bound a b c d e f g h i low
    all_goals apply unit
    all_goals first | exact ha.1 | exact hb.1 | exact hc.1 | exact hd.1 | exact he.1 |       exact hf.1 | exact hg.1 | exact hh.1 | exact hi.1 |       (unfold deviation; linarith only [sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),sq_nonneg (d-1),sq_nonneg (e-1),sq_nonneg (f-1),sq_nonneg (g-1),sq_nonneg (h-1),sq_nonneg (i-1)])
  let D := deviation a b c d e f g h i
  have pe : 0 ≤ projectedError a b c d e f g h i := by unfold projectedError; positivity
  have p : 0 ≤ D := by unfold D deviation; positivity
  have l : D ≤ 4/1000 := by unfold D; linarith only [fi,pe]
  refine ⟨l,?_⟩
  have bu : u ≤ 8/5*D := by
    unfold D deviation
    linarith only [hu.2,sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),sq_nonneg (d-1),sq_nonneg (e-1),sq_nonneg (f-1),sq_nonneg (g-1),sq_nonneg (h-1),sq_nonneg (i-1)]
  have bm : m ≤ 8/5*D := by
    unfold D deviation
    linarith only [hm.2,sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),sq_nonneg (d-1),sq_nonneg (e-1),sq_nonneg (f-1),sq_nonneg (g-1),sq_nonneg (h-1),sq_nonneg (i-1)]
  have bn : n ≤ 8/5*D := by
    unfold D deviation
    linarith only [hn.2,sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),sq_nonneg (d-1),sq_nonneg (e-1),sq_nonneg (f-1),sq_nonneg (g-1),sq_nonneg (h-1),sq_nonneg (i-1)]
  have shift (a b c : ℝ) (z : -(12*D) ≤ a-b) (t : a-b ≤ 12*D) :
      (b-c)^2 ≤ 3/2*(a-c)^2 + 432*(4/1000)*D := by
    linarith only [sq_le_sq' z t,sq_nonneg (a-c+2*(a-b)),mul_le_mul_of_nonneg_right l p]
  have sx := shift (-a+2*b-c+2*d-e+f-g+h+i) x (sqDist fan 0 1)
    (by linarith only [ex.1,hu.1,hn.1,hm.1,bu,bn,p])
    (by linarith only [ex.2,bu,bm,bn,p])
  have sy := shift (2*b+2*h) y (sqDist fan 0 3)
    (by linarith only [ey.1,hu.1,hn.1,hm.1,bu,bn,p])
    (by linarith only [ey.2,bu,bm,bn,p])
  have sz := shift (a+b+e-f+i) z (sqDist fan 0 4)
    (by linarith only [ez,hu.1,hn.1,hm.1,bu,bn,p])
    (by linarith only [ez,bu,bm,bn,p])
  have sw := shift (2*d+2*f) w (sqDist fan 1 2)
    (by linarith only [ew.1,hu.1,hn.1,hm.1,bu,bn,p])
    (by linarith only [ew.2,bu,bm,bn,p])
  have sv := shift (c+d+g-h+i) v (sqDist fan 1 4)
    (by linarith only [ev,hu.1,hn.1,hm.1,bu,bn,p])
    (by linarith only [ev,bu,bm,bn,p])
  have sr := shift (e+f+g+h-i) r (sqDist fan 2 3)
    (by linarith only [er,hu.1,hn.1,hm.1,bu,bn,p])
    (by linarith only [er,bu,bm,bn,p])
  change 9/10*D+3/50*projectedError a b c d e f g h i ≤ 7/2000 at fi
  unfold projectedError at fi
  linarith only [fi,sx,sy,sz,sw,sv,sr,p,sq_nonneg (a-(sqDist fan 0 2)),sq_nonneg (b-(sqDist fan 0 5)),sq_nonneg (c-(sqDist fan 1 3)),sq_nonneg (d-(sqDist fan 1 5)),sq_nonneg (e-(sqDist fan 2 4)),sq_nonneg (f-(sqDist fan 2 5)),sq_nonneg (g-(sqDist fan 3 4)),sq_nonneg (h-(sqDist fan 3 5)),sq_nonneg (i-(sqDist fan 4 5))]

end
end MorseAnd2DLJ.Six
