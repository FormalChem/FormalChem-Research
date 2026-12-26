module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Fan693_impossible (a b c d e f g h i r s t x y z u v w : ℝ)
    (pu : 0 ≤ u) (pv : 0 ≤ v) (pw : 0 ≤ w)
    (cost : ljPair a+ljPair b+ljPair c+ljPair d+ljPair e+ljPair f+ljPair g+ljPair h+ljPair i+ljPair r+ljPair s+ljPair t+ljPair x+ljPair y+ljPair z ≤ U6)
    (ha : 0 < a ∧ a ≤ 126/100)
    (hb : 0 < b ∧ b ≤ 126/100)
    (hc : 0 < c ∧ c ≤ 126/100)
    (hd : 0 < d ∧ d ≤ 126/100)
    (he : 0 < e ∧ e ≤ 126/100)
    (hf : 0 < f ∧ f ≤ 126/100)
    (hg : 0 < g ∧ g ≤ 126/100)
    (hh : 0 < h ∧ h ≤ 126/100)
    (hi : 0 < i ∧ i ≤ 126/100)
    (hr : 268/100 ≤ r)
    (hs : 268/100 ≤ s)
    (ht : 268/100 ≤ t)
    (hx : 268/100 ≤ x)
    (hy : 268/100 ≤ y)
    (hz : 268/100 ≤ z)
    (hu : u ≤ 8/5*((a-1)^2+(b-1)^2+(f-1)^2+(i-1)^2))
    (hv : v ≤ 8/5*((c-1)^2+(d-1)^2+(g-1)^2+(i-1)^2))
    (hw : w ≤ 8/5*((e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2))
    (er : 0 ≤ a+2*b+c+2*d-e+f+g-h+i-r ∧ a+2*b+c+2*d-e+f+g-h+i-r ≤ 4*u+4*v+3*w)
    (es : 0 ≤ 2*b+2*g-s ∧ 2*b+2*g-s ≤ 2*u+2*w)
    (et : a+b-e+f+i-t = u)
    (ex : 0 ≤ 2*d+2*f-x ∧ 2*d+2*f-x ≤ 2*v+2*w)
    (ey : c+d+g-h+i-y = v)
    (ez : e+f+g+h-i-z = w)
    (weakCost : ljPair r+ljPair s+ljPair t+ljPair x+ljPair y+ljPair z ≥ -6/10) : False := by
  have la := coarse ha.1 ha.2 0 le_rfl
  have lb := coarse hb.1 hb.2 0 le_rfl
  have lc := coarse hc.1 hc.2 0 le_rfl
  have ld := coarse hd.1 hd.2 0 le_rfl
  have le := coarse he.1 he.2 0 le_rfl
  have lf := coarse hf.1 hf.2 0 le_rfl
  have lg := coarse hg.1 hg.2 0 le_rfl
  have lh := coarse hh.1 hh.2 0 le_rfl
  have li := coarse hi.1 hi.2 0 le_rfl
  have D : (a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2+(e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2+(i-1)^2 ≤ 68/1000 := by
    unfold U6 at cost
    linarith only [cost,weakCost,la,lb,lc,ld,le,lf,lg,lh,li]
  have A : 59/10 ≤ a+2*b+c+2*d-e+f+g-h+i := by
    have bd : (a+2*b+c+2*d-e+f+g-h+i-7)^2 ≤ 15*((a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2+(e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2+(i-1)^2) := by
      have b0 := sq_nonneg (15*(a-1)-(1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b1 := sq_nonneg (15*(b-1)-(2)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b2 := sq_nonneg (15*(c-1)-(1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b3 := sq_nonneg (15*(d-1)-(2)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b4 := sq_nonneg (15*(e-1)-(-1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b5 := sq_nonneg (15*(f-1)-(1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b6 := sq_nonneg (15*(g-1)-(1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b7 := sq_nonneg (15*(h-1)-(-1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      have b8 := sq_nonneg (15*(i-1)-(1)*(a+2*b+c+2*d-e+f+g-h+i-7))
      linarith only [b0,b1,b2,b3,b4,b5,b6,b7,b8]
    nlinarith only [D,bd,sq_nonneg (a+2*b+c+2*d-e+f+g-h+i-59/10)]
  have lr : ljPair 4 ≤ ljPair r :=
    ljPair_strictMonoOn.monotoneOn (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ r by linarith only [hr])
      (by linarith only [A,er.2,hu,hv,hw,D,sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),sq_nonneg (d-1),sq_nonneg (e-1),sq_nonneg (f-1),sq_nonneg (g-1),sq_nonneg (h-1),sq_nonneg (i-1)])
  have ls := diagonal_support hs (show 0 ≤ (2*b+2*g)-s by linarith only [es.1])
  rw [add_sub_cancel] at ls
  have lt := Five.outer ht (show 0 ≤ (a+b-e+f+i)-t by linarith only [et,pu,pv,pw])
  rw [add_sub_cancel] at lt
  have lx := diagonal_support hx (show 0 ≤ (2*d+2*f)-x by linarith only [ex.1])
  rw [add_sub_cancel] at lx
  have ly := Five.outer hy (show 0 ≤ (c+d+g-h+i)-y by linarith only [ey,pu,pv,pw])
  rw [add_sub_cancel] at ly
  have lz := Five.outer hz (show 0 ≤ (e+f+g+h-i)-z by linarith only [ez,pu,pv,pw])
  rw [add_sub_cancel] at lz
  have s0 := sq_nonneg (131949*(a-1)-3645*(b-1)+3645*(e-1)-3645*(f-1)-3645*(i-1)+1625)
  have s1 := sq_nonneg (123126054912*(b-1)+3702620160*(e-1)-3702620160*(f-1)-7206174720*(g-1)-3702620160*(i-1)+2689786375)
  have s2 := sq_nonneg (131949*(c-1)-3645*(d-1)-3645*(g-1)+3645*(h-1)-3645*(i-1)+1625)
  have s3 := sq_nonneg (123126054912*(d-1)-7206174720*(f-1)-3702620160*(g-1)+3702620160*(h-1)-3702620160*(i-1)+2689786375)
  have s4 := sq_nonneg (5529863208960*(e-1)+10809262080*(f-1)-173581221888*(g-1)-184689082368*(h-1)+380187426816*(i-1)-6420648125)
  have s5 := sq_nonneg (856121894984245248*(f-1)-47818364681502720*(g-1)-40099179198136320*(h-1)-5245684304855040*(i-1)
      +53808119619248125)
  have s6 := sq_nonneg (21330755466585421824*(g-1)-27020412057120768*(h-1)-65179445520605184*(i-1)+1420824343952456875)
  have s7 := sq_nonneg (504512119406592*(h-1)+35838986305536*(i-1)+417342128125)
  have s8 := sq_nonneg (32780397113229312*(i-1)+665639504435875)
  have s9 := sq_nonneg ((1:ℝ))
  norm_num [Curvature.g,U6,show ljPair 3 = -(53:ℝ)/729 by norm_num [ljPair],
    show ljPair 4 = -(127:ℝ)/4096 by norm_num [ljPair]] at cost lr ls lt lx ly lz
  linarith only [cost,la,lb,lc,ld,le,lf,lg,lh,li,lr,ls,lt,lx,ly,lz,hu,hv,hw,es.2,et,ex.2,ey,ez,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9]

theorem exclude693 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 693) : False := by
  obtain ⟨b01,_,b03,_,b05,b12,_,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l03 := weak X h 0 3 (by decide) (b03.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have p02 := ljPair_ge_neg_one (sqDist X 0 2)
  have p04 := ljPair_ge_neg_one (sqDist X 0 4)
  have p13 := ljPair_ge_neg_one (sqDist X 1 3)
  have p15 := ljPair_ge_neg_one (sqDist X 1 5)
  have p24 := ljPair_ge_neg_one (sqDist X 2 4)
  have p25 := ljPair_ge_neg_one (sqDist X 2 5)
  have p34 := ljPair_ge_neg_one (sqDist X 3 4)
  have p35 := ljPair_ge_neg_one (sqDist X 3 5)
  have p45 := ljPair_ge_neg_one (sqDist X 4 5)
  have n02 := narrow (h.1 0 2 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n04 := narrow (h.1 0 4 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n13 := narrow (h.1 1 3 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n15 := narrow (h.1 1 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n24 := narrow (h.1 2 4 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n25 := narrow (h.1 2 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n34 := narrow (h.1 3 4 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n35 := narrow (h.1 3 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  have n45 := narrow (h.1 4 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l05.2,l12.2,l14.2,l23.2,p02,p04,p13,p15,p24,p25,p34,p35,p45])
  let u := (X 0 0+X 5 0-X 2 0-X 4 0)^2+(X 0 1+X 5 1-X 2 1-X 4 1)^2
  have hu : u ≤ 8/5*(((sqDist X 0 4)-1)^2+((sqDist X 0 2)-1)^2+((sqDist X 4 5)-1)^2+((sqDist X 2 5)-1)^2) := by
    have b : u ≤ 8/5*(((sqDist X 0 4)-1)^2+((sqDist X 0 2)-1)^2+((sqDist X 5 4)-1)^2+((sqDist X 2 5)-1)^2) :=
      Five.reflect_bound ![X 0,X 2,X 5,X 4,X 4] 0 1 2 n24.1 n04.1 n02.1 (by change Five.band (sqDist X 5 4); rw [sym X 4 5]; exact n45.1)
        n25.1 l05.1
    rw [sym X 4 5] at b
    exact b
  let v := (X 1 0+X 4 0-X 3 0-X 5 0)^2+(X 1 1+X 4 1-X 3 1-X 5 1)^2
  have hv : v ≤ 8/5*(((sqDist X 1 5)-1)^2+((sqDist X 1 3)-1)^2+((sqDist X 4 5)-1)^2+((sqDist X 3 4)-1)^2) := by
    have b : v ≤ 8/5*(((sqDist X 1 5)-1)^2+((sqDist X 1 3)-1)^2+((sqDist X 4 5)-1)^2+((sqDist X 3 4)-1)^2) :=
      Five.reflect_bound ![X 1,X 3,X 4,X 5,X 5] 0 1 2 n35.1 n15.1 n13.1 n45.1
        n34.1 l14.1
    exact b
  let w := (X 2 0+X 3 0-X 4 0-X 5 0)^2+(X 2 1+X 3 1-X 4 1-X 5 1)^2
  have hw : w ≤ 8/5*(((sqDist X 2 5)-1)^2+((sqDist X 2 4)-1)^2+((sqDist X 3 5)-1)^2+((sqDist X 3 4)-1)^2) := by
    have b : w ≤ 8/5*(((sqDist X 2 5)-1)^2+((sqDist X 2 4)-1)^2+((sqDist X 3 5)-1)^2+((sqDist X 4 3)-1)^2) :=
      Five.reflect_bound ![X 2,X 4,X 3,X 5,X 5] 0 1 2 n45.1 n25.1 n24.1 n35.1
        (by change Five.band (sqDist X 4 3); rw [sym X 3 4]; exact n34.1) l23.1
    rw [sym X 3 4] at b
    exact b
  refine _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Fan693_impossible
    (sqDist X 0 2) (sqDist X 0 4) (sqDist X 1 3) (sqDist X 1 5) (sqDist X 2 4) (sqDist X 2 5) (sqDist X 3 4) (sqDist X 3 5) (sqDist X 4 5) (sqDist X 0 1) (sqDist X 0 3) (sqDist X 0 5) (sqDist X 1 2) (sqDist X 1 4) (sqDist X 2 3) u v w
    (by unfold u; positivity) (by unfold v; positivity) (by unfold w; positivity)
    (by unfold U6; linarith only [cost])
    ⟨h.1 0 2 (by decide),n02.2⟩
    ⟨h.1 0 4 (by decide),n04.2⟩
    ⟨h.1 1 3 (by decide),n13.2⟩
    ⟨h.1 1 5 (by decide),n15.2⟩
    ⟨h.1 2 4 (by decide),n24.2⟩
    ⟨h.1 2 5 (by decide),n25.2⟩
    ⟨h.1 3 4 (by decide),n34.2⟩
    ⟨h.1 3 5 (by decide),n35.2⟩
    ⟨h.1 4 5 (by decide),n45.2⟩
    l01.1 l03.1 l05.1 l12.1 l14.1 l23.1
    (by linarith only [hu]) (by linarith only [hv]) (by linarith only [hw])
    ?_ ?_ ?_ ?_ ?_ ?_ (by linarith only [l01.2,l03.2,l05.2,l12.2,l14.2,l23.2])
  · simp only [sqDist,Fin.sum_univ_two,u,v,w]
    constructor
    · linarith only [sq_nonneg ((X 0 0+X 5 0-X 2 0-X 4 0)+(X 1 0+X 4 0-X 3 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 5 1-X 2 1-X 4 1)+(X 1 1+X 4 1-X 3 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1)),sq_nonneg ((X 0 0+X 5 0-X 2 0-X 4 0)),sq_nonneg ((X 0 1+X 5 1-X 2 1-X 4 1)),sq_nonneg ((X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 1 1+X 4 1-X 3 1-X 5 1))]
    · linarith only [sq_nonneg ((X 0 0+X 5 0-X 2 0-X 4 0)-(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 0 1+X 5 1-X 2 1-X 4 1)-(X 1 1+X 4 1-X 3 1-X 5 1)),sq_nonneg ((X 0 0+X 5 0-X 2 0-X 4 0)-(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 5 1-X 2 1-X 4 1)-(X 2 1+X 3 1-X 4 1-X 5 1)),sq_nonneg ((X 1 0+X 4 0-X 3 0-X 5 0)-(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 1 1+X 4 1-X 3 1-X 5 1)-(X 2 1+X 3 1-X 4 1-X 5 1))]
  · simp only [sqDist,Fin.sum_univ_two,u,w]
    constructor
    · linarith only [sq_nonneg ((X 0 0+X 5 0-X 2 0-X 4 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 5 1-X 2 1-X 4 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
    · linarith only [sq_nonneg (-(X 0 0+X 5 0-X 2 0-X 4 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg (-(X 0 1+X 5 1-X 2 1-X 4 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
  · simp only [sqDist,Fin.sum_univ_two,u]; ring
  · simp only [sqDist,Fin.sum_univ_two,v,w]
    constructor
    · linarith only [sq_nonneg ((X 1 0+X 4 0-X 3 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 1 1+X 4 1-X 3 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
    · linarith only [sq_nonneg (-(X 1 0+X 4 0-X 3 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg (-(X 1 1+X 4 1-X 3 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
  · simp only [sqDist,Fin.sum_univ_two,v]; ring
  · simp only [sqDist,Fin.sum_univ_two,w]; ring

end
end MorseAnd2DLJ.Six
