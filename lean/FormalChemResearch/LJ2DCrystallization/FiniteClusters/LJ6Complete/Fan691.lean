module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Fan691_impossible (a b c d e f g h i r s t x y z u v w : ℝ)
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
    (hu : u ≤ 8/5*((a-1)^2+(b-1)^2+(h-1)^2+(i-1)^2))
    (hv : v ≤ 8/5*((c-1)^2+(d-1)^2+(g-1)^2+(i-1)^2))
    (hw : w ≤ 8/5*((e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2))
    (er : 0 ≤ 2*a+2*c-r ∧ 2*a+2*c-r ≤ 2*u+2*v)
    (es : 0 ≤ 2*b+2*e-s ∧ 2*b+2*e-s ≤ 2*u+2*w)
    (et : a+b-g+h+i-t = u)
    (ex : 0 ≤ 2*d+2*f-x ∧ 2*d+2*f-x ≤ 2*v+2*w)
    (ey : c+d+g-h+i-y = v)
    (ez : e+f+g+h-i-z = w)
    : False := by
  have la := coarse ha.1 ha.2 0 le_rfl
  have lb := coarse hb.1 hb.2 0 le_rfl
  have lc := coarse hc.1 hc.2 0 le_rfl
  have ld := coarse hd.1 hd.2 0 le_rfl
  have le := coarse he.1 he.2 0 le_rfl
  have lf := coarse hf.1 hf.2 0 le_rfl
  have lg := coarse hg.1 hg.2 0 le_rfl
  have lh := coarse hh.1 hh.2 0 le_rfl
  have li := coarse hi.1 hi.2 0 le_rfl
  have lr := diagonal_support hr (show 0 ≤ (2*a+2*c)-r by linarith only [er.1])
  rw [add_sub_cancel] at lr
  have ls := diagonal_support hs (show 0 ≤ (2*b+2*e)-s by linarith only [es.1])
  rw [add_sub_cancel] at ls
  have lt := Five.outer ht (show 0 ≤ (a+b-g+h+i)-t by linarith only [et,pu,pv,pw])
  rw [add_sub_cancel] at lt
  have lx := diagonal_support hx (show 0 ≤ (2*d+2*f)-x by linarith only [ex.1])
  rw [add_sub_cancel] at lx
  have ly := Five.outer hy (show 0 ≤ (c+d+g-h+i)-y by linarith only [ey,pu,pv,pw])
  rw [add_sub_cancel] at ly
  have lz := Five.outer hz (show 0 ≤ (e+f+g+h-i)-z by linarith only [ez,pu,pv,pw])
  rw [add_sub_cancel] at lz
  have s0 := sq_nonneg (346374144*(a-1)-11943936*(b-1)-23887872*(c-1)+11943936*(g-1)-11943936*(h-1)-11943936*(i-1)+8769325)
  have s1 := sq_nonneg (1672151040*(b-1)-3981312*(c-1)-115458048*(e-1)+59719680*(g-1)-59719680*(h-1)-59719680*(i-1)+43846625)
  have s2 := sq_nonneg (8043577344*(c-1)-278691840*(d-1)-1327104*(e-1)-258785280*(g-1)+258785280*(h-1)-298598400*(i-1)+219233125)
  have s3 := sq_nonneg (1048432730112*(d-1)-5971968*(e-1)-72392196096*(f-1)-37360631808*(g-1)+37360631808*(h-1)-37539790848*(i-1)
      +27561988475)
  have s4 := sq_nonneg (60519529562112*(e-1)-2096889348096*(f-1)-1947422932992*(g-1)-2246307987456*(h-1)+1946706296832*(i-1)
      +1649781881575)
  have s5 := sq_nonneg (130117238784*(f-1)-4980621312*(g-1)-4359536640*(h-1)+4335648768*(i-1)+3674347175)
  have s6 := sq_nonneg (1027262103552*(g-1)+69394268160*(h-1)+69394268160*(i-1)+32678532775)
  have s7 := sq_nonneg (1096656371712*(h-1)+69394268160*(i-1)+32678532775)
  have s8 := sq_nonneg (2782937088*(i-1)+77991725)
  have s9 := sq_nonneg ((1:ℝ))
  norm_num [Curvature.g,U6,show ljPair 3 = -(53:ℝ)/729 by norm_num [ljPair],
    show ljPair 4 = -(127:ℝ)/4096 by norm_num [ljPair]] at cost lr ls lt lx ly lz
  linarith only [cost,la,lb,lc,ld,le,lf,lg,lh,li,lr,ls,lt,lx,ly,lz,hu,hv,hw,er.2,es.2,et,ex.2,ey,ez,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9]

theorem exclude691 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 691) : False := by
  obtain ⟨b01,b02,_,_,b05,b12,_,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have p03 := ljPair_ge_neg_one (sqDist X 0 3)
  have p04 := ljPair_ge_neg_one (sqDist X 0 4)
  have p13 := ljPair_ge_neg_one (sqDist X 1 3)
  have p15 := ljPair_ge_neg_one (sqDist X 1 5)
  have p24 := ljPair_ge_neg_one (sqDist X 2 4)
  have p25 := ljPair_ge_neg_one (sqDist X 2 5)
  have p34 := ljPair_ge_neg_one (sqDist X 3 4)
  have p35 := ljPair_ge_neg_one (sqDist X 3 5)
  have p45 := ljPair_ge_neg_one (sqDist X 4 5)
  have n03 := narrow (h.1 0 3 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n04 := narrow (h.1 0 4 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n13 := narrow (h.1 1 3 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n15 := narrow (h.1 1 5 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n24 := narrow (h.1 2 4 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n25 := narrow (h.1 2 5 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n34 := narrow (h.1 3 4 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n35 := narrow (h.1 3 5 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  have n45 := narrow (h.1 4 5 (by decide))
    (by linarith only [cost,l01.2,l02.2,l05.2,l12.2,l14.2,l23.2,p03,p04,p13,p15,p24,p25,p34,p35,p45])
  let u := (X 0 0+X 5 0-X 3 0-X 4 0)^2+(X 0 1+X 5 1-X 3 1-X 4 1)^2
  have hu : u ≤ 8/5*(((sqDist X 0 4)-1)^2+((sqDist X 0 3)-1)^2+((sqDist X 4 5)-1)^2+((sqDist X 3 5)-1)^2) := by
    have b : u ≤ 8/5*(((sqDist X 0 4)-1)^2+((sqDist X 0 3)-1)^2+((sqDist X 5 4)-1)^2+((sqDist X 3 5)-1)^2) :=
      Five.reflect_bound ![X 0,X 3,X 5,X 4,X 4] 0 1 2 n34.1 n04.1 n03.1 (by change Five.band (sqDist X 5 4); rw [sym X 4 5]; exact n45.1)
        n35.1 l05.1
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
  refine _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Fan691_impossible
    (sqDist X 0 3) (sqDist X 0 4) (sqDist X 1 3) (sqDist X 1 5) (sqDist X 2 4) (sqDist X 2 5) (sqDist X 3 4) (sqDist X 3 5) (sqDist X 4 5) (sqDist X 0 1) (sqDist X 0 2) (sqDist X 0 5) (sqDist X 1 2) (sqDist X 1 4) (sqDist X 2 3) u v w
    (by unfold u; positivity) (by unfold v; positivity) (by unfold w; positivity)
    (by unfold U6; linarith only [cost])
    ⟨h.1 0 3 (by decide),n03.2⟩
    ⟨h.1 0 4 (by decide),n04.2⟩
    ⟨h.1 1 3 (by decide),n13.2⟩
    ⟨h.1 1 5 (by decide),n15.2⟩
    ⟨h.1 2 4 (by decide),n24.2⟩
    ⟨h.1 2 5 (by decide),n25.2⟩
    ⟨h.1 3 4 (by decide),n34.2⟩
    ⟨h.1 3 5 (by decide),n35.2⟩
    ⟨h.1 4 5 (by decide),n45.2⟩
    l01.1 l02.1 l05.1 l12.1 l14.1 l23.1
    (by linarith only [hu]) (by linarith only [hv]) (by linarith only [hw])
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sqDist,Fin.sum_univ_two,u,v]
    constructor
    · linarith only [sq_nonneg ((X 0 0+X 5 0-X 3 0-X 4 0)+(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 0 1+X 5 1-X 3 1-X 4 1)+(X 1 1+X 4 1-X 3 1-X 5 1))]
    · linarith only [sq_nonneg (-(X 0 0+X 5 0-X 3 0-X 4 0)+(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg (-(X 0 1+X 5 1-X 3 1-X 4 1)+(X 1 1+X 4 1-X 3 1-X 5 1))]
  · simp only [sqDist,Fin.sum_univ_two,u,w]
    constructor
    · linarith only [sq_nonneg ((X 0 0+X 5 0-X 3 0-X 4 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 5 1-X 3 1-X 4 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
    · linarith only [sq_nonneg (-(X 0 0+X 5 0-X 3 0-X 4 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg (-(X 0 1+X 5 1-X 3 1-X 4 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
  · simp only [sqDist,Fin.sum_univ_two,u]; ring
  · simp only [sqDist,Fin.sum_univ_two,v,w]
    constructor
    · linarith only [sq_nonneg ((X 1 0+X 4 0-X 3 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 1 1+X 4 1-X 3 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
    · linarith only [sq_nonneg (-(X 1 0+X 4 0-X 3 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg (-(X 1 1+X 4 1-X 3 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
  · simp only [sqDist,Fin.sum_univ_two,v]; ring
  · simp only [sqDist,Fin.sum_univ_two,w]; ring

end
end MorseAnd2DLJ.Six
