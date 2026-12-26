module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Scalar

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def deviation (a b c d e f g h i : ℝ) := (a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2+(e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2+(i-1)^2

def projectedError (a b c d e f g h i : ℝ) :=
  ((-a+2*b-c+2*d-e+f-g+h+i)-sqDist fan 0 1)^2+((2*b+2*h)-sqDist fan 0 3)^2+((a+b+e-f+i)-sqDist fan 0 4)^2+((2*d+2*f)-sqDist fan 1 2)^2+((c+d+g-h+i)-sqDist fan 1 4)^2+((e+f+g+h-i)-sqDist fan 2 3)^2+((a)-sqDist fan 0 2)^2+((b)-sqDist fan 0 5)^2+((c)-sqDist fan 1 3)^2+((d)-sqDist fan 1 5)^2+((e)-sqDist fan 2 4)^2+((f)-sqDist fan 2 5)^2+((g)-sqDist fan 3 4)^2+((h)-sqDist fan 3 5)^2+((i)-sqDist fan 4 5)^2

def support (a b c d e f g h i : ℝ) :=
  (ljPair 3 + Curvature.g 3*((-a+2*b-c+2*d-e+f-g+h+i)-3) - 8/100*((-a+2*b-c+2*d-e+f-g+h+i)-3)^2)+(ljPair 4 + Curvature.g 4*((2*b+2*h)-4) - 4/100*((2*b+2*h)-4)^2)+(ljPair 3 + Curvature.g 3*((a+b+e-f+i)-3) - 8/100*((a+b+e-f+i)-3)^2)+(ljPair 4 + Curvature.g 4*((2*d+2*f)-4) - 4/100*((2*d+2*f)-4)^2)+(ljPair 3 + Curvature.g 3*((c+d+g-h+i)-3) - 8/100*((c+d+g-h+i)-3)^2)+(ljPair 3 + Curvature.g 3*((e+f+g+h-i)-3) - 8/100*((e+f+g+h-i)-3)^2) - 8/5*(65/100*((a-1)^2+(b-1)^2+(e-1)^2+(i-1)^2)+104/100*((e-1)^2+(f-1)^2+(g-1)^2+(h-1)^2)+65/100*((c-1)^2+(d-1)^2+(g-1)^2+(i-1)^2))

theorem coarse_bound (a b c d e f g h i : ℝ)
    (cost : ljPair a+ljPair b+ljPair c+ljPair d+ljPair e+ljPair f+ljPair g+ljPair h+ljPair i + support a b c d e f g h i ≤ U6)
    (ha : 0 < a ∧ a ≤ 126/100)
    (hb : 0 < b ∧ b ≤ 126/100)
    (hc : 0 < c ∧ c ≤ 126/100)
    (hd : 0 < d ∧ d ≤ 126/100)
    (he : 0 < e ∧ e ≤ 126/100)
    (hf : 0 < f ∧ f ≤ 126/100)
    (hg : 0 < g ∧ g ≤ 126/100)
    (hh : 0 < h ∧ h ≤ 126/100)
    (hi : 0 < i ∧ i ≤ 126/100)
    : 3/10*deviation a b c d e f g h i ≤ 3/1250 := by
  have la := coarse ha.1 ha.2 (0/1000) (by norm_num)
  have lb := coarse hb.1 hb.2 (218/1000) (by norm_num)
  have lc := coarse hc.1 hc.2 (0/1000) (by norm_num)
  have ld := coarse hd.1 hd.2 (218/1000) (by norm_num)
  have le := coarse he.1 he.2 (55/1000) (by norm_num)
  have lf := coarse hf.1 hf.2 (110/1000) (by norm_num)
  have lg := coarse hg.1 hg.2 (55/1000) (by norm_num)
  have lh := coarse hh.1 hh.2 (110/1000) (by norm_num)
  have li := coarse hi.1 hi.2 (135/1000) (by norm_num)
  have s0 := sq_nonneg (105*(a-1)+4*(b-1)-4*(c-1)+8*(d-1)-8*(e-1)+8*(f-1)-4*(g-1)+4*(h-1))
  have s1 := sq_nonneg (2955792384*(b-1)+284000256*(c-1)-568000512*(d-1)+149962752*(e-1)-149962752*(f-1)+284000256*(g-1)
      -562692096*(h-1)-418037760*(i-1)+36695309)
  have s2 := sq_nonneg (576735966720*(c-1)+32539760640*(d-1)-26149754880*(e-1)+26149754880*(f-1)-49522544640*(g-1)+53782548480*(h-1)
      +6390005760*(i-1)-560914009)
  have s3 := sq_nonneg (373383489024000*(d-1)+44768380354560*(e-1)-81679482224640*(f-1)+29415943618560*(g-1)-36709070192640*(h-1)
      -66306342666240*(i-1)+5820363530791)
  have s4 := sq_nonneg (1455706491816960*(e-1)+668770284072960*(f-1)-922999037091840*(g-1)+235063946280960*(h-1)+595936460943360*(i-1)
      +18574153234751)
  have s5 := sq_nonneg (19263523688017920*(f-1)+2537908886568960*(g-1)-4479124958576640*(h-1)-984060336291840*(i-1)+154341658709431)
  have s6 := sq_nonneg (49121655683788477440*(g-1)+60870404807492014080*(h-1)+63151840486720327680*(i-1)+1571513713501524913)
  have s7 := sq_nonneg (28253863342080*(h-1)-10308870881280*(i-1)+177561035327)
  have s8 := sq_nonneg (495118414736640*(i-1)+6731618290279)
  have s9 := sq_nonneg ((1:ℝ))
  norm_num [support,Curvature.g,U6,show ljPair 3 = -(53:ℝ)/729 by norm_num [ljPair],
    show ljPair 4 = -(127:ℝ)/4096 by norm_num [ljPair]] at cost
  norm_num [deviation,projectedError,sqDist,fan,Fin.sum_univ_two]
  linarith only [cost,la,lb,lc,ld,le,lf,lg,lh,li,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9]

theorem fine_bound (a b c d e f g h i : ℝ)
    (cost : ljPair a+ljPair b+ljPair c+ljPair d+ljPair e+ljPair f+ljPair g+ljPair h+ljPair i + support a b c d e f g h i ≤ U6)
    (ha : 0 < a ∧ a ≤ 109/100)
    (hb : 0 < b ∧ b ≤ 109/100)
    (hc : 0 < c ∧ c ≤ 109/100)
    (hd : 0 < d ∧ d ≤ 109/100)
    (he : 0 < e ∧ e ≤ 109/100)
    (hf : 0 < f ∧ f ≤ 109/100)
    (hg : 0 < g ∧ g ≤ 109/100)
    (hh : 0 < h ∧ h ≤ 109/100)
    (hi : 0 < i ∧ i ≤ 109/100)
    : 9/10*deviation a b c d e f g h i + 3/50*projectedError a b c d e f g h i ≤ 7/2000 := by
  have la := fine ha.1 ha.2 (0/1000) (by norm_num)
  have lb := fine hb.1 hb.2 (166/1000) (by norm_num)
  have lc := fine hc.1 hc.2 (0/1000) (by norm_num)
  have ld := fine hd.1 hd.2 (166/1000) (by norm_num)
  have le := fine he.1 he.2 (33/1000) (by norm_num)
  have lf := fine hf.1 hf.2 (88/1000) (by norm_num)
  have lg := fine hg.1 hg.2 (33/1000) (by norm_num)
  have lh := fine hh.1 hh.2 (88/1000) (by norm_num)
  have li := fine hi.1 hi.2 (101/1000) (by norm_num)
  have s0 := sq_nonneg (33200000000000000000*(a-1)+1400000000000000000*(b-1)-1400000000000000000*(c-1)+2800000000000000000*(d-1)
      -2800000000000000000*(e-1)+2800000000000000000*(f-1)-1400000000000000000*(g-1)+1400000000000000000*(h-1)
      +32125159665651903)
  have s1 := sq_nonneg (5030343000000000000000000*(b-1)+576639000000000000000000*(c-1)-1153278000000000000000000*(d-1)
      +306180000000000000000000*(e-1)-306180000000000000000000*(f-1)+576639000000000000000000*(g-1)
      -1383399000000000000000000*(h-1)-847098000000000000000000*(i-1)+63038584173962680012879)
  have s2 := sq_nonneg (275102973000000000000000000*(c-1)+18222813000000000000000000*(d-1)-14186340000000000000000000*(e-1)
      +14186340000000000000000000*(f-1)-26717607000000000000000000*(g-1)+30561867000000000000000000*(h-1)
      +4036473000000000000000000*(i-1)-19690894424293758476609)
  have s3 := sq_nonneg (801544491000000000000000000*(d-1)+120229231500000000000000000*(e-1)-257780718000000000000000000*(f-1)
      +82002658500000000000000000*(g-1)-114582762000000000000000000*(h-1)-178638169500000000000000000*(i-1)
      +13170889625082237894785251)
  have s4 := sq_nonneg (170966663825400000000000000000*(e-1)+35350741629000000000000000000*(f-1)-43453101321000000000000000000*(g-1)
      +14708392209000000000000000000*(h-1)+29573043381000000000000000000*(i-1)+1683282102203713034872133167)
  have s5 := sq_nonneg (77471034213603600000000000000000*(f-1)+8422789064256000000000000000000*(g-1)
      -20721572872434000000000000000000*(h-1)-4529450417436000000000000000000*(i-1)
      +700981708988783677861156886149)
  have s6 := sq_nonneg (1056103794057603600000000000000000*(g-1)+304899960020166000000000000000000*(h-1)
      +258240028688649000000000000000000*(i-1)+12730731836239037263830283635683)
  have s7 := sq_nonneg (15086960596800000000000000000*(h-1)-1830119508000000000000000000*(i-1)+166499349628040646382217927)
  have s8 := sq_nonneg (261177858486000000000000000000*(i-1)+3955081928608483894006530937)
  have s9 := sq_nonneg ((1:ℝ))
  norm_num [support,Curvature.g,U6,show ljPair 3 = -(53:ℝ)/729 by norm_num [ljPair],
    show ljPair 4 = -(127:ℝ)/4096 by norm_num [ljPair]] at cost
  norm_num [deviation,projectedError,sqDist,fan,Fin.sum_univ_two]
  linarith only [cost,la,lb,lc,ld,le,lf,lg,lh,li,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9]


end
end MorseAnd2DLJ.Six
