module

public import FormalChemResearch.CatalysisHopfERK.Jets

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open FormalChem.Dynamics.HopfBifurcation
namespace Jet4

def P : M3 := Matrix.of ![![2, 0, 6/29],
    ![-262/449, -406/449, -2/29],
    ![1160/449, 406/449, 1]]
def W : M3 := Matrix.of ![![9/14, -1/7, -1/7],
    ![-13/42, -47/42, -8/609],
    ![-29/21, 29/21, 29/21]]
def graph : Quadratic := ⟨0, 0, 0⟩
def fx : Quadratic := ⟨-3201452/4233621, -402636/201601, 2131094/604803⟩
def fy : Quadratic := ⟨-1247586/1411207, 361688/201601, -1777874/201601⟩
def gx : Cubic := ⟨-929411464/1900895829, 1625963068/271556547, 2190646892/271556547, -334617080/90518849⟩
def gy : Cubic := ⟨1544139444/633631943, -1256771608/90518849, -1860268452/90518849, 956048800/90518849⟩

theorem expansion :
    CenterJet (net4.massActionVF (rates4 1)) (species4 1) P W graph fx fy gx gy 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,W,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  · norm_num [P]
  · intro t
    refine ⟨fun r => ![-576*r^5*t^7/17249876309 + 1248*r^4*t^6/594823321 - 976*r^3*t^5/20511149 + 280*r^2*t^4/707281 + 24*r*t^3/170723 - 172*t^2/17661,
      11520*r^5*t^7/120749134163 - 24960*r^4*t^6/4163763247 + 19520*r^3*t^5/143578043 - 800*r^2*t^4/707281 + 188*r*t^3/170723 - 50*t^2/5887,
      0],?_,?_⟩
    · apply continuous_pi
      intro i
      fin_cases i <;> norm_num <;> fun_prop
    intro r
    funext i
    simp only [field4,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    fin_cases i <;> norm_num [P,W,rates4,species4,coord,
      Pi.smul_apply] <;> ring
  · intro a b
    refine ⟨fun r => ![127051120280*a^4/40642963201 + 180002698400*a^3*b/40642963201 - 329111557600*a^2*b^2/40642963201 - 425632925760*a*b^3/40642963201 + 67927267240*b^4/40642963201 + r^3*(-2469087337664*a^7/18248690477249 - 19130714868160*a^6*b/18248690477249 - 59290612492160*a^5*b^2/18248690477249 - 91877819358080*a^4*b^3/18248690477249 - 71187776067520*a^3*b^4/18248690477249 - 22062776399552*a^2*b^5/18248690477249) + r^2*(18687786986976*a^6/18248690477249 + 112009605373120*a^5*b/18248690477249 + 245535551732800*a^4*b^2/18248690477249 + 223031653098240*a^3*b^3/18248690477249 + 50809595895520*a^2*b^4/18248690477249 - 22062776399552*a*b^5/18248690477249) + r*(-51975180500336*a^5/18248690477249 - 210753067187600*a^4*b/18248690477249 - 232389419192000*a^3*b^2/18248690477249 + 22103465836480*a^2*b^3/18248690477249 + 104200427946160*a*b^4/18248690477249 - 5515694099888*b^5/18248690477249),
      -363003200800*a^4/40642963201 - 514293424000*a^3*b/40642963201 + 940318736000*a^2*b^2/40642963201 + 1216094073600*a*b^3/40642963201 - 194077906400*b^4/40642963201 + r^3*(49381746753280*a^7/127740833340743 + 54659185337600*a^6*b/18248690477249 + 169401749977600*a^5*b^2/18248690477249 + 262508055308800*a^4*b^3/18248690477249 + 203393645907200*a^3*b^4/18248690477249 + 63036503998720*a^2*b^5/18248690477249) + r^2*(-373755739739520*a^6/127740833340743 - 320027443923200*a^5*b/18248690477249 - 701530147808000*a^4*b^2/18248690477249 - 637233294566400*a^3*b^3/18248690477249 - 145170273987200*a^2*b^4/18248690477249 + 63036503998720*a*b^5/18248690477249) + r*(1039503610006720*a^5/127740833340743 + 602151620536000*a^4*b/18248690477249 + 663969769120000*a^3*b^2/18248690477249 - 63152759532800*a^2*b^3/18248690477249 - 297715508417600*a*b^4/18248690477249 + 15759125999680*b^5/18248690477249),
      0],?_,?_⟩
    · apply continuous_pi
      intro i
      fin_cases i <;> norm_num <;> fun_prop
    intro r
    funext i
    rw [FormalChem.Dynamics.HopfBifurcation.quadratic_deriv]
    simp only [field4,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    fin_cases i <;> norm_num [P,W,rates4,species4,coord,
      graph,fx,fy,gx,gy,rotation,Quadratic.eval,Cubic.eval] <;> ring

end Jet4

open Jet4 in
theorem net4_lyapunov :
    CenterJet (net4.massActionVF (rates4 1)) (species4 1) P W graph fx fy gx gy 0 ∧
    coefficient fx fy gx gy = -448865/132006 ∧ coefficient fx fy gx gy < 0 := by
  refine ⟨expansion,?_⟩
  norm_num [coefficient,firstLyapunov,fx,fy,gx,gy]

end CatalysisHopfERK.FeliuKaihnsa
