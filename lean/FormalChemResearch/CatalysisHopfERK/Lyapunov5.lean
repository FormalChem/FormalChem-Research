module

public import FormalChemResearch.CatalysisHopfERK.Jets

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open FormalChem.Dynamics.HopfBifurcation
namespace Jet5

def P : M3 := Matrix.of ![![2, 0, -5/9],
    ![-12/13, -34/13, -10/9],
    ![12/13, -18/13, 1]]
def W : M3 := Matrix.of ![![81/202, -15/202, 85/606],
    ![1/101, -49/202, -80/303],
    ![-36/101, -27/101, 51/101]]
def graph : Quadratic := ⟨-43299/85345, -36522/17069, -39069/85345⟩
def fx : Quadratic := ⟨-11172/17069, -15130/17069, 46818/17069⟩
def fy : Quadratic := ⟨-28092/17069, -79186/17069, 1156/17069⟩
def gx : Cubic := ⟨22122388/22411597, 88300957/22411597, 20148694/22411597, -31954101/22411597⟩
def gy : Cubic := ⟨36092092/22411597, 164158937/22411597, 102097082/22411597, -13947633/22411597⟩

theorem expansion :
    CenterJet (net5.massActionVF (rates5 1)) (species5 1) P W graph fx fy gx gy (-10) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,W,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  · norm_num [P]
  · intro t
    refine ⟨fun r => ![-9250*r*t^3/24543 + 6775*t^2/8181,
      -25000*r*t^3/73629 + 4625*t^2/8181,
      -1000*r*t^3/8181 + 1700*t^2/909],?_,?_⟩
    · apply continuous_pi
      intro i
      fin_cases i <;> norm_num <;> fun_prop
    intro r
    funext i
    simp only [field5,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    fin_cases i <;> norm_num [P,W,rates5,species5,
      Pi.smul_apply] <;> ring
  · intro a b
    refine ⟨fun r => ![-23500248401*a^4/29426426861 - 146009788460*a^3*b/29426426861 - 182164079672*a^2*b^2/29426426861 + 113030052840*a*b^3/29426426861 + 33236297829*b^4/29426426861 + r^2*(24720602148282*a^6/502279680090409 + 312771368273940*a^5*b/502279680090409 + 1386004461454026*a^4*b^2/502279680090409 + 2418813349358280*a^3*b^3/502279680090409 + 1250601822318006*a^2*b^4/502279680090409 + 254645407352340*a*b^5/502279680090409 + 18160271288262*b^6/502279680090409) + r*(71936900868*a^5/382543549193 + 432072118932*a^4*b/382543549193 - 64266356424*a^3*b^2/382543549193 - 2875166388456*a^2*b^3/382543549193 - 1271070898092*a*b^4/382543549193 - 142236632988*b^5/382543549193),
      -22540328815*a^4/29426426861 - 143087083700*a^3*b/29426426861 - 190930885030*a^2*b^2/29426426861 + 91410175300*a*b^3/29426426861 + 28828081785*b^4/29426426861 + r^2*(22270812746200*a^6/502279680090409 + 281776007454000*a^5*b/502279680090409 + 1248652667976600*a^4*b^2/502279680090409 + 2179111125548000*a^3*b^3/502279680090409 + 1126668308394600*a^2*b^4/502279680090409 + 229410276894000*a*b^5/502279680090409 + 16360604764200*b^6/502279680090409) + r*(64808018800*a^5/382543549193 + 389254161200*a^4*b/382543549193 - 57897618400*a^3*b^2/382543549193 - 2590239989600*a^2*b^3/382543549193 - 1145108917200*a*b^4/382543549193 - 128141110800*b^5/382543549193),
      6758640*a^3/1723969 + 26318484*a^2*b/1723969 - 2588328*a*b^2/1723969 - 2656692*b^3/1723969 + r^3*(8017492588632*a^6/502279680090409 + 101439362683440*a^5*b/502279680090409 + 449514960471576*a^4*b^2/502279680090409 + 784480005197280*a^3*b^3/502279680090409 + 405600591022056*a^2*b^4/502279680090409 + 82587699681840*a*b^5/502279680090409 + 5889817715112*b^6/502279680090409) + r^2*(23330886768*a^5/382543549193 + 140131498032*a^4*b/382543549193 - 20843142624*a^3*b^2/382543549193 - 932486396256*a^2*b^3/382543549193 - 412239210192*a*b^4/382543549193 - 46130799888*b^5/382543549193) + r*(4509157860*a^4/29426426861 + 54967299120*a^3*b/29426426861 + 178578257760*a^2*b^2/29426426861 + 128984116320*a*b^3/29426426861 + 20655780300*b^4/29426426861)],?_,?_⟩
    · apply continuous_pi
      intro i
      fin_cases i <;> norm_num <;> fun_prop
    intro r
    funext i
    rw [FormalChem.Dynamics.HopfBifurcation.quadratic_deriv]
    simp only [field5,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    fin_cases i <;> norm_num [P,W,rates5,species5,
      graph,fx,fy,gx,gy,rotation,Quadratic.eval,Cubic.eval] <;> ring

end Jet5

open Jet5 in
theorem net5_lyapunov :
    CenterJet (net5.massActionVF (rates5 1)) (species5 1) P W graph fx fy gx gy (-10) ∧
    coefficient fx fy gx gy = -6985/34138 ∧ coefficient fx fy gx gy < 0 := by
  refine ⟨expansion,?_⟩
  norm_num [coefficient,firstLyapunov,fx,fy,gx,gy]

end CatalysisHopfERK.FeliuKaihnsa
