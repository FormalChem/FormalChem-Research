module

public import FormalChemResearch.CatalysisHopfERK.Rates

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open Filter Topology

theorem net5_branch {m : ℝ} (h : 0 < m) :
    PosRates (rates5 m) ∧ net5.IsPosEquilibrium (rates5 m) (species5 m) ∧
    (massActionJac net5 (rates5 m) (species5 m)).charpoly =
      mono3 (5*(m+1)/m) (1/m^2) (10/m^2) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro i; fin_cases i <;> norm_num [rates5]; exact h
  · intro i; fin_cases i <;> norm_num [species5] <;> positivity
  · rw [field5]
    funext i
    fin_cases i <;> norm_num [species5,rates5] <;> field_simp <;> ring
  · rw [jac5,cubic]
    norm_num [rates5,species5,det_fin_three]
    congr 1 <;> field_simp <;> ring

theorem factor5 {m s : ℝ} (hm : 0 < m) (hs : s < 0) (e : rate5 s = m) :
    mono3 (5*(m+1)/m) (1/m^2) (10/m^2) =
    (X-C (s/m))*mono2 (-2*(-(5*(m+1)+s)/(2*m))) (-10/(m*s)) := by
  have h : 5*s^2+10 ≠ 0 := by positivity
  have r := (div_eq_iff h).mp e
  have a : 1/m^2 = -10/(m*s) - s/m * (-2*(-(5*(m+1)+s)/(2*m))) := by
    field_simp [hs.ne]
    linarith
  have b : 10/m^2 = -(s/m)*(-10/(m*s)) := by field_simp [hs.ne]
  have c : 5*(m+1)/m = -2*(-(5*(m+1)+s)/(2*m)) - s/m := by field_simp; ring
  rw [a,b,c]
  simp only [mono2,mono3,map_sub,map_mul,map_neg]
  ring

theorem net5_crossing_family :
    ∃ a b, Crossing net5 Matrix.charpoly rates5 species5 a b (5/202) := by
  obtain ⟨r,hr,dr,inv⟩ := invert_rate rate5 (by norm_num [rate5]) rate5_deriv (by norm_num)
  let a := fun m => -(5*(m+1)+r m)/(2*m)
  let b := fun m => -10/(m*r m)
  have hd := dr.differentiableAt
  have ha : HasDerivAt a (5/202) 1 := by
    have d := (((((hasDerivAt_id' (1:ℝ)).add_const 1).const_mul 5).add dr).neg).div
      ((hasDerivAt_id' (1:ℝ)).const_mul 2) (by norm_num)
    convert d using 1
    norm_num [hr]
  have h0 : a 1 = 0 := by norm_num [a,hr]
  have h1 : b 1 = 1 := by norm_num [b,hr]
  have db : DifferentiableAt ℝ b 1 := by unfold b; fun_prop (disch := norm_num [hr])
  have disc := (ha.continuousAt.pow 2).eventually_lt db.continuousAt (by change a 1 ^ 2 < b 1; rw [h0,h1]; norm_num)
  refine ⟨a,b,h0,h1,ha,by norm_num,⟨?_,?_,db⟩,?_⟩
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> norm_num [species5] <;> fun_prop (disch := norm_num)
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> norm_num [rates5]
  · have hn := hd.continuousAt.eventually (gt_mem_nhds (by rw [hr]; norm_num : r 1 < 0))
    filter_upwards [inv,hn,disc,lt_mem_nhds (by norm_num : (0:ℝ)<1)] with m he hs hd hm
    obtain ⟨hp,hx,hc⟩ := net5_branch hm
    exact ⟨hp,hx,hd,_,.inr ⟨r m/m,(div_neg_of_neg_of_pos hs hm).ne,rfl⟩,
      hc.trans (factor5 hm hs he)⟩

end CatalysisHopfERK.FeliuKaihnsa
