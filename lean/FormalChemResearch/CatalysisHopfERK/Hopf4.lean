module

public import FormalChemResearch.CatalysisHopfERK.Rates

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open Filter Topology

theorem net4_reduced_charpoly :
    (leaf (massActionJac net4 (rates4 1) (species4 1))).charpoly = X^2+1 := by
  rw [jac4,leaf_char]
  norm_num [leaf,trace_fin_two,det_fin_two,species4,rates4,coord,mono2]

theorem net4_branch {s : ℝ} (hs : 0 < s) (hp : 0 < 29-2*s) (hd : 0 < 29*s^2-2) :
    PosRates (rates4 (rate4 s)) ∧ net4.IsPosEquilibrium (rates4 (rate4 s)) (species4 s) ∧
    net4.PosCompatClass (species4 1) (species4 s) ∧
    (leaf (massActionJac net4 (rates4 (rate4 s)) (species4 s))).charpoly =
      mono2 (-2*alpha4 s) (beta4 s) := by
  have px : IsPos (species4 s) := by
    intro i; fin_cases i <;> norm_num [species4,coord] <;> positivity
  refine ⟨?_,⟨px,?_⟩,⟨px,(net4_stoich _).mpr ?_⟩,?_⟩
  · intro i; fin_cases i <;> norm_num [rates4,rate4]; positivity
  · rw [field4]
    funext i
    fin_cases i <;> norm_num [rates4,species4,rate4,coord] <;> field_simp <;> ring
  · norm_num [species4,coord]
    field_simp
    ring
  · rw [jac4,leaf_char]
    norm_num [leaf,trace_fin_two,det_fin_two,species4,rates4,rate4,coord,alpha4,beta4]
    congr 1 <;> field_simp <;> ring

theorem net4_crossing_family :
    ∃ x a b, Crossing net4 (fun J => (leaf J).charpoly) rates4 x a b (-355/294) ∧
      x 1 = species4 1 ∧ ∀ᶠ m in 𝓝 (1 : ℝ), net4.PosCompatClass (species4 1) (x m) := by
  obtain ⟨r,hr,dr,inv⟩ := invert_rate rate4 (by norm_num [rate4]) rate4_deriv (by norm_num)
  have ha : HasDerivAt (alpha4 ∘ r) (-355/294) 1 := by
    have h : HasDerivAt alpha4 (355/378) (r 1) := hr.symm ▸ alpha4_deriv.hasDerivAt
    convert h.comp 1 dr using 1
    norm_num
  have hd : DifferentiableAt ℝ r 1 := dr.differentiableAt
  have hp : 0 < 29*r 1^2-2 := by rw [hr]; norm_num
  have hb : DifferentiableAt ℝ (beta4 ∘ r) 1 := by
    unfold beta4; fun_prop (disch := positivity)
  have disc := (ha.continuousAt.pow 2).eventually_lt hb.continuousAt
    (by norm_num [Function.comp,hr,alpha4,beta4])
  have reg : ∀ᶠ m in 𝓝 (1 : ℝ), 0 < r m ∧ 0 < 29-2*r m ∧ 0 < 29*r m^2-2 := by
    have e : ∀ᶠ s in 𝓝 (r 1), 0 < s ∧ 0 < 29-2*s ∧ 0 < 29*s^2-2 := by
      rw [hr]
      filter_upwards [Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)]
        with s hs
      obtain ⟨a,b⟩ := hs
      exact ⟨by linarith,by linarith,by nlinarith⟩
    exact hd.continuousAt.eventually e
  refine ⟨species4 ∘ r,alpha4 ∘ r,beta4 ∘ r,?_,by simp [hr],?_⟩
  · refine ⟨by norm_num [Function.comp,hr,alpha4],by norm_num [Function.comp,hr,beta4],
      ha,by norm_num,⟨?_,?_,hb⟩,?_⟩
    · apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> norm_num [Function.comp,species4,coord] <;> fun_prop (disch := positivity)
    · apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> norm_num [rates4]
    · filter_upwards [reg,inv,disc] with m h e d
      obtain ⟨p,q,_,g⟩ := net4_branch h.1 h.2.1 h.2.2
      rw [e] at p q g
      exact ⟨p,q,d,1,.inl rfl,by rw [one_mul]; exact g⟩
  · filter_upwards [reg] with m h
    exact (net4_branch h.1 h.2.1 h.2.2).2.2.1

end CatalysisHopfERK.FeliuKaihnsa
