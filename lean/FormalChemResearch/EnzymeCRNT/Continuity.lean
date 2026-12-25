module

public import FormalChemResearch.EnzymeCRNT.FastChain

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Triple
open Matrix Set Filter Topology
open scoped Fin.CommRing

variable {m r n : ℕ} [NeZero m] {σ : Assignment m r} (d : Triple σ)

theorem penalty_continuous : Continuous d.penalty := by
  have hx : Continuous d.fastX := d.xMap.continuous_of_finiteDimensional
  have hc : Continuous d.fastC := d.cMap.continuous_of_finiteDimensional
  unfold penalty
  fun_prop

theorem rate_continuous (M : ℝ) :
    Continuous (fun p : ℝ × Concentration m r => d.rate (d.choice M p.1) p.2) := by
  have hb (i) : Continuous (fun p : ℝ × Concentration m r =>
      (d.choice M p.1).db σ p.2 i) := by
    unfold KineticChoice.db
    cases h : σ i with
    | none =>
      simp only [choice,Option.elim]
      split <;> fun_prop
    | some a =>
      simp only [choice,Option.elim]
      split_ifs <;> fun_prop
  have hc (i) : Continuous (fun p : ℝ × Concentration m r =>
      (d.choice M p.1).dc p.2 i) := by
    simp only [KineticChoice.dc,choice]
    fun_prop
  have hr : Continuous (fun p : ℝ × Concentration m r =>
      d.slowRate (d.choice M p.1) p.2) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [slowRate] <;> first | exact (hb _).sub (hc _) | exact (hc _).sub (hb _)
  have hx : Continuous d.fastX := d.xMap.continuous_of_finiteDimensional
  have hC : Continuous d.fastC := d.cMap.continuous_of_finiteDimensional
  have hs : Continuous d.slow := d.slowMap.continuous_of_finiteDimensional
  have hpair : Continuous (fun p : Vec 5 × Vec 5 => pairing baseP p.1 p.2) := by
    simp only [pairing,Matrix.mulVec,dotProduct]
    fun_prop
  unfold rate
  apply Continuous.sub (hpair.comp ((hs.comp continuous_snd).prodMk hr))
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp (hx.comp continuous_snd)).mul ((hc _).sub (hb _))).add
    (((continuous_apply i).comp (hC.comp continuous_snd)).mul ((hb _).sub (hc _)))
