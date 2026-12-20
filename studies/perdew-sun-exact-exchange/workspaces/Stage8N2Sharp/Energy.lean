import Stage8N2Sharp.Trials
import Stage8N2Sharp.SignedCoulomb

open PerdewSunSchurPSD MeasureTheory
noncomputable section
namespace Stage8N2Sharp

theorem signed_energy_of_bound {ρ f : Space → ℝ} (hD : HasCoulombEnergy ρ)
    (hf : Integrable f) (h : ∀ x, |f x| ≤ ρ x) : HasCoulombEnergy f := by
  have hc (x y : Space) : 0 ≤ coulombHalf x y := by unfold coulombHalf; positivity
  have hm := hf.aestronglyMeasurable
  unfold HasCoulombEnergy at *
  refine hD.mono' (((measurable_const.div (measurable_const.mul
    (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume).mul
        (hm.comp_fst.mul hm.comp_snd)) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (h _))) (hc _ _)

def plus (ρ a : Space → ℝ) (x : Space) := trial (ρ x) (a x)
def minus (ρ a : Space → ℝ) (x : Space) := trial (ρ x) (-a x)
def remn (ρ a : Space → ℝ) (x : Space) := fluct (ρ x) (a x)

theorem trial_data {ρ a : Space → ℝ} (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : ∫ x, ρ x = 2) (hI : Integrable fun x => ρ x^(4/3:ℝ))
    (ha : ∀ x, |a x| ≤ ρ x) (hai : Integrable a) (ham : ∫ x, a x = 0)
    (hs : Integrable fun x => a x^2/ρ x) (hsm : ∫ x, a x^2/ρ x = 2/3) :
    Integrable (fun x => plus ρ a x ^ (4/3:ℝ)) ∧ HasCoulombEnergy (plus ρ a) ∧
    ∀ C, LaneEmdenBound C → coulombPair (plus ρ a) (plus ρ a) ≤ C * ∫ x, plus ρ a x^(4/3:ℝ) := by
  have hp (x) : 0 ≤ plus ρ a x := trial_nonneg (hn x) _
  have hl (x) : |plus ρ a x| ≤ 3*ρ x := by rw [abs_of_nonneg (hp _)]; exact trial_le (ha x)
  have hpi : Integrable (plus ρ a) := by
    have hme : AEMeasurable (plus ρ a) volume := by
      unfold plus trial
      have := hi.aemeasurable
      have := hai.aemeasurable
      fun_prop
    exact (hi.const_mul 3).mono' hme.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hl x)
  have hpm := dominated_moment hI hn hpi hl
  simp_rw [fun x => abs_of_nonneg (hp x)] at hpm
  have hD := schur_hartree_of_moment _ hp hpi hpm
  exact ⟨hpm,hD,fun C hc => hc _ hp hpi (trial_mass _ _ ha hi hai hs hm ham hsm) hD hpm⟩

def kernel (f : Space → ℝ) (z : PairSpace) := coulombHalf z.1 z.2 * (f z.1*f z.2)

theorem hartree_identity (ρ : Space → ℝ) (g : Fin 3 → Space → ℝ)
    (ha : ∀ i x, |g i x| ≤ ρ x) (hz : ∀ x, ∑ i, remn ρ (g i) x = 0)
    (hd : HasCoulombEnergy ρ) (hg : ∀ i, HasCoulombEnergy (g i))
    (hh : ∀ i, HasCoulombEnergy (remn ρ (g i)))
    (hp : ∀ i, HasCoulombEnergy (plus ρ (g i))) (hm : ∀ i, HasCoulombEnergy (minus ρ (g i))) :
    ∑ i, (coulombPair (plus ρ (g i)) (plus ρ (g i)) + coulombPair (minus ρ (g i)) (minus ρ (g i))) =
    3/2 * coulombPair ρ ρ + 3/2 * ∑ i, coulombPair (g i) (g i) +
      9/8 * ∑ i, coulombPair (remn ρ (g i)) (remn ρ (g i)) := by
  have e (z : PairSpace) :
      ∑ i, (kernel (plus ρ (g i)) z + kernel (minus ρ (g i)) z) =
        3/2 * kernel ρ z + 3/2 * (∑ i, kernel (g i) z) +
        9/8 * (∑ i, kernel (remn ρ (g i)) z) :=
    products (a := fun i => g i z.1) (b := fun i => g i z.2) (coulombHalf z.1 z.2)
      (fun i => ha i _) (fun i => ha i _) (hz _) (hz _)
  have hi (i) : Integrable (fun z => kernel (plus ρ (g i)) z + kernel (minus ρ (g i)) z) :=
    (hp i).add (hm i)
  have he := congrArg (fun f : PairSpace → ℝ => ∫ z, f z) (funext e)
  unfold kernel at hi
  unfold HasCoulombEnergy at hd hg hh hp hm
  unfold kernel at he
  rw [integral_finsetSum _ (fun i _ => hi i),
    integral_add (f := fun z : PairSpace => 3/2*(coulombHalf z.1 z.2 * (ρ z.1 * ρ z.2)) + 3/2*∑ i, coulombHalf z.1 z.2 * (g i z.1 * g i z.2))
      ((hd.const_mul (3/2)).add ((integrable_finsetSum _ fun i _ => hg i).const_mul (3/2)))
      ((integrable_finsetSum _ fun i _ => hh i).const_mul (9/8))] at he
  rw [integral_add (hd.const_mul (3/2)) ((integrable_finsetSum _ fun i _ => hg i).const_mul (3/2)),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => hg i),integral_finsetSum _ (fun i _ => hh i)] at he
  simp_rw [fun i => integral_add (hp i) (hm i)] at he
  exact he
end Stage8N2Sharp
