module

public import FormalChemResearch.PhaseEqNRTL.Stability

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics
variable {y z : Amounts n} {A : Matrix (Fin n) (Fin n) ℝ}

def wilsonDenom (A : Matrix (Fin n) (Fin n) ℝ) := columnMoment A.transpose
def fraction (A : Matrix (Fin n) (Fin n) ℝ) (z : Amounts n) (i : Fin n) :=
  z i / wilsonDenom A z i
def wilsonGmix (A : Matrix (Fin n) (Fin n) ℝ) (z : Amounts n) :=
  ∑ i, z i * Real.log (fraction A z i)
def wilsonChemPot (A : Matrix (Fin n) (Fin n) ℝ) (z : Amounts n) (i : Fin n) :=
  1 + Real.log (fraction A z i) - columnMoment A (fraction A z) i

theorem wilsonDenom_pos (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∃ j, 0 < A i j)
    (hx : x ∈ posOrthant n) (i : Fin n) : 0 < wilsonDenom A x i := by
  obtain ⟨j,hj⟩ := hr i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (ha i k) (hx k).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (hx j)⟩

theorem wilson_pair (A : Matrix (Fin n) (Fin n) ℝ) (x z : Amounts n) :
    ∑ i, x i * wilsonChemPot A z i =
      ∑ i, (x i * (1 + Real.log (fraction A z i)) - fraction A z i * wilsonDenom A x i) := by
  simp only [wilsonChemPot, wilsonDenom, columnMoment, Matrix.transpose_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem wilson_euler (hd : ∀ i, 0 < wilsonDenom A x i) :
    ∑ i, x i * wilsonChemPot A x i = wilsonGmix A x := by
  rw [wilson_pair]
  apply Finset.sum_congr rfl
  intro i _
  unfold fraction
  rw [div_mul_cancel₀ _ (hd i).ne']
  ring

theorem wilson_scale {c : ℝ} (hc : 0 < c) :
    wilsonGmix A (c • x) = c * wilsonGmix A x := by
  simp only [wilsonGmix, fraction, wilsonDenom, scale_moment, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc.ne', Finset.mul_sum, mul_assoc]

def ratioGap (u : ℝ) := u - 1 - Real.log u

theorem wilson_tpd_closed (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∃ j, 0 < A i j)
    (hx : x ∈ posOrthant n) (hz : z ∈ posOrthant n) :
    tpdFromChemPot (wilsonChemPot A) x z =
      ∑ i, x i * ratioGap (fraction A z i / fraction A x i) := by
  have dx := wilsonDenom_pos ha hr hx
  have dz := wilsonDenom_pos ha hr hz
  simp only [tpdFromChemPot,mul_sub,Finset.sum_sub_distrib]
  rw [wilson_euler dx, wilson_pair, wilsonGmix, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hxi := hx i
  have di := dx i
  unfold fraction
  rw [ratioGap, Real.log_div (div_pos (hz i) (dz i)).ne' (div_pos hxi di).ne']
  field_simp
  ring

private theorem wilson_gap (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∃ j, 0 < A i j)
    (hx : x ∈ posOrthant n) (hz : z ∈ posOrthant n) (i : Fin n) :
    0 ≤ x i * ratioGap (fraction A z i / fraction A x i) :=
  mul_nonneg (hx i).le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos
    (div_pos (div_pos (hz i) (wilsonDenom_pos ha hr hz i))
      (div_pos (hx i) (wilsonDenom_pos ha hr hx i)))))

theorem wilson_tpd_nonneg (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∃ j, 0 < A i j)
    (hx : x ∈ posOrthant n) (hz : z ∈ posOrthant n) :
    0 ≤ tpdFromChemPot (wilsonChemPot A) x z := by
  rw [wilson_tpd_closed ha hr hx hz]
  exact Finset.sum_nonneg fun i _ => wilson_gap ha hr hx hz i

theorem wilson_ray (ha : ∀ i j, 0 < A i j) (hx : x ∈ posOrthant n)
    (hz : z ∈ posOrthant n) (he : tpdFromChemPot (wilsonChemPot A) x z = 0) :
    ∃ c : ℝ, 0 < c ∧ z = c • x := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl _ => exact ⟨1,one_pos,funext fun i => isEmptyElim i⟩
  | inr _ =>
    have hn := fun i j => (ha i j).le
    have hr : ∀ i, ∃ j, 0 < A i j := fun i => ⟨i,ha i i⟩
    rw [wilson_tpd_closed hn hr hx hz] at he
    obtain ⟨k,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun j => z j / x j)
      Finset.univ_nonempty
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      wilson_gap hn hr hx hz i)).mp he k (Finset.mem_univ _)
    have dk := wilsonDenom_pos hn hr hx k
    have ek := wilsonDenom_pos hn hr hz k
    have pk : 0 < fraction A x k := div_pos (hx k) dk
    have qk : 0 < fraction A z k := div_pos (hz k) ek
    have eq : fraction A z k / fraction A x k = 1 := by
      by_contra h
      have gt := Real.log_lt_sub_one_of_pos (div_pos qk pk) h
      exact (mul_pos (hx k) (sub_pos.mpr gt)).ne' zero
    have cross := (div_eq_div_iff ek.ne' dk.ne').mp ((div_eq_one_iff_eq pk.ne').mp eq)
    let c := z k / x k
    have scale : c * wilsonDenom A x k = wilsonDenom A z k := by
      rw [show c = z k / x k from rfl,div_mul_eq_mul_div, div_eq_iff (hx k).ne']
      exact cross.trans (mul_comm _ _)
    have balance : ∑ i, A k i * (z i - c * x i) = 0 := by
      rw [← sub_eq_zero] at scale
      simp only [wilsonDenom,columnMoment,Matrix.transpose_apply,Finset.mul_sum,
        ← Finset.sum_sub_distrib] at scale
      simp only [mul_sub,mul_left_comm (A k _) c, Finset.sum_sub_distrib] at *
      linarith
    have le (j : Fin n) : c * x j ≤ z j := (le_div_iff₀ (hx j)).mp (hmin j (Finset.mem_univ _))
    refine ⟨c,div_pos (hz k) (hx k),funext fun j => ?_⟩
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (ha k i).le (sub_nonneg.mpr (le i)))).mp balance j (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (ha k j).ne')

theorem wilson_tpd_zero_iff (ha : ∀ i j, 0 < A i j) (hx : x ∈ OpenSimplex n)
    (hz : z ∈ OpenSimplex n) : tpdFromChemPot (wilsonChemPot A) x z = 0 ↔ x = z := by
  constructor
  · intro he
    obtain ⟨c,_,rfl⟩ := wilson_ray ha hx.1 hz.1 he
    have h : ∑ i, (c • x) i = 1 := hz.2
    simp [← Finset.mul_sum, show ∑ i, x i = 1 from hx.2] at h
    simp [h]
  · rintro rfl; simp [tpdFromChemPot]

theorem wilson_chemPot_injective (ha : ∀ i j, 0 < A i j) :
    InjOn (wilsonChemPot A) (OpenSimplex n) := by
  intro u hu w hw eq
  apply (wilson_tpd_zero_iff ha hu hw).mp
  simp [tpdFromChemPot,eq]

theorem wilson_no_common_tangent (ha : ∀ i j, 0 < A i j) :
    ¬ IsCommonTangentEquilibrium (wilsonChemPot A) x y :=
  fun h => h.distinct (wilson_chemPot_injective ha h.left h.right (funext h.contact))
