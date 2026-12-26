module

public import FormalChemResearch.PhaseEqNRTL.Parameters
public import FormalChemResearch.PhaseEqNRTL.BinaryTK

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open FormalChem.Foundations.SeparationAndTangent

def binaryRegular (r t : ℝ) :=
  t * Real.log t + (1-t)*Real.log (1-t) + margulesEnergy r t (1-t)
def binarySlope (r t : ℝ) := Real.log t - Real.log (1-t) + r*(1-2*t)
def binaryHess (r t : ℝ) := 1/t+1/(1-t)-2*r

theorem dBinary (r : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (binaryRegular r) (binarySlope r t) t := by
  have a := hasDerivAt_id' t
  have b := a.const_sub 1
  have h := ((Real.hasDerivAt_mul_log ht.1.ne').add
    ((Real.hasDerivAt_mul_log (sub_pos.mpr ht.2).ne').comp t b)).add ((a.const_mul r).mul b)
  have e : binaryRegular r = fun u => u * Real.log u + (1-u)*Real.log (1-u) + r*u*(1-u) := by
    ext u; rw [binaryRegular,(margules_logCoefficients r u).1]
  rw [e]
  convert h using 1
  · rfl
  · unfold binarySlope; ring

theorem dBinarySlope (r : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (binarySlope r) (binaryHess r t) t := by
  have a := hasDerivAt_id' t
  have h := ((a.log ht.1.ne').sub ((a.const_sub 1).log (sub_pos.mpr ht.2).ne')).add
    (((a.const_mul 2).const_sub 1).const_mul r)
  convert h using 1
  · rfl
  · unfold binaryHess; ring

theorem binaryRegular_strict {r : ℝ} (hr : r ≤ 2) :
    StrictConvexOn ℝ (Ioo 0 1) (binaryRegular r) := by
  have h (t : ℝ) (ht : t ∈ Ioo 0 1) :
      0 ≤ binaryHess r t ∧ (binaryHess r t = 0 → t = 1/2) := by
    have a := ht.1
    have b := sub_pos.mpr ht.2
    have E : binaryHess r t = (2*t-1)^2/(t*(1-t))+2*(2-r) := by
      unfold binaryHess; field_simp; ring
    rw [E]
    have p := div_nonneg (sq_nonneg (2*t-1)) (mul_pos a b).le
    refine ⟨by linarith,fun e => ?_⟩
    have zero : (2*t-1)^2/(t*(1-t)) = 0 := by linarith
    have := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp zero).resolve_right (mul_pos a b).ne')
    linarith
  have mono := strict_derivative (convex_Ioo (0:ℝ) 1) (fun _ ht => dBinarySlope r ht)
    (fun t ht => (h t ht).1)
    (fun a ha b hb ea eb => ((h a ha).2 ea).trans ((h b hb).2 eb).symm)
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo ..)
    (fun _ ht => (dBinary r ht).continuousAt.continuousWithinAt)
  intro a ha b hb lt
  rw [(dBinary r (interior_subset ha)).deriv,(dBinary r (interior_subset hb)).deriv]
  exact mono (interior_subset ha) (interior_subset hb) lt

theorem regIsland_binary_edges :
    StrictConvexOn ℝ (Ioo 0 1) (binaryRegular island.ab) ∧
    StrictConvexOn ℝ (Ioo 0 1) (binaryRegular island.bc) ∧
    StrictConvexOn ℝ (Ioo 0 1) (binaryRegular island.ca) :=
  ⟨binaryRegular_strict (by norm_num [island]),binaryRegular_strict (by norm_num [island]),
    binaryRegular_strict (by norm_num [island])⟩

theorem binary_alpha_zero_strict_iff (t : ℝ) :
    StrictConvexOn ℝ (Ioo 0 1) (binaryRegular (2*t)) ↔ t ≤ 1 := by
  refine ⟨fun h => ?_, fun ht => binaryRegular_strict (by linarith)⟩
  have hd := h.convexOn.monotoneOn_deriv fun _ hu => (dBinary _ hu).differentiableAt
  have eq : Set.EqOn (deriv (binaryRegular (2*t))) (binarySlope (2*t)) (Ioo 0 1) :=
    fun _ hu => (dBinary _ hu).deriv
  have hm : MonotoneOn (binarySlope (2*t)) (Ioo 0 1) := by
    intro a ha b hb le; rw [← eq ha,← eq hb]; exact hd ha hb le
  have mid : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hh := hm.derivWithin_nonneg (x := (1/2:ℝ))
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds mid),(dBinarySlope _ mid).deriv] at hh
  norm_num [binaryHess] at hh
  linarith

abbrev criticalBinary := binaryRegular (3*Real.log 2)

private theorem minimum_right {u : ℝ} (hu : u ∈ Ico (1/2:ℝ) 1) :
    criticalBinary (2/3) ≤ criticalBinary u := by
  let r := 3*Real.log 2
  have inc : MonotoneOn (binaryHess r) (Ico (1/2:ℝ) 1) := by
    intro a ha b hb le
    have pa : 0 < a := by linarith [ha.1]
    have pb : 0 < b := by linarith
    have h (x : ℝ) (hx : 0 < x) (h' : x < 1) :
        binaryHess r x = 1/(x*(1-x))-2*r := by
      have := sub_pos.mpr h'; unfold binaryHess; field_simp; ring
    rw [h _ pa ha.2,h _ pb hb.2]
    exact sub_le_sub (one_div_le_one_div_of_le (mul_pos pb (sub_pos.mpr hb.2))
      (by nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ a+b-1 by linarith [ha.1])])) le_rfl
  have sub : Ico (1/2:ℝ) 1 ⊆ Ioo 0 1 := fun _ h => ⟨by linarith [h.1],h.2⟩
  have cv : ConvexOn ℝ (Ico (1/2:ℝ) 1) (binarySlope r) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico ..)
      (fun _ ht => (dBinarySlope r (sub ht)).continuousAt.continuousWithinAt)
    · exact fun x hx => (dBinarySlope r (sub (interior_subset hx))).differentiableAt.differentiableWithinAt
    intro x hx y hy le
    rw [(dBinarySlope r (sub (interior_subset hx))).deriv,
      (dBinarySlope r (sub (interior_subset hy))).deriv]
    exact inc (interior_subset hx) (interior_subset hy) le
  have a : binarySlope r (1/2) = 0 := by norm_num [binarySlope]
  have b : binarySlope r (2/3) = 0 := by norm_num [binarySlope,r,Real.log_div,Real.log_inv]; ring
  have l : (1/2:ℝ) ∈ Ico (1/2:ℝ) 1 := by constructor <;> norm_num
  have m : (2/3:ℝ) ∈ Ico (1/2:ℝ) 1 := by constructor <;> norm_num
  rcases le_total u (2/3) with h|h
  · have sub' : Icc (1/2:ℝ) (2/3) ⊆ Ioo 0 1 :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have anti : AntitoneOn (binaryRegular r) (Icc (1/2:ℝ) (2/3)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        (fun _ ht => (dBinary r (sub' ht)).continuousAt.continuousWithinAt)
        (fun _ ht => (dBinary r (sub' (interior_subset ht))).hasDerivWithinAt)
      intro t ht
      have mem : t ∈ Icc (1/2:ℝ) (2/3) := interior_subset ht
      have le := cv.2 l m (show 0 ≤ 4-6*t by linarith [mem.2])
        (show 0 ≤ 6*t-3 by linarith [mem.1]) (by ring)
      simp only [smul_eq_mul,a,b,mul_zero,add_zero] at le
      rwa [show (4-6*t)*(1/2)+(6*t-3)*(2/3) = t by ring] at le
    exact anti ⟨hu.1,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have dom : Ico (2/3:ℝ) 1 ⊆ Ico (1/2:ℝ) 1 := fun _ ht => ⟨by linarith [ht.1],ht.2⟩
    have mono : MonotoneOn (binaryRegular r) (Ico (2/3:ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico ..)
        (fun _ ht => (dBinary r (sub (dom ht))).continuousAt.continuousWithinAt)
        (fun _ ht => (dBinary r (sub (dom (interior_subset ht)))).hasDerivWithinAt)
      intro t ht
      have mem : t ∈ Ioo (2/3:ℝ) 1 := by simpa using ht
      have le := cv.slope_mono_adjacent l (dom ⟨mem.1.le,mem.2⟩)
        (by norm_num : (1/2:ℝ)<2/3) mem.1
      rw [a,b,sub_self,zero_div,sub_zero] at le
      simpa using (le_div_iff₀ (sub_pos.mpr mem.1)).mp le
    exact mono ⟨le_rfl,by norm_num⟩ ⟨h,hu.2⟩ h

theorem critical_min {u : ℝ} (hu : u ∈ Ioo 0 1) :
    criticalBinary (1/3) ≤ criticalBinary u := by
  have sym (x : ℝ) : criticalBinary (1-x) = criticalBinary x := by
    unfold criticalBinary binaryRegular
    rw [(margules_logCoefficients _ _).1,(margules_logCoefficients _ x).1,sub_sub_cancel]; ring
  rw [show (1/3:ℝ) = 1-2/3 by norm_num,sym]
  rcases le_total (1/2) u with h|h
  · exact minimum_right ⟨h,hu.2⟩
  · rw [← sym u]; exact minimum_right ⟨by linarith,by linarith [hu.1]⟩
