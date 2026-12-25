module

public import FormalChemResearch.PhaseEqNRTL.Companions

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

variable {u v' a b p q : ℝ}

/-- Entropy perspective, including the precise equality condition. -/
theorem perspective_log_convex (hu : 0 < u) (hv : 0 < v') (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) :
    let s := p*u + q*v'
    let t := p*a + q*b
    s*Real.log (s/t) ≤ p*(u*Real.log (u/a)) + q*(v'*Real.log (v'/b)) ∧
      (s*Real.log (s/t) = p*(u*Real.log (u/a)) + q*(v'*Real.log (v'/b)) ↔ u/a = v'/b) := by
  let s := p*u + q*v'
  let t := p*a + q*b
  have ht : 0 < t := add_pos (mul_pos hp ha) (mul_pos hq hb)
  have x : u/a ∈ Ici (0:ℝ) := (div_pos hu ha).le
  have y : v'/b ∈ Ici (0:ℝ) := (div_pos hv hb).le
  have l := div_pos (mul_pos hp ha) ht
  have r := div_pos (mul_pos hq hb) ht
  have e : p*a/t + q*b/t = 1 := by rw [← add_div]; exact div_self ht.ne'
  have avg : (p*a/t) • (u/a) + (q*b/t) • (v'/b) = s/t := by
    simp only [smul_eq_mul,s]; field_simp
  let F := fun z : ℝ => z*Real.log z
  have scale : (p*a/t) • F (u/a) + (q*b/t) • F (v'/b) =
      (p*(u*Real.log (u/a)) + q*(v'*Real.log (v'/b)))/t := by
    simp only [F,smul_eq_mul]; field_simp
  have lhs : F (s/t) = s*Real.log (s/t)/t := by unfold F; ring
  have h : StrictConvexOn ℝ (Ici 0) F := Real.strictConvexOn_mul_log
  have le := h.convexOn.2 x y l.le r.le e
  rw [avg,scale,lhs] at le
  refine ⟨(div_le_div_iff_of_pos_right ht).mp le,?_⟩
  constructor
  · intro eq
    by_contra ne
    have lt := h.2 x y ne l r e
    rw [avg,scale,lhs] at lt
    exact lt.ne (congrArg (· / t) eq)
  · intro eq
    apply (div_left_inj₀ ht.ne').mp
    change s*Real.log (s/t)/t = _
    rw [← lhs,← scale,← avg,eq,← add_smul,← add_smul,e,one_smul,one_smul]

theorem tkWilson_euler {A : Matrix (Fin n) (Fin n) ℝ} (hx : x ∈ posOrthant n)
    (hv : v ∈ posOrthant n) (hd : ∀ i, 0 < wilsonDenom A x i) :
    ∑ i, x i * tkWilsonChemPot A v x i = tkWilsonGmix A v x := by
  have avg : ∑ i, x i * (v i / meanVolume v x) = ∑ i, x i := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl _ => simp
    | inr _ =>
      have norm := Finset.sum_pos (s := Finset.univ) (fun i _ => hx i) Finset.univ_nonempty
      have vol := Finset.sum_pos (s := Finset.univ) (fun i _ => mul_pos (hx i) (hv i))
        Finset.univ_nonempty
      have ratio : meanVolume v x = (∑ i, x i * v i)/(∑ i, x i) := by
        simp [meanVolume,moleFraction,div_mul_eq_mul_div,Finset.sum_div]
      simp only [ratio,← mul_div_assoc,← Finset.sum_div]
      field_simp
  simp only [tkWilsonChemPot,mul_sub,mul_add,mul_one,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,avg,wilson_euler hd,tkWilsonGmix,add_sub_cancel_right]

theorem nrtl_binary_center (t : ℝ) :
    deriv (deriv (nrtlLine (nrtlSymTau 2 t) (nrtlSymG 2 1)
      ![1/2,1-1/2] ![1,-1])) 0 = 4*(1-t) := by
  rw [binary_curvature t _ (by constructor <;> norm_num)]
  ring

theorem binary_loss_of_convexity {t : ℝ} (ht : 1 < t) :
    ¬ ConvexOn ℝ (Ioo 0 1) (binaryRegular (2*t)) := by
  intro cv
  have mono := cv.monotoneOn_deriv fun _ h => (dBinary _ h).differentiableAt
  have mid : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have near : deriv (binaryRegular (2*t)) =ᶠ[𝓝 (1/2)] binarySlope (2*t) := by
    filter_upwards [isOpen_Ioo.mem_nhds mid] with u hu using (dBinary _ hu).deriv
  have h := mono.derivWithin_nonneg (x := (1/2:ℝ))
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds mid),near.deriv_eq,(dBinarySlope _ mid).deriv] at h
  norm_num [binaryHess] at h
  linarith
