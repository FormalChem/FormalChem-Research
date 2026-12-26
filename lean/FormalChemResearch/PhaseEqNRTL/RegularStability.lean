module

public import FormalChemResearch.PhaseEqNRTL.Faces

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

theorem strict_derivative {f g : ℝ → ℝ} {D : Set ℝ} (conv : Convex ℝ D)
    (hd : ∀ t ∈ D, HasDerivAt f (g t) t)
    (pos : ∀ t ∈ D, 0 ≤ g t)
    (unique : ∀ a ∈ D, ∀ b ∈ D, g a = 0 → g b = 0 → a = b) : StrictMonoOn f D := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg conv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => pos t (interior_subset ht))
  intro a ha b hb lt
  apply lt_of_le_of_ne (mono ha hb lt.le)
  intro eq
  have inside : Ioo a b ⊆ D := Ioo_subset_Icc_self.trans (conv.ordConnected.out ha hb)
  have flat (s : ℝ) (hs : s ∈ Ioo a b) : g s = 0 := by
    have h : f =ᶠ[𝓝 s] fun _ => f b := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact le_antisymm (mono (inside ht) hb ht.2.le) (eq.ge.trans (mono ha (inside ht) ht.1.le))
    exact (hd s (inside hs)).unique ((hasDerivAt_const s (f b)).congr_of_eventuallyEq h)
  obtain ⟨u,au,ub⟩ := exists_between lt
  obtain ⟨v,uv,vb⟩ := exists_between ub
  have hu : u ∈ Ioo a b := ⟨au,ub⟩
  have hv : v ∈ Ioo a b := ⟨au.trans uv,vb⟩
  exact uv.ne (unique _ (inside hu) _ (inside hv) (flat u hu) (flat v hv))

variable {p : RegParams}

theorem regStrictConvex_of_faces_nonneg (hf : FaceNonneg p) :
    StrictConvexOn ℝ (OpenSimplex 3) (regSolGmix p) := by
  refine ⟨convex_openSimplex 3,?_⟩
  intro u hu w hw ne a b ha hb hab
  let d := w-u
  let z (t : ℝ) := u + t • d
  have hz (t : ℝ) (ht : t ∈ Icc 0 1) : z t ∈ OpenSimplex 3 := segment_mem hu hw ht
  have norm : ∑ i, d i = 0 := by
    simp [d,Finset.sum_sub_distrib,show ∑ i, w i = 1 from hw.2,show ∑ i, u i = 1 from hu.2]
  have nd : d ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨k,r,c,hr,hc,e⟩ := tangent_decompose norm nd
  let line := nrtlLine p.table unitWeights u d
  let q (t : ℝ) := regSecondDeriv p (z t) d
  have derivs (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (deriv line) (q t) t :=
    reg_directional p hu.2 norm (hz t ht).1
  have eq (t : ℝ) : q t = c^2 * regSecondDeriv p (z t) (faceRay k r) := by
    unfold q; rw [e,scale_curvature]
  have pos (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ q t := by
    rw [eq]
    exact mul_nonneg (sq_nonneg _) (face_equality p hf (hz t ht) k hr).1
  have zero (t : ℝ) (ht : t ∈ Icc 0 1) (h : q t = 0) (i : Fin 3) :
      |faceRay k r i| = 2*(u i + t*d i) := by
    rw [eq] at h
    exact ((face_equality p hf (hz t ht) k hr).2
      ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc))).2 i
  have mono : StrictMonoOn (deriv line) (Icc 0 1) := by
    apply strict_derivative (convex_Icc ..) derivs pos
    intro s hs t ht es et
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nd
    exact mul_right_cancel₀ (show d i ≠ 0 from hi)
      (show s*d i = t*d i by linarith [zero s hs es i,zero t ht et i])
  have cv : StrictConvexOn ℝ (Icc 0 1) line :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc ..)
      (fun t ht => (first_path (G := unitWeights) (τ := p.table) (fun _ _ => one_pos)
        hu.2 norm (hz t ht).1).continuousAt.continuousWithinAt) (mono.mono interior_subset)
  have h := cv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  simpa [line,nrtlLine,d,segment_identity,show 1-b=a by linarith] using h

theorem regNoPhaseSplit_of_faces_nonneg (hf : FaceNonneg p) {k : ℕ}
    {a : Amounts k} {y : Fin k → Triple} {z : Triple} :
    ¬ IsPhaseSplit (regSolGmix p) k a y z :=
  StrictConvexOn_no_phase_split (regStrictConvex_of_faces_nonneg hf)

theorem regNoCommonTangent_of_faces_nonneg (hf : FaceNonneg p) {x y : Triple} :
    ¬ IsCommonTangentEquilibrium (regSolChemPot p) x y := by
  intro h
  let m := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hm : m ∈ OpenSimplex 3 :=
    convex_openSimplex 3 h.left h.right (by norm_num) (by norm_num) (by ring)
  have lt : regSolGmix p m < 1/2*regSolGmix p x + 1/2*regSolGmix p y :=
    (regStrictConvex_of_faces_nonneg hf).2 h.left h.right h.distinct
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by ring)
  have le := h.support m hm
  simp only [tpdFromChemPot,mul_sub,Finset.sum_sub_distrib,regSol_euler p hm.1] at le
  rw [← regSol_euler p h.left.1, ← regSol_euler p h.right.1, ← sub_pos] at lt
  have e : ∑ i, m i * regSolChemPot p x i =
      1/2 * ∑ i, x i * regSolChemPot p x i + 1/2 * ∑ i, y i * regSolChemPot p y i := by
    simp only [m,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.contact,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  linarith

theorem regSym_strictConvex {r : ℝ} (hr : r ≤ 2) :
    StrictConvexOn ℝ (OpenSimplex 3) (regSolGmix (.sym r)) := by
  apply regStrictConvex_of_faces_nonneg
  intro k t ht
  have b : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg (t-1/2)]
  have a := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  fin_cases k <;> norm_num [regFaceValues,faceRay,interaction,RegParams.sym] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr b)]
