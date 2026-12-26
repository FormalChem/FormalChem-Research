module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import FormalChemResearch.PhaseEqNRTL.RegularStability

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

def facePolynomial (a b c t : ℝ) := (2-a)*t + (2-b)*(1-t) + c*t*(1-t)

def regFaceDiscriminant (a b c : ℝ) : Prop :=
  a ≤ 2 ∧ b ≤ 2 ∧ (c = 0 → a < 2 ∨ b < 2) ∧
    (c < 0 → (b-a+c)/(2*c) ∈ Ioo (0:ℝ) 1 → (b-a+c)^2 < 4*(-c)*(2-b))

theorem regQuadFace_discriminant_iff (a b c : ℝ) :
    (0 ≤ facePolynomial a b c 0 ∧ 0 ≤ facePolynomial a b c 1 ∧
      ∀ t ∈ Ioo (0:ℝ) 1, 0 < facePolynomial a b c t) ↔ regFaceDiscriminant a b c := by
  have sq (u : ℝ) : 4*(-c)*facePolynomial a b c u =
      (2*c*u-(b-a+c))^2 + 4*(-c)*(2-b) - (b-a+c)^2 := by unfold facePolynomial; ring
  have left : facePolynomial a b c 0 = 2-b := by simp [facePolynomial]
  have right : facePolynomial a b c 1 = 2-a := by simp [facePolynomial]
  rw [left,right,sub_nonneg,sub_nonneg]
  constructor
  · rintro ⟨hb,ha,pos⟩
    refine ⟨ha,hb,?_,?_⟩
    · intro e
      have h := pos (1/2) (by constructor <;> norm_num)
      unfold facePolynomial at h
      by_contra! nh
      rw [e] at h
      linarith
    · intro hc hm
      have h := mul_pos (show 0 < 4*(-c) by linarith) (pos _ hm)
      rw [sq,mul_div_cancel₀ _ (by linarith : 2*c ≠ 0)] at h
      linarith
  · rintro ⟨ha,hb,lin,disc⟩
    refine ⟨hb,ha,?_⟩
    intro t ht
    have u := sub_pos.mpr ht.2
    have pa := mul_nonneg (sub_nonneg.mpr ha) ht.1.le
    have pb := mul_nonneg (sub_nonneg.mpr hb) u.le
    rcases lt_trichotomy c 0 with hc|hc|hc
    · by_cases m : (b-a+c)/(2*c) ∈ Ioo (0:ℝ) 1
      · apply pos_of_mul_pos_right _ (by linarith : 0 ≤ 4*(-c))
        rw [sq]
        linarith [disc hc m,sq_nonneg (2*c*t-(b-a+c))]
      simp only [mem_Ioo,not_and_or,not_lt] at m
      rcases m with l|r
      · have hl := (div_le_iff_of_neg (by linarith : 2*c < 0)).mp l
        unfold facePolynomial
        nlinarith [mul_nonneg (show 0 ≤ b-a+c by linarith) ht.1.le,
          mul_neg_of_neg_of_pos hc (sq_pos_of_pos ht.1)]
      · have hr := (le_div_iff_of_neg (by linarith : 2*c < 0)).mp r
        unfold facePolynomial
        nlinarith [mul_nonneg (show 0 ≤ a-b+c by linarith) u.le,
          mul_neg_of_neg_of_pos hc (sq_pos_of_pos u)]
    · unfold facePolynomial
      rcases lin hc with l|r
      · rw [hc]; linarith [mul_pos (sub_pos.mpr l) ht.1]
      · rw [hc]; linarith [mul_pos (sub_pos.mpr r) u]
    · exact add_pos_of_nonneg_of_pos (add_nonneg pa pb) (mul_pos (mul_pos hc ht.1) u)

theorem regGlobal_posDef_discriminant_iff (p : RegParams) :
    (∀ z ∈ OpenSimplex 3, ∀ w : Triple, ∑ i, w i = 0 → w ≠ 0 →
      0 < regSecondDeriv p z w) ↔
    regFaceDiscriminant p.ab p.ca p.bc ∧ regFaceDiscriminant p.ab p.bc p.ca ∧
      regFaceDiscriminant p.bc p.ca p.ab := by
  have f (t : ℝ) : regFaceValues p t 0 = facePolynomial p.ab p.ca p.bc t ∧
      regFaceValues p t 1 = facePolynomial p.ab p.bc p.ca t ∧
      regFaceValues p t 2 = facePolynomial p.bc p.ca p.ab t := by
    norm_num [regFaceValues,faceRay,interaction,facePolynomial]
    constructor <;> try constructor
    all_goals ring
  rw [regGlobal_posDef_iff]
  simp only [← regQuadFace_discriminant_iff,← (f _).1,← (f _).2.1,← (f _).2.2]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨⟨(e 0).1,(e 0).2,h 0⟩,⟨(e 1).1,(e 1).2,h 1⟩,⟨(e 2).1,(e 2).2,h 2⟩⟩
  · rintro ⟨a,b,c⟩
    constructor <;> intro k <;> fin_cases k
    · exact a.2.2
    · exact b.2.2
    · exact c.2.2
    · exact ⟨a.1,a.2.1⟩
    · exact ⟨b.1,b.2.1⟩
    · exact ⟨c.1,c.2.1⟩

def axisStiffness (a b s : ℝ) := (1/s + 1/(1-s)) + (b/2-2*a)
def quadratic (b s : ℝ) := s*(2-b*s)/4
def quartic (a b s : ℝ) := s/12 - (1-b*s)^2 / (8*axisStiffness a b s)

theorem regIso_tcp_iff (a b s : ℝ) (hs : s ∈ Ioo 0 1) :
    quadratic b s = 0 ∧ quartic a b s = 0 ↔
    b = 2/s ∧ a = 1/(4*s) + 1/(2*(1-s)) := by
  have l := hs.1
  have r := sub_pos.mpr hs.2
  have e : quadratic b s = 0 ↔ b = 2/s := by
    rw [quadratic,div_eq_zero_iff,mul_eq_zero,sub_eq_zero,eq_div_iff l.ne']
    simp [l.ne',eq_comm]
  rw [e]
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    unfold quartic at h
    rw [div_mul_cancel₀ _ l.ne'] at h
    have nz : axisStiffness a (2/s) s ≠ 0 := by
      intro eq; rw [eq] at h; norm_num at h; linarith
    have eq := (eq_div_iff (mul_ne_zero (by norm_num) nz)).mp (sub_eq_zero.mp h)
    unfold axisStiffness at eq
    field_simp at eq ⊢
    linarith
  · rintro ⟨rfl,rfl⟩
    refine ⟨rfl,?_⟩
    have h : axisStiffness (1/(4*s)+1/(2*(1-s))) (2/s) s = 3/(2*s) := by
      unfold axisStiffness; field_simp; ring
    rw [quartic,h]; field_simp; ring

theorem regIso_tcp_axis_curvature (a b s : ℝ) (hs : s ∈ Ioo 0 1)
    (h : quadratic b s = 0 ∧ quartic a b s = 0) :
    axisStiffness a b s = 3/(2*s) ∧ 0 < axisStiffness a b s := by
  obtain ⟨rfl,rfl⟩ := (regIso_tcp_iff a b s hs).mp h
  have l := hs.1
  have r := sub_pos.mpr hs.2
  suffices e : axisStiffness (1/(4*s)+1/(2*(1-s))) (2/s) s = 3/(2*s) by
    rw [e]; exact ⟨rfl,by positivity⟩
  unfold axisStiffness; field_simp; ring

theorem regIso_tcp_symmetric_iff (r s : ℝ) (hs : s ∈ Ioo 0 1) :
    quadratic r s = 0 ∧ quartic r r s = 0 ↔ s = 7/9 ∧ r = 18/7 := by
  rw [regIso_tcp_iff r r s hs]
  constructor
  · rintro ⟨e,f⟩
    rw [e] at f
    field_simp [hs.1.ne',(sub_pos.mpr hs.2).ne'] at f
    have h : s = 7/9 := by linarith
    exact ⟨h,by rw [e,h]; norm_num⟩
  · rintro ⟨rfl,rfl⟩; norm_num

theorem regTilted_parameter_interval : (18:ℝ)/7 < 11/4 ∧ (11:ℝ)/4 < 4*Real.log 2 :=
  ⟨by norm_num,by linarith [Real.log_two_gt_d9]⟩
