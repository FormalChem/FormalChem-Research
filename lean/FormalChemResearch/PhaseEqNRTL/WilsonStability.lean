module

public import FormalChemResearch.PhaseEqNRTL.Wilson

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

variable {y : Amounts n} {A : Matrix (Fin n) (Fin n) ℝ}

theorem wilson_jensen_gap (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∃ j, 0 < A i j)
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) {r s : ℝ}
    (hr' : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    let w := r • x + s • y
    r * wilsonGmix A x + s * wilsonGmix A y - wilsonGmix A w =
      r * tpdFromChemPot (wilsonChemPot A) x w + s * tpdFromChemPot (wilsonChemPot A) y w := by
  have hw := convex_posOrthant n hx hy hr' hs he
  dsimp only
  rw [← wilson_euler (wilsonDenom_pos ha hr hx), ← wilson_euler (wilsonDenom_pos ha hr hy),
    ← wilson_euler (wilsonDenom_pos ha hr hw)]
  simp only [tpdFromChemPot, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  ring

theorem wilsonGmix_convexOn_posOrthant_of_nonneg (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∃ j, 0 < A i j) : ConvexOn ℝ (posOrthant n) (wilsonGmix A) := by
  refine ⟨convex_posOrthant n,?_⟩
  intro u hu w hw r s a b e
  have hm := convex_posOrthant n hu hw a b e
  exact sub_nonneg.mp ((wilson_jensen_gap ha hr hu hw a b e).symm ▸
    add_nonneg (mul_nonneg a (wilson_tpd_nonneg ha hr hu hm))
      (mul_nonneg b (wilson_tpd_nonneg ha hr hw hm)))

theorem wilsonGmix_convexOn_posOrthant (ha : ∀ i j, 0 < A i j) :
    ConvexOn ℝ (posOrthant n) (wilsonGmix A) :=
  wilsonGmix_convexOn_posOrthant_of_nonneg (fun i j => (ha i j).le) (fun i => ⟨i,ha i i⟩)

theorem wilsonGmix_eq_iff_ray (ha : ∀ i j, 0 < A i j)
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (e : r+s = 1) :
    wilsonGmix A (r • x + s • y) = r * wilsonGmix A x + s * wilsonGmix A y ↔
      ∃ c : ℝ, 0 < c ∧ y = c • x := by
  constructor
  · intro he
    have hn := fun i j => (ha i j).le
    have row : ∀ i, ∃ j, 0 < A i j := fun i => ⟨i,ha i i⟩
    have hm := convex_posOrthant n hx hy hr.le hs.le e
    have gap := wilson_jensen_gap hn row hx hy hr.le hs.le e
    dsimp only at gap
    rw [he,sub_self] at gap
    obtain ⟨g,h⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hr.le (wilson_tpd_nonneg hn row hx hm))
      (mul_nonneg hs.le (wilson_tpd_nonneg hn row hy hm))).mp gap.symm
    obtain ⟨a,pa,ea⟩ := wilson_ray ha hx hm ((mul_eq_zero.mp g).resolve_left hr.ne')
    obtain ⟨b,pb,eb⟩ := wilson_ray ha hy hm ((mul_eq_zero.mp h).resolve_left hs.ne')
    refine ⟨a/b,div_pos pa pb,?_⟩
    rw [div_eq_inv_mul, mul_smul, ← ea, eb, inv_smul_smul₀ pb.ne']
  · rintro ⟨c,hc,rfl⟩
    rw [smul_smul, ← add_smul, wilson_scale (add_pos hr (mul_pos hs hc)),wilson_scale hc]
    ring

theorem wilsonGmix_strictConvexOn_openSimplex (ha : ∀ i j, 0 < A i j) :
    StrictConvexOn ℝ (OpenSimplex n) (wilsonGmix A) := by
  refine ⟨convex_openSimplex n,?_⟩
  intro u hu w hw ne r s hr hs e
  apply lt_of_le_of_ne ((wilsonGmix_convexOn_posOrthant ha).2 hu.1 hw.1 hr.le hs.le e)
  intro eq
  obtain ⟨c,_,rfl⟩ := (wilsonGmix_eq_iff_ray ha hu.1 hw.1 hr hs e).mp eq
  have norm : ∑ i, (c • u) i = 1 := hw.2
  simp [← Finset.mul_sum,show ∑ i, u i = 1 from hu.2] at norm
  exact ne (by simp [norm])

theorem wilson_no_phase_split (ha : ∀ i j, 0 < A i j) {k : ℕ}
    {a : Amounts k} {p : Fin k → Amounts n} : ¬ IsPhaseSplit (wilsonGmix A) k a p x :=
  StrictConvexOn_no_phase_split (wilsonGmix_strictConvexOn_openSimplex ha)

theorem wilson_no_negative_tpd (ha : ∀ i j, 0 < A i j) (hx : x ∈ OpenSimplex n)
    (hy : y ∈ OpenSimplex n) : ¬ tpdFromChemPot (wilsonChemPot A) x y < 0 :=
  (wilson_tpd_nonneg (fun i j => (ha i j).le) (fun i => ⟨i,ha i i⟩) hx.1 hy.1).not_gt
