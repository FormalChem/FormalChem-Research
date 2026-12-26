module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Geometry

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

/-- Potential as a function of squared distance divided by its optimal edge value. -/
def scaled (x : ℝ) := (264/257 : ℝ)^2*x⁻¹^6 - 2*(264/257)*x⁻¹^3

theorem rescale (x : ℝ) : ljPair (s*x) = scaled x := by
  have h3 : s⁻¹^3 = 264/257 := by rw [inv_pow,s_cube]; norm_num
  have h6 : s⁻¹^6 = (264/257)^2 := by rw [show 6 = 3*2 by decide,pow_mul,h3]
  simp only [ljPair,mul_inv_rev,mul_pow,h6,h3,scaled]
  ring

def shortPoly (t : ℝ) :=
  (11088*t + 77088*t^2 + 143088*t^3 + 209088*t^4 + 139392*t^5 + 69696*t^6)/66049

theorem scaled_short {x : ℝ} (hp : 0 < x) (hx : x ≤ 7/5) :
    scaled 1 - 11088/66049*(x-1) + 14/5*(x-1)^2 ≤ scaled x := by
  have ht : 14/5 ≤ shortPoly x⁻¹ := by
    refine le_trans (b := shortPoly (7/5)⁻¹) (by norm_num [shortPoly]) ?_
    have hh := inv_anti₀ hp hx
    unfold shortPoly
    gcongr
  have he : scaled x = scaled 1 - 11088/66049*(x-1) + shortPoly x⁻¹*(x-1)^2 := by
    unfold scaled shortPoly
    field_simp
    ring
  linarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg (x-1))]

theorem scaled_long {x : ℝ} (hx : 8/5 ≤ x) :
    scaled 2 + 22176/66049*(x-2) - 41/100*(x-2)^2 ≤ scaled x := by
  have hp : 0 < x := by linarith
  let y := x-8/5
  have hy : 0 ≤ y := by unfold y; linarith
  let P := 41/100*y^6 + 29724108/8256125*y^5 + 104248557/8256125*y^4 +
    902011108/41280625*y^3 + 3776141148/206403125*y^2 + 114324624/20078125*y +
    4157991824/25800390625
  have hn : 0 ≤ P := by unfold P; positivity
  have he : scaled x = scaled 2 + 22176/66049*(x-2) - 41/100*(x-2)^2 +
      P*(x-2)^2/x^6 := by
    unfold scaled P y
    field_simp
    ring
  exact he.symm ▸ le_add_of_nonneg_right (by positivity)

theorem short_cost {x : ℝ} (hp : 0 < x) (hx : x ≤ 69/50) :
    s^2*ljPair s - 11088/66049*s*(x-s) + 14/5*(x-s)^2 ≤ s^2*ljPair x := by
  have hs : 0 < s := by linarith [s_bounds.1]
  have he := scaled_short (x := x/s) (by positivity)
    ((div_le_iff₀ hs).mpr (by linarith [s_bounds.1]))
  rw [← rescale, ← rescale, mul_one,mul_div_cancel₀ _ hs.ne'] at he
  field_simp at he
  linarith only [he]

theorem long_cost {x : ℝ} (hx : 8/5 ≤ x) :
    s^2*ljPair (2*s) + 22176/66049*s*(x-2*s) - 41/100*(x-2*s)^2 ≤ s^2*ljPair x := by
  have hs : 0 < s := by linarith [s_bounds.1]
  have he := scaled_long (x := x/s) ((le_div_iff₀ hs).mpr (by linarith [s_bounds.2]))
  rw [← rescale,← rescale,mul_comm s 2,mul_div_cancel₀ _ hs.ne'] at he
  field_simp at he
  linarith only [he]

variable {X : Config 6}

theorem summed_short (h : Region X) :
    12*s^2*ljPair s - 11088/66049*s*(∑ p ∈ sides, err X p) + 14/5*variance X ≤
      s^2 * ∑ p ∈ sides, ljPair (q X p) := by
  have hh := sum_le_sum (s := sides) (fun p hp => short_cost
    (show 0 < q X p from h.free _ _ (mem_filter.mp (mem_sdiff.mp hp).1).2.ne) (h.short p hp))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    show sides.card = 12 by decide] at hh
  norm_num only [Nat.cast_ofNat] at hh
  unfold variance err
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,show sides.card = 12 by decide,Nat.cast_ofNat]
  linarith only [hh]

theorem summed_long (h : Region X) :
    3*s^2*ljPair (2*s) + 22176/66049*s*((a X-2*s)+(b X-2*s)+(c X-2*s)) -
      41/100*axial X ≤ s^2*∑ p ∈ axes, ljPair (q X p) := by
  rw [sum_axes]
  unfold axial a b c
  linarith only [long_cost (h.long (0,1) (by decide)),long_cost (h.long (2,3) (by decide)),
    long_cost (h.long (4,5) (by decide))]

/-- The same quantitative support yields global rigidity and a local quadratic bound. -/
theorem support (h : Region X) :
    -3267/257 + variance X / 4 ≤ ljEnergy X := by
  obtain ⟨hg,ha⟩ := geometry h
  have hs : 0 < s := by linarith [s_bounds.1]
  have hn : 0 ≤ variance X := by unfold variance; positivity
  have ht : s*gapSum X ≤ 30/11*variance X := by
    linarith only [mul_le_mul_of_nonneg_left hg hs.le,mul_le_mul_of_nonneg_right s_bounds.2 hn]
  have hm : s^2 ≤ 1 := by nlinarith [s_bounds.2]
  rw [energy_split]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [summed_short h,summed_long h,congrArg (fun z => s*z) (gap_identity X),
    congrArg (fun z => s^2*z) exact_energy,ht,ha,hn,mul_le_mul_of_nonneg_right hm hn]

theorem shape_of_low (h : Region X) (he : ljEnergy X ≤ -3267/257) : Shape X := by
  have hn : 0 ≤ variance X := by unfold variance; positivity
  have hz : variance X = 0 := by linarith [support h]
  have hh := (geometry h).2
  unfold axial at hh
  rw [hz] at hh
  constructor
  · intro p hp
    have hs := (sum_eq_zero_iff_of_nonneg (s := sides) (f := fun p => err X p ^ 2)
      (fun _ _ => sq_nonneg _)).mp hz p hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro p hp
    have h1 := sq_nonneg (a X-2*s)
    have h2 := sq_nonneg (b X-2*s)
    have h3 := sq_nonneg (c X-2*s)
    have ha : (a X-2*s)^2 = 0 := by linarith
    have hb : (b X-2*s)^2 = 0 := by linarith
    have hc : (c X-2*s)^2 = 0 := by linarith
    simp only [axes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc)

end
end Pure3DLJ6
