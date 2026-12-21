import Stage8Universal.D512.Analytic.QuinticForm

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein Profile
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

def evalPiece (p : PieceData) (t : ℝ) :=
  realPoly p (t*U) 1 / ((denom p:ℝ)*V)

theorem segment_eq {l : ℕ} {s : Piece} (hs : l < s.right) (t : ℝ) :
    evalPiece (segment l s) t = Profile.segment l s t := by
  let x := (t - node l)/(node s.right - node l)
  have hu : (0:ℝ) < U := by norm_num [U]
  have h : (l:ℝ) < s.right := by exact_mod_cast hs
  have hx : x = (t*U-l)/(s.right-(l:ℝ)) := by
    unfold x node
    rw [← sub_div]
    field_simp
  have hy : 1-x = (s.right-t*U)/(s.right-(l:ℝ)) := by
    rw [hx]
    field_simp
    ring
  change _ = quintic s x
  rw [quintic,hy,hx]
  unfold evalPiece realPoly P denom segment
  push_cast
  simp only [mul_one,div_pow]
  field_simp

theorem compare_le {p s : PieceData} (hp : bounded p = true) (hs : bounded s = true)
    (hc : compare p s = true) {t : ℝ}
    (ha : (max p.l s.l:ℕ) ≤ t*U) (hb : t*U ≤ (min p.r s.r:ℕ))
    (hlt : max p.l s.l < min p.r s.r) :
    evalPiece p t ≤ evalPiece s t := by
  let l := max p.l s.l
  let r := min p.r s.r
  have h₁ : (l:ℤ) ≤ 2^53 := by unfold l; rw [Nat.cast_max]; exact max_le_iff.mpr ⟨(range53 hp).1,(range53 hs).1⟩
  have h₂ : (r:ℤ) ≤ 2^53 := by
    exact le_trans (by exact_mod_cast min_le_left p.r s.r) (range53 hp).2
  let f (x : ℝ) := (1-x)*l+x*r
  have hm : Represents 1 0 ((l:ℤ)+r*X) (2^113) (fun x _ => f x) := by
    have h := horiz l r
    simpa only [f,Int.cast_natCast] using h.relax (B := 2^113) (by
      rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ l),abs_of_nonneg (by positivity : (0:ℤ) ≤ r)]
      omega)
  have hd := oneX.relax (B := 2^82) (by decide +kernel)
  have hh := ((polynomial hs hm hd).scale (denom p)).sub ((polynomial hp hm hd).scale (denom s))
  have bound : |denom p| * 2^797 + |denom s| * 2^797 < 2^2047 := by
    have := (denom_bounds hp).2
    have := (denom_bounds hs).2
    omega
  let x := (t*U-l)/((r:ℝ)-l)
  have hr : (l:ℝ) < r := by exact_mod_cast hlt
  have hx : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) (by linarith),
      (div_le_one (by linarith : (0:ℝ) < (r:ℝ)-l)).mpr (by change t*U ≤ r at hb; linarith)⟩
  have he : f x = t*U := by unfold f x; field_simp; ring
  simp only [compare,ite_eq_right (not_le.mpr hlt)] at hc
  have hz := six hh bound hc hx
  rw [he] at hz
  have hdp : (0:ℝ) < denom p := by exact_mod_cast (denom_bounds hp).1
  have hds : (0:ℝ) < denom s := by exact_mod_cast (denom_bounds hs).1
  have hv : (0:ℝ) < V := by norm_num [V]
  rw [evalPiece,evalPiece,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination (V:ℝ)*hz

theorem under_le {p : PieceData} {ps : List Piece} {l m d : ℕ} {t M : ℝ}
    (hp : bounded p = true) (hc : under p l ps = true)
    (hs : allBounded l ps = true) (ho : ordered T m d l ps = true)
    (h₀ : node l ≤ t) (h₁ : (p.l:ℝ) ≤ t*U) (h₂ : t*U ≤ p.r)
    (h₃ : l < p.r) :
    evalPiece p t ≤ H M l ps t := by
  induction ps generalizing l with
  | nil =>
    simp only [ordered,beq_iff_eq] at ho
    exact ((controls hp).2.1.not_gt (ho ▸ h₃)).elim
  | cons s ps ih =>
    simp only [under,allBounded,ordered,Bool.and_eq_true,decide_eq_true_eq] at hc hs ho
    have hu : (0:ℝ) < U := by norm_num [U]
    have loc (ht : t ≤ node s.right) (hl : p.l < s.right) :
        evalPiece p t ≤ Profile.segment l s t := by
      rw [← segment_eq ho.1.1]
      refine compare_le hp hs.1 hc.1 ?_ ?_ ?_
      · rw [Nat.cast_max]
        exact max_le h₁ ((div_le_iff₀ hu).mp h₀)
      · rw [Nat.cast_min]
        exact le_min h₂ ((le_div_iff₀ hu).mp ht)
      · change max p.l l < min p.r s.right
        exact max_lt (lt_min (controls hp).1 hl) (lt_min h₃ ho.1.1)
    by_cases ht : t < node s.right
    · rw [H,ite_eq_left ht]
      exact loc ht.le (by exact_mod_cast h₁.trans_lt ((lt_div_iff₀ hu).mp ht))
    by_cases he : t = node s.right
    · by_cases h : p.l < s.right
      · rw [he,knot]
        exact le_max_of_le_left (he ▸ loc he.le h)
      · have hr := lt_of_le_of_lt (le_of_not_gt h) (controls hp).1
        have u := ih hc.2 hs.2 ho.2 he.ge hr
        rw [he,knot]
        exact le_max_of_le_right (he ▸ u)
    · have ht' : node s.right < t := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm he)
      rw [H,ite_eq_right ht,ite_eq_right he]
      exact ih hc.2 hs.2 ho.2 ht'.le
        (by exact_mod_cast ((div_lt_iff₀ hu).mp ht').trans_le h₂)

end Stage8Universal.D512.Candidate
