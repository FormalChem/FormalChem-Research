import Transfers

namespace RefinedBMV.Phase7H.Newton

open Finset
noncomputable section
set_option maxHeartbeats 2000000

def Donor.Spacing (q : Donor) (xs ys : List ℝ) : Prop :=
  if q.start = 0 then
    (∃ a d : ℝ, 0 < d ∧ Regular xs a d 6) ∧
    (q.leftY ≠ q.l → ∃ b e : ℝ, 0 < e ∧ Regular ys b e (q.l+1))
  else
    ∃ pre tail : List ℝ, ∃ a d : ℝ, xs = pre ++ tail ∧ q.start = pre.length ∧
      0 < d ∧ Regular tail a d (q.k-q.start+1)

def Donor.inside (q : Donor) (xs ys : List ℝ) :=
  q.k + 1 < xs.length ∧ q.leftY < ys.length ∧ q.rightY < ys.length ∧ q.l < ys.length

def Donor.ld (q : Donor) := if q.start = 0 then q.d else q.d-1
def Donor.rd (q : Donor) := if q.start = 0 then q.d else q.d+1

def basis2 (xs ys : List ℝ) (t u : ℝ) (k j : ℕ) := basis xs k t * basis ys j u

theorem donor_bound (q : Donor) (hq : donor q = true)
    (xs ys : List ℝ) (hr : q.Spacing xs ys) (M : ℝ) {t u : ℝ} (ht : 0 ≤ t) :
    (basis2 xs ys t u q.k q.l * M^q.d)^2 ≤
    2 * (basis2 xs ys t u (q.k-1) q.leftY * M^q.ld) *
      (basis2 xs ys t u (q.k+1) q.rightY * M^q.rd) := by
  simp only [donor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hq
  apply exponent_bound
  · unfold basis2
    by_cases hz : q.start = 0
    · simp only [hz, ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h
      simp only [Donor.Spacing, hz, ite_true] at hr
      obtain ⟨⟨a,d,hd,hx⟩,hy⟩ := hr
      obtain ⟨⟨hk,he⟩,_⟩ := h
      rw [hk]
      rcases he with ⟨hl,hr⟩ | ⟨⟨⟨hl,_⟩,hm⟩,hn⟩
      · rw [hl, hr]
        exact fixed_y_bound hx hd _ _
      · obtain ⟨b,e,he,hy'⟩ := hy (by omega)
        have h2 : q.l+1 = q.rightY+2 := by omega
        rw [h2] at hy'
        rw [hm,h2,← hn]
        exact initial_bound hx hd he (by omega) hy' t u
    · simp only [hz, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp only [Donor.Spacing, hz, ite_false] at hr
      obtain ⟨pre,tail,a,d,he,hp,hd,hs⟩ := hr
      obtain ⟨⟨⟨⟨hk,_⟩,hl⟩,hr'⟩,_⟩ := h
      let k := q.k-q.start-1
      rw [show q.k-q.start+1 = k+2 by unfold k; omega] at hs
      have hb := suffix_bound pre tail hs hd ht
      rw [show pre.length+(k+1) = q.k by unfold k; omega,
          show pre.length+k = q.k-1 by unfold k; omega,
          show pre.length+(k+2) = q.k+1 by unfold k; omega, ← he] at hb
      rw [hl, hr', mul_pow]
      convert mul_le_mul_of_nonneg_right hb (sq_nonneg (basis ys q.l u)) using 1
      ring
  · unfold Donor.ld Donor.rd
    split
    · omega
    next hz =>
      simp only [hz, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      omega

def delta (a b : ℕ) (v : ℝ) (i j : ℕ) := if i = a ∧ j = b then v else 0

def Donor.charge (q : Donor) (M s v w : ℝ) (i j : ℕ) :=
  delta (q.k-1) q.leftY (q.a * M^q.ld * q.left.eval s v w) i j +
  delta (q.k+1) q.rightY (q.b * M^q.rd * q.right.eval s v w) i j -
  delta q.k q.l (q.c * M^q.d * q.center.eval s v w) i j

def weighted (xs ys : List ℝ) (t u : ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range xs.length, ∑ j ∈ range ys.length, F i j * basis2 xs ys t u i j

theorem weighted_delta (xs ys : List ℝ) (t u : ℝ) {i j : ℕ} (hi : i < xs.length)
    (hj : j < ys.length) (v : ℝ) :
    weighted xs ys t u (delta i j v) = v * basis2 xs ys t u i j := by
  simp [weighted, delta, ite_and, ite_mul, hi, hj]

theorem weighted_charge (q : Donor) (hq : donor q = true) (xs ys : List ℝ)
    (hr : q.Spacing xs ys) (hi : q.inside xs ys)
    {M t u s v w : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ weighted xs ys t u (q.charge M s v w) := by
  have hp (i j e : ℕ) : 0 ≤ basis2 xs ys t u i j * M^e :=
    mul_nonneg (mul_nonneg (basis_nonneg _ _ ht) (basis_nonneg _ _ hu)) (pow_nonneg hM _)
  have h := donor_sound q hq _ _ _ s v w (hp _ _ _) (hp _ _ _)
    (donor_bound q hq xs ys hr M ht) hs hv hw
  obtain ⟨hk,hl,hr',hj⟩ := hi
  have eq (F G H : ℕ → ℕ → ℝ) :
      weighted xs ys t u (fun i j => F i j + G i j - H i j) =
      weighted xs ys t u F + weighted xs ys t u G - weighted xs ys t u H := by
    simp only [weighted, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib]
  unfold Donor.charge
  rw [eq, weighted_delta _ _ _ _ (show q.k-1 < xs.length by omega) hl,
      weighted_delta _ _ _ _ hk hr', weighted_delta _ _ _ _ (show q.k < xs.length by omega) hj]
  linarith only [h]

def residual (xs ys : List ℝ) (l : List Atom) (qs : List Donor) (M s v w : ℝ) (i j : ℕ) :=
  pivot xs ys l i j - (qs.map (fun q => q.charge M s v w i j)).sum

theorem series_of_residuals (xs ys : List ℝ) (l : List Atom) (qs : List Donor)
    (h : Covered xs ys l)
    (hq : ∀ q ∈ qs, donor q = true ∧ q.Spacing xs ys ∧ q.inside xs ys)
    {M t u s v w : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hp : ∀ i < xs.length, ∀ j < ys.length, 0 ≤ residual xs ys l qs M s v w i j) :
    0 ≤ series l t u := by
  have hn (ps : List Donor) (he : ∀ q ∈ ps, q ∈ qs) :
      0 ≤ weighted xs ys t u (fun i j => (ps.map (fun q => q.charge M s v w i j)).sum) := by
    induction ps with
    | nil => simp [weighted]
    | cons p ps ih =>
      obtain ⟨h1,h2,h3⟩ := hq p (he _ (by simp))
      have hh := add_nonneg (weighted_charge p h1 xs ys h2 h3 hM ht hu hs hv hw)
        (ih (fun q hm => he q (List.mem_cons_of_mem _ hm)))
      simpa only [weighted, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] using hh
  have hr : 0 ≤ weighted xs ys t u (residual xs ys l qs M s v w) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (hp i (mem_range.mp hi) j (mem_range.mp hj))
        (mul_nonneg (basis_nonneg _ _ ht) (basis_nonneg _ _ hu))
  rw [two_axes xs ys l h t u]
  simpa only [weighted, residual, basis2, sub_mul, sum_sub_distrib, mul_assoc, sub_add_cancel]
    using add_nonneg hr (hn qs (fun _ e => e))

end
end RefinedBMV.Phase7H.Newton
