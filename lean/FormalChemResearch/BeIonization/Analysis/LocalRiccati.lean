module

public import FormalChemResearch.BeIonization.Reduction.Radial
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace BeIonization.RadialRiccati

open BeIonization.Bernstein

noncomputable section

local notation "E" => evalPolyReal

private theorem cons_eval (b : ℚ) (p : List ℚ) (x : ℝ) :
    E (b :: p) x = (b : ℝ) + x * E p x := rfl

private def weighted (p : List ℚ) (n : ℕ) : List ℚ :=
  (p.zipIdx n).map (fun (a, k) => ((k + 1 : ℕ) : ℚ) * a)

private theorem shift_weight (p : List ℚ) (n : ℕ) (x : ℝ) :
    E (weighted p (n + 1)) x = E p x + E (weighted p n) x := by
  induction p generalizing n with
  | nil => simp [weighted, evalPolyReal, horner]
  | cons b p ih =>
    change E ((((n + 1 + 1 : ℕ) : ℚ) * b) :: weighted p (n + 1 + 1)) x =
      E (b :: p) x + E ((((n + 1 : ℕ) : ℚ) * b) :: weighted p (n + 1)) x
    simp only [cons_eval, ih, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Nat.cast_add, Nat.cast_one]
    ring

private theorem derivative_cons (b : ℚ) (p : List ℚ) (x : ℝ) :
    E (polyDerivative (b :: p)) x = E p x + x * E (polyDerivative p) x := by
  cases p with
  | nil => simp [polyDerivative, evalPolyReal, horner]
  | cons c p =>
    change E (((1 : ℕ) : ℚ) * c :: weighted p 1) x =
      E (c :: p) x + x * E (weighted p 0) x
    rw [cons_eval, cons_eval, shift_weight p 0]
    push_cast
    ring

theorem hasDerivAt_eval (p : List ℚ) (x : ℝ) :
    HasDerivAt (evalPolyReal p) (evalPolyReal (polyDerivative p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons b p ih =>
    rw [derivative_cons]
    have hd := ((hasDerivAt_id' x).mul ih).const_add (b : ℝ)
    rw [one_mul] at hd
    exact hd

def cutPoly (cs : List ℚ) : List ℚ :=
  cs.foldr (fun c p => mulPoly [-c, 1] p) [1]

def Q (s : RiccatiCert) : ℝ → ℝ := evalPolyReal (cutPoly s.cuts)

def slope (l h : Knot) : ℚ := (h.2 - l.2) / (h.1 - l.1)

def affine (l h : Knot) (x : ℝ) : ℝ := (l.2 : ℝ) + (slope l h : ℝ) * (x - l.1)

def segmentY (s : RiccatiCert) (l h : Knot) (x : ℝ) : ℝ :=
  ((s.ell : ℝ) + 1) / x + E (polyDerivative (cutPoly s.cuts)) x / Q s x + affine l h x

def radialA (x : ℝ) : ℝ := x ^ 2 + 1 / 2

def W (s : RiccatiCert) (x : ℝ) : ℝ :=
  -2 / (x * radialA x) - s.tau / radialA x - x ^ 2 / (2 * radialA x ^ 2) +
  (s.ell : ℝ) * (s.ell + 1) / (2 * x ^ 2)

private theorem cut_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    E (cutPoly (c :: cs)) x = (x - c) * E (cutPoly cs) x := by
  rw [show cutPoly (c :: cs) = mulPoly [-c, 1] (cutPoly cs) from rfl, eval_mul]
  simp [evalPolyReal, horner, sub_eq_add_neg, add_comm]

theorem Q_ne_iff (s : RiccatiCert) (x : ℝ) :
    Q s x ≠ 0 ↔ ∀ c ∈ s.cuts, x ≠ (c : ℝ) := by
  unfold Q
  induction s.cuts with
  | nil => simp [cutPoly, evalPolyReal, horner]
  | cons c cs ih => rw [cut_cons]; simp [sub_ne_zero, ih]

theorem logDerivative (cs : List ℚ) (x : ℝ) (hx : E (cutPoly cs) x ≠ 0) :
    E (polyDerivative (cutPoly cs)) x / E (cutPoly cs) x =
      (cs.map (fun c : ℚ => 1 / (x - (c : ℝ)))).sum := by
  induction cs with
  | nil => simp [cutPoly, polyDerivative, evalPolyReal, horner]
  | cons c cs ih =>
    rw [cut_cons] at hx
    obtain ⟨hc, hq⟩ := mul_ne_zero_iff.mp hx
    have hd := ((hasDerivAt_id' x).sub_const (c : ℝ)).mul (hasDerivAt_eval (cutPoly cs) x)
    rw [List.map_cons, List.sum_cons, ← ih hq]
    have he := hasDerivAt_eval (cutPoly (c :: cs)) x
    rw [show evalPolyReal (cutPoly (c :: cs)) = fun t => (t - c) * E (cutPoly cs) t from
      funext (cut_cons c cs)] at he
    rw [he.unique hd, cut_cons]
    field_simp

def segmentD (s : RiccatiCert) (l h : Knot) (x : ℝ) : ℝ :=
  let q := cutPoly s.cuts;
  -((s.ell : ℝ) + 1) / x ^ 2 +
    (E (polyDerivative (polyDerivative q)) x * Q s x -
      E (polyDerivative q) x * E (polyDerivative q) x) / Q s x ^ 2 + slope l h

theorem segment_deriv (s : RiccatiCert) (l h : Knot) (x : ℝ)
    (hx : x ≠ 0) (hq : Q s x ≠ 0) :
    HasDerivAt (segmentY s l h) (segmentD s l h x) x := by
  have hr := (hasDerivAt_const x ((s.ell : ℝ) + 1)).div (hasDerivAt_id' x) hx
  have hu := (hasDerivAt_eval (polyDerivative (cutPoly s.cuts)) x).div
    (hasDerivAt_eval (cutPoly s.cuts) x) hq
  have hz := (((hasDerivAt_id' x).sub_const (l.1 : ℝ)).const_mul
    (slope l h : ℝ)).const_add (l.2 : ℝ)
  have hd := (hr.add hu).add hz
  simp only [zero_mul, zero_sub, mul_one] at hd
  exact hd

private theorem residual (s : RiccatiCert) (l h : Knot) (x : ℝ) :
    E (riccatiSegmentPoly s l h) x =
    let a := radialA x
    let q := Q s x
    let u := E (polyDerivative (cutPoly s.cuts)) x
    let v := E (polyDerivative (polyDerivative (cutPoly s.cuts))) x
    let z := affine l h x
    (-4 * a - 2 * s.tau * x * a - x ^ 3) * q ^ 2 - a ^ 2 * q *
      (2 * (s.ell + 1) * (u + z * q) +
        x * (v + 2 * z * u + ((slope l h : ℝ) + z ^ 2) * q)) := by
  have hz : E [l.2 - slope l h * l.1, slope l h] x = affine l h x := by
    simp [evalPolyReal, horner, affine]
    ring
  have ha : E [1 / 2, 0, 1] x = radialA x := by
    norm_num [evalPolyReal, horner, radialA]
    ring
  unfold riccatiSegmentPoly
  unfold slope at hz
  simp only [scale, eval_addPoly, eval_mul, eval_scale, cutPoly, slope, hz, ha,
    show ∀ p, E (0 :: p) x = x * E p x from fun p => by rw [cons_eval]; simp]
  simp only [cons_eval, show E [] x = 0 from rfl, Q, cutPoly]
  push_cast
  ring

theorem segment_identity (s : RiccatiCert) (l h : Knot) (x : ℝ)
    (hx : x ≠ 0) (hq : Q s x ≠ 0) :
    x * radialA x ^ 2 * Q s x ^ 2 *
      (2 * W s x - deriv (segmentY s l h) x - segmentY s l h x ^ 2) =
        evalPolyReal (riccatiSegmentPoly s l h) x := by
  have ha : 0 < radialA x := by unfold radialA; positivity
  rw [(segment_deriv s l h x hx hq).deriv, residual]
  unfold W segmentD segmentY
  dsimp only
  field_simp
  ring

private theorem neighbors {l h : Knot} (ks : List Knot)
    (ho : (ks.map Prod.fst).IsChain (· < ·)) (hp : (l, h) ∈ ks.zip ks.tail) :
    l.1 < h.1 ∧ l ∈ ks ∧ ∀ k ∈ ks, k.1 ≤ l.1 ∨ h.1 ≤ k.1 := by
  induction ks with
  | nil => simp at hp
  | cons a ks ih =>
    cases ks with
    | nil => simp at hp
    | cons b ks =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hp
      rw [List.map_cons] at ho
      have hb := ho.rel_cons (List.mem_map_of_mem (f := Prod.fst) (List.mem_cons_self ..))
      rcases hp with ⟨rfl, rfl⟩ | hp
      · refine ⟨hb, List.mem_cons_self .., ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl le_rfl
        right
        rcases List.mem_cons.mp hk with rfl | hk
        · exact le_rfl
        have ht := ho.tail
        rw [List.map_cons] at ht
        exact (ht.rel_cons (List.mem_map_of_mem (f := Prod.fst) hk)).le
      · obtain ⟨hlt, hl, hgap⟩ := ih ho.tail hp
        refine ⟨hlt, List.mem_cons_of_mem _ hl, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (ho.rel_cons (List.mem_map_of_mem (f := Prod.fst) hl)).le
        exact hgap k hk

variable {s : RiccatiCert} {l h : Knot}

theorem bounds (hs : RiccatiCertValid s)
    (hp : (l, h) ∈ s.knots.zip s.knots.tail) : 0 ≤ l.1 ∧ l.1 < h.1 := by
  have ho := hs.1.2.2.1
  obtain ⟨hlt, hl, _⟩ := neighbors s.knots ho hp
  refine ⟨?_, hlt⟩
  have hh := hs.1.2.2.2.1
  cases he : s.knots with
  | nil => simp [he] at hl
  | cons a ks =>
    simp [he] at hh
    rw [he, List.map_cons, hh] at ho
    rw [he, hh] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact le_rfl
    exact (ho.rel_cons (List.mem_map_of_mem (f := Prod.fst) hl)).le

theorem interior_regular (hs : RiccatiCertValid s)
    (hp : (l, h) ∈ s.knots.zip s.knots.tail) {x : ℝ}
    (hl : (l.1 : ℝ) < x) (hh : x < (h.1 : ℝ)) : 0 < x ∧ Q s x ≠ 0 := by
  refine ⟨lt_of_le_of_lt (by exact_mod_cast (bounds hs hp).1) hl, (Q_ne_iff s x).mpr ?_⟩
  intro c hc
  have hk := (hs.1.2.2.2.2.1 c hc).2.2
  rcases (neighbors s.knots hs.1.2.2.1 hp).2.2 _ hk with ha | hb
  · exact ne_of_gt (lt_of_le_of_lt (by exact_mod_cast (show c ≤ l.1 from ha)) hl)
  · exact ne_of_lt (lt_of_lt_of_le hh (by exact_mod_cast (show h.1 ≤ c from hb)))

theorem closed_segment_regular (hs : RiccatiCertValid s)
    (hp : (l, h) ∈ s.knots.zip s.knots.tail) :
    (∀ x : ℝ, (l.1 : ℝ) ≤ x → x ≤ (h.1 : ℝ) → Q s x ≠ 0) ↔
      l.1 ∉ s.cuts ∧ h.1 ∉ s.cuts := by
  have hle : (l.1 : ℝ) ≤ h.1 := by exact_mod_cast (bounds hs hp).2.le
  constructor
  · intro hf
    exact ⟨fun hc => (Q_ne_iff ..).mp (hf _ le_rfl hle) _ hc rfl,
      fun hc => (Q_ne_iff ..).mp (hf _ hle le_rfl) _ hc rfl⟩
  · rintro ⟨ha, hb⟩ x hl hh
    rcases hl.eq_or_lt with rfl | hl
    · exact (Q_ne_iff ..).mpr fun c hc he => ha ((Rat.cast_injective he).symm ▸ hc)
    rcases hh.eq_or_lt with rfl | hh
    · exact (Q_ne_iff ..).mpr fun c hc he => hb ((Rat.cast_injective he).symm ▸ hc)
    exact (interior_regular hs hp hl hh).2

theorem segment_supersolution (hs : RiccatiCertValid s)
    (hp : (l, h) ∈ s.knots.zip s.knots.tail) {x : ℝ}
    (hl : (l.1 : ℝ) ≤ x) (hh : x ≤ (h.1 : ℝ)) (hx : 0 < x) (hq : Q s x ≠ 0) :
    HasDerivAt (segmentY s l h) (deriv (segmentY s l h) x) x ∧
    deriv (segmentY s l h) x + segmentY s l h x ^ 2 ≤ 2 * W s x := by
  have hd := segment_deriv s l h x hx.ne' hq
  refine ⟨hd.deriv.symm ▸ hd, ?_⟩
  have hr := hs.2.1 (l, h) hp x hl hh
  rw [← segment_identity s l h x hx.ne' hq] at hr
  have ha : 0 < radialA x := by unfold radialA; positivity
  have hm := nonneg_of_mul_nonneg_right hr (by positivity)
  exact (le_sub_iff_add_le'.mp (sub_nonneg.mp hm))

theorem affine_right (hlt : l.1 < h.1) : affine l h h.1 = (h.2 : ℝ) := by
  have hn : (h.1 : ℝ) - l.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  unfold affine slope
  push_cast
  rw [div_mul_cancel₀ _ hn]
  ring

end
end BeIonization.RadialRiccati
