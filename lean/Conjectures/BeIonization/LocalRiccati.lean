import Conjectures.BeIonization.RadialRiccati

namespace BeIonization.RadialRiccati

open Bernstein
noncomputable section

private abbrev Knot := ℚ × ℚ
local notation "E" => evalPolyReal

private theorem cons_eval (b : ℚ) (p : List ℚ) (x : ℝ) :
    E (b :: p) x = (b : ℝ) + x * E p x := rfl

private def weighted (p : List ℚ) (n : ℕ) :=
  (p.zipIdx n).map (fun (a,k) => ((k+1 : ℕ) : ℚ)*a)

private theorem shift_weight (p : List ℚ) (n : ℕ) (x : ℝ) :
    E (weighted p (n+1)) x = E p x + E (weighted p n) x := by
  induction p generalizing n with
  | nil => simp [weighted, evalPolyReal, horner]
  | cons b p ih =>
    change E ((((n+1+1 : ℕ) : ℚ)*b) :: weighted p (n+1+1)) x =
      E (b :: p) x + E ((((n+1 : ℕ) : ℚ)*b) :: weighted p (n+1)) x
    simp only [cons_eval, ih, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Nat.cast_add, Nat.cast_one]
    ring

private theorem derivative_cons (b : ℚ) (p : List ℚ) (x : ℝ) :
    E (polyDerivative (b :: p)) x = E p x + x * E (polyDerivative p) x := by
  cases p with
  | nil => simp [polyDerivative, evalPolyReal, horner]
  | cons c p =>
    change E (((1 : ℕ) : ℚ)*c :: weighted p 1) x =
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

def cutPoly (cs : List ℚ) :=
  cs.foldr (fun c p => mulPoly [-c,1] p) [1]

def Q (s : RiccatiCert) := evalPolyReal (cutPoly s.cuts)

def slope (l h : Knot) := (h.2-l.2)/(h.1-l.1)

def affine (l h : Knot) (x : ℝ) := (l.2 : ℝ) + (slope l h : ℝ) * (x-l.1)

def segmentY (s : RiccatiCert) (l h : Knot) (x : ℝ) :=
  ((s.ell : ℝ)+1)/x + E (polyDerivative (cutPoly s.cuts)) x / Q s x + affine l h x

def radialA (x : ℝ) := x^2 + 1/2

def W (s : RiccatiCert) (x : ℝ) :=
  -2/(x * radialA x) - s.tau / radialA x - x^2/(2 * radialA x ^ 2) +
  (s.ell : ℝ)*(s.ell+1)/(2*x^2)

private theorem cut_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    E (cutPoly (c::cs)) x = (x-c) * E (cutPoly cs) x := by
  rw [show cutPoly (c::cs) = mulPoly [-c,1] (cutPoly cs) from rfl, eval_mul]
  simp [evalPolyReal, horner, sub_eq_add_neg, add_comm]

theorem Q_ne_iff (s : RiccatiCert) (x : ℝ) :
    Q s x ≠ 0 ↔ ∀ c ∈ s.cuts, x ≠ (c : ℝ) := by
  unfold Q
  induction s.cuts with
  | nil => simp [cutPoly, evalPolyReal, horner]
  | cons c cs ih => rw [cut_cons]; simp [sub_ne_zero, ih]

private theorem logDerivative (cs : List ℚ) (x : ℝ) (hx : E (cutPoly cs) x ≠ 0) :
    E (polyDerivative (cutPoly cs)) x / E (cutPoly cs) x =
      (cs.map (fun c : ℚ => 1/(x-(c : ℝ)))).sum := by
  induction cs with
  | nil => simp [cutPoly, polyDerivative, evalPolyReal, horner]
  | cons c cs ih =>
    rw [cut_cons] at hx
    obtain ⟨hc,hq⟩ := mul_ne_zero_iff.mp hx
    have hd := ((hasDerivAt_id' x).sub_const (c : ℝ)).mul (hasDerivAt_eval (cutPoly cs) x)
    rw [List.map_cons, List.sum_cons, ← ih hq]
    have he := hasDerivAt_eval (cutPoly (c::cs)) x
    rw [show evalPolyReal (cutPoly (c::cs)) = fun t => (t-c) * E (cutPoly cs) t from
      funext (cut_cons c cs)] at he
    rw [he.unique hd, cut_cons]
    field_simp

private def segmentD (s : RiccatiCert) (l h : Knot) (x : ℝ) :=
  let q := cutPoly s.cuts;
  -((s.ell : ℝ)+1)/x^2 +
    (E (polyDerivative (polyDerivative q)) x * Q s x -
      E (polyDerivative q) x * E (polyDerivative q) x) / Q s x ^ 2 + slope l h

private theorem segment_deriv (s : RiccatiCert) (l h : Knot) (x : ℝ)
    (hx : x ≠ 0) (hq : Q s x ≠ 0) :
    HasDerivAt (segmentY s l h) (segmentD s l h x) x := by
  have hr := (hasDerivAt_const x ((s.ell : ℝ)+1)).div (hasDerivAt_id' x) hx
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
    (-4*a-2*s.tau*x*a-x^3)*q^2 - a^2*q*
      (2*(s.ell+1)*(u+z*q)+x*(v+2*z*u+((slope l h : ℝ)+z^2)*q)) := by
  have hz : E [l.2-slope l h*l.1,slope l h] x = affine l h x := by
    simp [evalPolyReal, horner, affine]
    ring
  have ha : E [1/2,0,1] x = radialA x := by
    norm_num [evalPolyReal, horner, radialA]
    ring
  unfold riccatiSegmentPoly
  unfold slope at hz
  simp only [scale, eval_addPoly, eval_mul, eval_scale, cutPoly, slope, hz, ha,
    show ∀ p, E (0::p) x = x * E p x from fun p => by rw [cons_eval]; simp]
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
    (ho : (ks.map Prod.fst).IsChain (· < ·)) (hp : (l,h) ∈ ks.zip ks.tail) :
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
      rcases hp with ⟨rfl,rfl⟩ | hp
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
      · obtain ⟨hlt,hl,hgap⟩ := ih ho.tail hp
        refine ⟨hlt, List.mem_cons_of_mem _ hl, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (ho.rel_cons (List.mem_map_of_mem (f := Prod.fst) hl)).le
        exact hgap k hk

variable {s : RiccatiCert} {l h : Knot}

private theorem bounds (hs : RiccatiCertValid s)
    (hp : (l,h) ∈ s.knots.zip s.knots.tail) : 0 ≤ l.1 ∧ l.1 < h.1 := by
  have ho := hs.1.2.2.1
  obtain ⟨hlt,hl,_⟩ := neighbors s.knots ho hp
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
    (hp : (l,h) ∈ s.knots.zip s.knots.tail) {x : ℝ}
    (hl : (l.1 : ℝ) < x) (hh : x < (h.1 : ℝ)) : 0 < x ∧ Q s x ≠ 0 := by
  refine ⟨lt_of_le_of_lt (by exact_mod_cast (bounds hs hp).1) hl, (Q_ne_iff s x).mpr ?_⟩
  intro c hc
  have hk := (hs.1.2.2.2.2.1 c hc).2.2
  rcases (neighbors s.knots hs.1.2.2.1 hp).2.2 _ hk with ha | hb
  · exact ne_of_gt (lt_of_le_of_lt (by exact_mod_cast (show c ≤ l.1 from ha)) hl)
  · exact ne_of_lt (lt_of_lt_of_le hh (by exact_mod_cast (show h.1 ≤ c from hb)))

/-- Closed segments are free of zeros exactly when neither endpoint is a cut. -/
theorem closed_segment_regular (hs : RiccatiCertValid s)
    (hp : (l,h) ∈ s.knots.zip s.knots.tail) :
    (∀ x : ℝ, (l.1 : ℝ) ≤ x → x ≤ (h.1 : ℝ) → Q s x ≠ 0) ↔
      l.1 ∉ s.cuts ∧ h.1 ∉ s.cuts := by
  have hle : (l.1 : ℝ) ≤ h.1 := by exact_mod_cast (bounds hs hp).2.le
  constructor
  · intro hf
    exact ⟨fun hc => (Q_ne_iff ..).mp (hf _ le_rfl hle) _ hc rfl,
      fun hc => (Q_ne_iff ..).mp (hf _ hle le_rfl) _ hc rfl⟩
  · rintro ⟨ha,hb⟩ x hl hh
    rcases hl.eq_or_lt with rfl | hl
    · exact (Q_ne_iff ..).mpr fun c hc he => ha ((Rat.cast_injective he).symm ▸ hc)
    rcases hh.eq_or_lt with rfl | hh
    · exact (Q_ne_iff ..).mpr fun c hc he => hb ((Rat.cast_injective he).symm ▸ hc)
    exact (interior_regular hs hp hl hh).2

theorem segment_supersolution (hs : RiccatiCertValid s)
    (hp : (l,h) ∈ s.knots.zip s.knots.tail) {x : ℝ}
    (hl : (l.1 : ℝ) ≤ x) (hh : x ≤ (h.1 : ℝ)) (hx : 0 < x) (hq : Q s x ≠ 0) :
    HasDerivAt (segmentY s l h) (deriv (segmentY s l h) x) x ∧
    deriv (segmentY s l h) x + segmentY s l h x ^ 2 ≤ 2 * W s x := by
  have hd := segment_deriv s l h x hx.ne' hq
  refine ⟨hd.deriv.symm ▸ hd, ?_⟩
  have hr := hs.2.1 (l,h) hp x hl hh
  rw [← segment_identity s l h x hx.ne' hq] at hr
  have ha : 0 < radialA x := by unfold radialA; positivity
  have hm := nonneg_of_mul_nonneg_right hr (by positivity)
  exact (le_sub_iff_add_le'.mp (sub_nonneg.mp hm))

private theorem affine_right (hlt : l.1 < h.1) :
    affine l h h.1 = (h.2 : ℝ) := by
  have hn : (h.1 : ℝ) - l.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  unfold affine slope
  push_cast
  rw [div_mul_cancel₀ _ hn]
  ring

open Filter Topology

theorem ordinary_junction (hs : RiccatiCertValid s) {m : Knot}
    (hp : (l,m) ∈ s.knots.zip s.knots.tail)
    (hq : Q s m.1 ≠ 0) :
    Tendsto (segmentY s l m) (𝓝[<] (m.1 : ℝ)) (𝓝 (segmentY s m h m.1)) ∧
    Tendsto (segmentY s m h) (𝓝[>] (m.1 : ℝ)) (𝓝 (segmentY s m h m.1)) := by
  obtain ⟨ha,hb⟩ := bounds hs hp
  have hn : (m.1 : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_lt hb).ne'
  have he : segmentY s l m m.1 = segmentY s m h m.1 := by
    unfold segmentY
    rw [affine_right hb]
    simp [affine]
  refine ⟨?_, (segment_deriv s m h _ hn hq).continuousAt.continuousWithinAt⟩
  rw [← he]
  exact (segment_deriv s l m _ hn hq).continuousAt.continuousWithinAt

theorem tail_junction (hs : RiccatiCertValid s)
    (hp : (l,s.knots.getLastD (0,0)) ∈ s.knots.zip s.knots.tail) :
    let x := (endRadius s : ℝ)
    Q s x ≠ 0 ∧ Tendsto (segmentY s l (s.knots.getLastD (0,0))) (𝓝[<] x)
      (𝓝 ((s.tailAlpha : ℝ)/x)) ∧
    Tendsto (fun t : ℝ => (s.tailAlpha : ℝ)/t) (𝓝[>] x) (𝓝 ((s.tailAlpha : ℝ)/x)) := by
  obtain ⟨ha,hb⟩ := bounds hs hp
  have hn : (endRadius s : ℝ) ≠ 0 := by
    unfold endRadius
    exact_mod_cast (ha.trans_lt hb).ne'
  have hq : Q s (endRadius s) ≠ 0 :=
    (Q_ne_iff ..).mpr fun c hc => by exact_mod_cast (hs.1.2.2.2.2.1 c hc).2.1.ne'
  refine ⟨hq, ?_, (continuousAt_const.div continuousAt_id hn).continuousWithinAt⟩
  have he : segmentY s l (s.knots.getLastD (0,0)) (endRadius s) =
      (s.tailAlpha : ℝ) / endRadius s := by
    unfold segmentY Q
    rw [logDerivative _ _ hq,
      show affine l (s.knots.getLastD (0,0)) (endRadius s) = _ from affine_right hb,
      hs.1.2.2.2.2.2]
    push_cast
    simp only [List.map_map, Function.comp_def, Rat.cast_div, Rat.cast_one, Rat.cast_sub]
    ring
  rw [← he]
  exact (segment_deriv s _ _ _ hn hq).continuousAt.continuousWithinAt

private def others (cs : List ℚ) (c : ℚ) (x : ℝ) :=
  (cs.map (fun d : ℚ => if d = c then 0 else 1/(x-d))).sum

private theorem others_cont (cs : List ℚ) (c : ℚ) :
    ContinuousAt (others cs c) (c : ℝ) := by
  induction cs with
  | nil => exact continuousAt_const
  | cons d ds ih =>
    change ContinuousAt (fun x : ℝ => (if d = c then 0 else 1/(x-d)) + others ds c x) _
    suffices ht : ContinuousAt (fun x : ℝ => if d = c then 0 else 1/(x-d)) (c : ℝ) from ht.add ih
    by_cases he : d = c
    · simp only [ite_eq_left he]; exact continuousAt_const
    · simp only [ite_eq_right he]
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm he) : (c : ℝ) ≠ d))

private theorem split_pole (cs : List ℚ) (c : ℚ) (x : ℝ)
    (hn : cs.Nodup) (hc : c ∈ cs) :
    (cs.map (fun d : ℚ => 1/(x-d))).sum = 1/(x-c) + others cs c x := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    by_cases he : d = c
    · subst d
      have hm : ds.map (fun d : ℚ => if d = c then (0 : ℝ) else 1/(x-d)) =
          ds.map (fun d : ℚ => 1/(x-d)) := by
        apply List.map_congr_left
        intro d h
        exact ite_eq_right (by rintro rfl; contradiction)
      simp only [others, List.map_cons, List.sum_cons, hm, ite_true, zero_add]
    · have ht' := ih ht ((List.mem_cons.mp hc).resolve_left (Ne.symm he))
      unfold others at *
      simp only [List.map_cons, List.sum_cons, ite_eq_right he, ht']
      ring

private theorem cut_limit (hs : RiccatiCertValid s) {c : ℚ} (hc : c ∈ s.cuts)
    (hp : (l,h) ∈ s.knots.zip s.knots.tail)
    (hz : affine l h c = (cutValue s c : ℝ)) (F : Filter ℝ)
    (hf : F ≤ 𝓝 (c : ℝ)) (hi : Set.Ioo (l.1 : ℝ) (h.1 : ℝ) ∈ F) :
    Tendsto (fun x => segmentY s l h x - 1/(x-c)) F (𝓝 0) := by
  have hn : (c : ℝ) ≠ 0 := by exact_mod_cast (hs.1.2.2.2.2.1 c hc).1.ne'
  let g := fun x : ℝ => ((s.ell : ℝ)+1)/x + others s.cuts c x + affine l h x
  have hg : ContinuousAt g (c : ℝ) :=
    ((continuousAt_const.div continuousAt_id hn).add (others_cont _ _)).add
      (by unfold affine; fun_prop)
  have he : g c = 0 := by
    dsimp only [g]
    rw [hz]
    unfold cutValue others
    push_cast
    simp only [List.map_map, Function.comp_def, apply_ite Rat.cast, Rat.cast_zero,
      Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    ring
  have ht := hg.tendsto.mono_left hf
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hi] with x hx
  have hq := (interior_regular hs hp hx.1 hx.2).2
  have hd : s.cuts.Nodup := (List.isChain_iff_pairwise.mp hs.1.2.1).nodup
  dsimp only [g, segmentY, Q]
  rw [logDerivative _ _ hq, split_pole _ _ _ hd hc]
  ring

/-- The pole itself is excluded. Both regular parts extend to zero. -/
theorem cut_junction (hs : RiccatiCertValid s) {c : ℚ} (hc : c ∈ s.cuts)
    (hl : (l,(c,cutValue s c)) ∈ s.knots.zip s.knots.tail)
    (hr : ((c,cutValue s c),h) ∈ s.knots.zip s.knots.tail) :
    Q s c = 0 ∧
    Tendsto (fun x => segmentY s l (c,cutValue s c) x - 1/(x-c)) (𝓝[<] (c : ℝ)) (𝓝 0) ∧
    Tendsto (fun x => segmentY s (c,cutValue s c) h x - 1/(x-c)) (𝓝[>] (c : ℝ)) (𝓝 0) := by
  refine ⟨by by_contra hq; exact (Q_ne_iff ..).mp hq c hc rfl, ?_, ?_⟩
  · exact cut_limit hs hc hl (affine_right (bounds hs hl).2) _ nhdsWithin_le_nhds
      (Ioo_mem_nhdsLT (by exact_mod_cast (bounds hs hl).2))
  · exact cut_limit hs hc hr (by simp [affine]) _ nhdsWithin_le_nhds
      (Ioo_mem_nhdsGT (by exact_mod_cast (bounds hs hr).2))

end
end BeIonization.RadialRiccati
