module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Common.Part2

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Filter Set MeasureTheory LJKernelIV LJMod36AtomicCert LJMod36Spectral LJEwaldConstants
open LJA2ThetaPoisson hiding bGeom bGeom_pos
open scoped Topology ComplexConjugate

namespace LJBoxCerts

/-! The real part permits pairing opposite frequencies *after* taking the
finite linear combination. No symmetry of the interval endpoints is needed. -/


theorem checkHalfCellOnce_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellOnce B steps m errRat r degree = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (errRat:ℝ) * (s-m)^2 < JR_ref a b s ∧ (errRat:ℝ) * (s-m)^2 < JH_ref a b s := by
  simp only [checkHalfCellOnce, Bool.and_eq_true, admissible, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,hb⟩,⟨hp',hb'⟩⟩,hr⟩,hh⟩ := hc
  have hpos (t : ℝ) (ht : r.Mem t) : 0 < t :=
    pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem ht) hp) cScale_pos.le
  have v (t : ℝ) (ht : r.Mem t) := evalSlackJetBox_mem h steps degree ht hp hb
  have c := evalSlackJetBox_mem h steps 0 (mid_mem r) hp' hb'
  exact ⟨checkSide_sound hr hz.1 c.1.1 (fun t ht => (v t ht).1)
      (fun t ht => ⟨(JR_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JR_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne,
    checkSide_sound hh hz.2 c.2.1 (fun t ht => (v t ht).2)
      (fun t ht => ⟨(JH_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JH_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne⟩

/-- A far interval can straddle a turning point of the lower estimate.
In that case use the same direct and mean-value bounds on its two halves.
The dyadic midpoint belongs to both halves. -/
def checkHalfCellBox (B : CollapsedCoeffsBox) (steps m : ℕ) (errRat : ℚ) (r : RI)
    (degree : ℕ := 6) : Bool :=
  let check := fun x => checkHalfCellOnce B steps m errRat x degree
  admissible r && (check r || (!nodeInside m r &&
    check ⟨r.lo, midpointInt r⟩ && check ⟨midpointInt r, r.hi⟩))

theorem checkHalfCellBox_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps m errRat r degree = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (errRat:ℝ) * (s-m)^2 < JR_ref a b s ∧ (errRat:ℝ) * (s-m)^2 < JH_ref a b s := by
  simp only [checkHalfCellBox, Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with hc | ⟨⟨_,hl⟩,hu⟩
  · exact checkHalfCellOnce_sound h hc hz hs hne
  · rcases le_total ((scale:ℝ)*s) (midpointInt r : ℝ) with hs' | hs'
    · exact checkHalfCellOnce_sound h hl hz ⟨hs.1,hs'⟩ hne
    · exact checkHalfCellOnce_sound h hu hz ⟨hs',hs.2⟩ hne

theorem half_cell_strict {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps m errRat r degree = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) (he : tail_curv_err (min (m:ℝ) s) ≤ errRat) :
    tail_curv_err (min (m:ℝ) s) * (s-m)^2 < JR_ref a b s ∧
    tail_curv_err (min (m:ℝ) s) * (s-m)^2 < JH_ref a b s := by
  obtain ⟨hr,hd⟩ := checkHalfCellBox_sound h hc hz hs hne
  have hle := mul_le_mul_of_nonneg_right he (sq_nonneg (s-m))
  exact ⟨hle.trans_lt hr, hle.trans_lt hd⟩

theorem finite_zero_jet (H : OperatorData) (i : Fin 10) :
    ZeroJet (JR_ref H.a1_fin H.a2_fin) (finiteNodes i) ∧
    ZeroJet (JH_ref H.a1_fin H.a2_fin) (finiteNodes i) := by
  have hp : 0 < (finiteNodes i : ℝ) := by
    exact_mod_cast (show ∀ j, 0 < finiteNodes j by decide) i
  unfold ZeroJet
  rw [← JR_fin_eq H hp, ← JR_fin_deriv_eq H hp, ← JH_fin_eq H hp.le, ← JH_fin_deriv_eq H hp]
  simpa [LJMod36Operators.radius, LJMod36Operators.fNode] using
    LJMod36Operators.finiteRef_hermite H i

theorem half_cell_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) (i : Fin 10) {steps degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps (finiteNodes i) errRat r degree = true)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ finiteNodes i)
    (he : tail_curv_err (min (finiteNodes i : ℝ) s) ≤ errRat) :
    tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
      LJMod36Operators.JR_fin H s ∧
    tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
      LJMod36Operators.JH_fin H s := by
  have hp : 0 < s := by
    have h' := hc
    simp only [checkHalfCellBox, Bool.and_eq_true, admissible, decide_eq_true_eq] at h'
    exact pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) h'.1.1)
      cScale_pos.le
  rw [JR_fin_eq H hp, JH_fin_eq H hp.le]
  exact half_cell_strict h hc (finite_zero_jet H i) hs hne he


/-- Adjacent closed intervals may overlap, and the end intervals may
extend beyond the target. The proof needs no ordering of the right ends. -/
theorem cover_Icc_of_list {α : Type*} [LinearOrder α] {P : α → Prop} {L R : α}
    (boxes : List (α × α)) (hne : boxes ≠ [])
    (hl : (boxes.head hne).1 ≤ L) (hr : R ≤ (boxes.getLast hne).2)
    (chain : boxes.IsChain (fun u v => v.1 ≤ u.2))
    (valid : ∀ p ∈ boxes, ∀ s ∈ Icc p.1 p.2, P s) :
    ∀ s ∈ Icc L R, P s := by
  intro s hs
  have hx := hl.trans hs.1
  have hy := hs.2.trans hr
  clear hl hr hs
  induction boxes with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact valid x (by simp) s ⟨hx, hy⟩
    | cons y ys =>
      rcases le_or_gt s x.2 with h | h
      · exact valid x (by simp) s ⟨hx, h⟩
      obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp chain
      exact ih (by simp) ht (fun p hp => valid p (List.mem_cons_of_mem _ hp))
        (hxy.trans h.le) hy


/-! Adjacent rational endpoints. One evaluation covers both dyadic roundings
at each internal boundary. The integer comparisons check that each supplied
endpoint interval really encloses the required endpoint of cScale * r. -/
def boundary (q : ℚ) := if q = 0 then RI.point 0 else cScaleBox.mul (ratBox q)

def fits (l u r : RI) : Bool :=
  let x := cScaleBox.mul r
  decide ((0 < l.lo ∨ l = RI.point 0) ∧ 0 < u.lo ∧
    l.lo ≤ x.lo ∧ x.lo ≤ l.hi ∧ u.lo ≤ x.hi ∧ x.hi ≤ u.hi)

def between (fl fu : Six) (n : ℕ) : RI :=
  let j : Fin 6 := ⟨(n-1)%6, Nat.mod_lt _ (by decide)⟩
  ⟨(fu j).lo, (fl j).hi⟩

def Bounds (fl fu : Six) (r : RI) : Prop :=
  ∀ {s : ℝ}, r.Mem s → ∀ n : ℕ, 0 < n → n ≤ 6 → ((cScaleBox.mul r).lo = 0 → 2 ≤ n) →
    (between fl fu n).Mem (scaledExpInt n (cScale*s))

theorem bounds_of_fits (steps : ℕ) {l u r : RI} (h : fits l u r = true) :
    Bounds (scaledEndpointAll6 steps l) (scaledEndpointAll6 steps u) r := by
  obtain ⟨hl,hu,hll,hlh,hul,huh⟩ := of_decide_eq_true h
  let x := cScaleBox.mul r
  have hz (h₀ : l = RI.point 0) : x.lo = 0 := by
    subst l
    change (RI.point 0).lo ≤ x.lo at hll
    change x.lo ≤ (RI.point 0).hi at hlh
    simpa [RI.point] using hlh.antisymm hll
  have hx : 0 ≤ x.lo := hl.elim (fun h => h.le.trans hll) (fun h => (hz h).ge)
  have h₁ : l.Mem ((x.lo:ℝ) / scale) := RI.mem_of_subset (RI.mem_singleton _) hll hlh
  have h₂ : u.Mem ((x.hi:ℝ) / scale) := RI.mem_of_subset (RI.mem_singleton _) hul huh
  intro s hs n hn hn' hn₀
  have ht := RI.mem_mul cScaleBox_mem hs
  let j : Fin 6 := ⟨(n-1)%6, Nat.mod_lt _ (by decide)⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  have hleft := scaledEndpointAll6_mem steps h₁ hl j (fun h => by
    have := hn₀ (hz h)
    omega)
  have hright := scaledEndpointAll6_mem steps h₂ (.inl hu) j (fun h => by
    simp [h, RI.point] at hu)
  rw [hj] at hleft hright
  rcases hx.eq_or_lt with h | h
  · have hp : 0 ≤ (x.lo:ℝ)/scale := div_nonneg (by exact_mod_cast hx) scale_pos.le
    have hq := hp.trans (RI.lower_le ht)
    have ha := scaledExpInt_antitone_zero (hn₀ h.symm)
    exact ⟨hright.1.trans (mul_le_mul_of_nonneg_left
      (ha hq (hq.trans (RI.le_upper ht)) (RI.le_upper ht)) scale_pos.le),
      (mul_le_mul_of_nonneg_left (ha hp hq (RI.lower_le ht)) scale_pos.le).trans hleft.2⟩
  · exact scaledExpInt_endpoint_bound ht h hleft hright

def wFrom (fl fu : Six) (i : ℕ) : RI :=
  mixBox (between fl fu (6-i)) (between fl fu (3-i))

theorem wFrom_mem {r : RI} {fl fu : Six} (h : Bounds fl fu r)
    {s : ℝ} (hs : r.Mem s) (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (shortJetBox r (wFrom fl fu)) wMix s := by
  apply shortJet_mem hs hb
  intro i hi
  exact mix_mem (h hs (6-i) (by omega) (by omega) (by omega))
    (h hs (3-i) (by omega) (by omega) (by omega))

theorem wFrom_deriv_mem {r : RI} {fl fu : Six} (h : Bounds fl fu r)
    {s : ℝ} (hs : r.Mem s) (hb : |s| ≤ 16) :
    (shortJetBox r (wFrom fl fu)).2.1.Mem (shortD wMix 0 s) := by
  have hm (i : ℕ) (hi : i ≤ 1) :
      (shortBox r (wFrom fl fu) i).Mem (short wMix i s) := by
    apply shortBox_mem hs hb
    exact mix_mem (h hs (6-i) (by omega) (by omega) (by omega))
      (h hs (3-i) (by omega) (by omega) (by omega))
  exact RI.mem_sub (RI.mem_mul ph_mem (hm 0 (by decide)))
    (RI.mem_mul cScaleBox_mem (hm 1 (by decide)))

abbrev PairCheck := RI → RI → RI → Six → Six → Bool

def checkPairs (check : PairCheck) (steps : ℕ) (l : ℚ) (fl : Six) : List ℚ → Bool
  | [] => false
  | u :: rest =>
    let r := intervalBox l u
    let fu := scaledEndpointAll6 steps (boundary u)
    fits (boundary l) (boundary u) r && check r (boundary l) (boundary u) fl fu &&
      (rest.isEmpty || checkPairs check steps u fu rest)

def chain (check : PairCheck) (steps : ℕ) : List ℚ → Bool
  | [] => false
  | l :: rest => checkPairs check steps l (scaledEndpointAll6 steps (boundary l)) rest

theorem chain_sound {check : PairCheck} {steps : ℕ} {qs : List ℚ} {P : ℝ → Prop}
    (h : chain check steps qs = true)
    (sound : ∀ {r l u}, Bounds (scaledEndpointAll6 steps l) (scaledEndpointAll6 steps u) r →
      check r l u (scaledEndpointAll6 steps l) (scaledEndpointAll6 steps u) = true →
      ∀ s, r.Mem s → P s) :
    ∀ s ∈ Icc ((qs.headD 0 : ℚ) : ℝ) ((qs.getLast?.getD 0 : ℚ) : ℝ), P s := by
  cases qs with
  | nil => contradiction
  | cons l rest =>
    rw [chain] at h
    induction rest generalizing l with
    | nil => contradiction
    | cons u rest ih =>
      rw [checkPairs] at h
      obtain ⟨hpair,ht⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hf,hc⟩ := Bool.and_eq_true_iff.mp hpair
      have here := sound (bounds_of_fits steps hf) hc
      intro s hs
      cases rest with
      | nil => exact here s (intervalBox_mem (l := l) (u := u) hs)
      | cons v vs =>
        rcases le_or_gt s (u:ℝ) with hu | hu
        · exact here s (intervalBox_mem ⟨hs.1, hu⟩)
        · exact ih u ht s ⟨hu.le, hs.2⟩

/-- On the forty small intervals the centre and the remainder enclosure
can be shared across the entire origin region. Only the Taylor displacement
and the short-range part depend on the small interval. -/
def originSlopeTaylor (B : CollapsedCoeffsBox) (degree : ℕ) (r : RI) : RI :=
  let m := midpointBox originBox
  taylorFrom B true 1 degree (r.sub m) (carriers m) (carriers originBox)

theorem originSlopeTaylor_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s) (ho : originBox.Mem s) :
    (originSlopeTaylor B degree r).Mem (atomicH a b 1 s) := by
  obtain ⟨t,ht,he⟩ := taylor_identity a b true 1 degree s (mid originBox)
  have hlim (y : ℝ) (hy : originBox.Mem y) : |y| ≤ 16 := by
    exact_mod_cast abs_limit (n := 16) hy (by decide +kernel)
  have hm := mid_in ho
  have hδ := RI.mem_sub hs (mid_mem originBox)
  have ht' := mem_segment hm ho ht
  change (originSlopeTaylor B degree r).Mem (atomic a b true 1 s)
  rw [he]
  exact RI.mem_add (RI.mem_rangeSum (fun i => RI.mem_divNat
      (RI.mem_mul (atomicBox_mem h true (1+i) (mid_mem originBox) (hlim _ hm))
        (RI.mem_pow hδ i)) (Nat.factorial_pos i)) (degree+1))
    (RI.mem_divNat (RI.mem_mul (atomicBox_mem h true (1+(degree+1)) ht' (hlim _ ht'))
      (RI.mem_pow hδ (degree+1))) (Nat.factorial_pos _))

def originPair (B : CollapsedCoeffsBox) (degree : ℕ) : PairCheck :=
  fun r _ _ fl fu => decide (r.abs.hi ≤ 16*scale ∧ 44*scale ≤
    ((shortJetBox r (wFrom fl fu)).2.1.add (originSlopeTaylor B degree r)).lo)

def checkOriginDualChain (B : CollapsedCoeffsBox) (steps : ℕ) (qs : List ℚ)
    (degree : ℕ := 3) : Bool :=
  chain (originPair B degree) steps qs

theorem origin_dual_chain_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) {steps degree : ℕ} {qs : List ℚ}
    (hc : checkOriginDualChain B steps qs degree = true) :
    ∀ s ∈ Icc ((qs.headD 0 : ℚ) : ℝ) ((qs.getLast?.getD 0 : ℚ) : ℝ),
      s ∈ Ioc 0 (1/25) → 44 ≤ deriv (LJMod36Operators.JH_fin H) s := by
  refine chain_sound (check := originPair B degree) (steps := steps) (qs := qs) hc ?_
  intro r l u hf hp s hs ho
  obtain ⟨hb,hd⟩ := of_decide_eq_true hp
  have hl : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  have he : originEnd.Mem (1/25) := by simpa [originEnd] using RI.mem_rat 1 25 (by decide)
  have hor : originBox.Mem s :=
    ⟨by simpa [originBox] using (mul_pos scale_pos ho.1).le,
      (mul_le_mul_of_nonneg_left ho.2 scale_pos.le).trans he.2⟩
  rw [JH_fin_deriv_eq H ho.1, JH_ref_deriv _ _ ho.1]
  exact le_of_lo (by simpa using RI.mem_point 44 : (RI.point 44).Mem 44)
    (RI.mem_add (wFrom_deriv_mem hf hs hl) (originSlopeTaylor_mem h degree hs hor))
    (by simpa [RI.point, mul_comm] using hd)

/-- At the midpoint only the value is needed. Use the very same carrier
argument as the Taylor polynomial, without a second midpoint operation. -/
def centerFrom (B : CollapsedCoeffsBox) (p : RI) (fm : Six) : RI × RI :=
  let waves := carriers p
  let v := (evalVShortJetBox p).1
  let w := (shortJetBox p (wFrom fm fm)).1
  (v.sub (atomicFrom B false (ratePowers 0) waves),
   w.add (atomicFrom B true (ratePowers 0) waves))

theorem centerFrom_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {p : RI} {fm : Six} (hf : Bounds fm fm p) {t : ℝ}
    (ht : p.Mem t) (hp : 0 < (cScaleBox.mul p).lo) (hb : p.abs.hi ≤ 16*scale) :
    (centerFrom B p fm).1.Mem (JR_ref a b t) ∧
    (centerFrom B p fm).2.Mem (JH_ref a b t) := by
  have ht' : |t| ≤ 16 := by exact_mod_cast abs_limit (n := 16) ht hb
  rw [JR_ref_eq, JH_ref_eq]
  exact ⟨RI.mem_sub (evalVShortJetBox_mem ht ht' hp).1 (atomicBox_mem h false 0 ht ht'),
    RI.mem_add (wFrom_mem hf ht ht' hp).1 (atomicBox_mem h true 0 ht ht')⟩

def halfOnce (B : CollapsedCoeffsBox) (steps m : ℕ) (err : ℚ) (degree : ℕ)
    (r : RI) (fl fu : Six) : Bool :=
  let p := midpointBox r
  let x := cScaleBox.mul p
  let fm := scaledEndpointAll6 steps x
  let v := slackFrom B degree r (shortJetBox r (wFrom fl fu))
  let c := centerFrom B p fm
  admissible r && admissible p && fits x x p &&
    checkSide m err r v.1 c.1 && checkSide m err r v.2 c.2

theorem halfOnce_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {err : ℚ} {r : RI} {fl fu : Six}
    (hf : Bounds fl fu r)
    (hc : halfOnce B steps m err degree r fl fu = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (err:ℝ) * (s-m)^2 < JR_ref a b s ∧ (err:ℝ) * (s-m)^2 < JH_ref a b s := by
  simp only [halfOnce, Bool.and_eq_true, admissible, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hp,hb⟩,⟨hp',hb'⟩⟩,hm⟩,hr⟩,hh⟩ := hc
  have hpos (t : ℝ) (ht : r.Mem t) : 0 < t :=
    pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem ht) hp) cScale_pos.le
  have v (t : ℝ) (ht : r.Mem t) := slackFrom_mem h degree ht hp hb
    (wFrom_mem hf ht (by exact_mod_cast abs_limit (n := 16) ht hb) hp)
  have c := centerFrom_mem h (bounds_of_fits steps hm) (mid_mem r) hp' hb'
  exact ⟨checkSide_sound hr hz.1 c.1 (fun t ht => (v t ht).1)
      (fun t ht => ⟨(JR_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JR_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne,
    checkSide_sound hh hz.2 c.2 (fun t ht => (v t ht).2)
      (fun t ht => ⟨(JH_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JH_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne⟩

def halfPair (B : CollapsedCoeffsBox) (steps m : ℕ) (err : ℚ)
    (degree : ℕ) : PairCheck :=
  fun r l u fl fu =>
    let check := halfOnce B steps m err degree
    let p := midpointInt r
    let x := cScaleBox.mul (midpointBox r)
    let fm := scaledEndpointAll6 steps x
    let rl : RI := ⟨r.lo, p⟩
    let ru : RI := ⟨p, r.hi⟩
    admissible r && (check r fl fu || (!nodeInside m r &&
      fits l x rl && fits x u ru && check rl fl fm && check ru fm fu))

def checkHalfCellChain (B : CollapsedCoeffsBox) (steps m : ℕ) (err : ℚ)
    (qs : List ℚ) (degree : ℕ := 6) : Bool :=
  chain (halfPair B steps m err degree) steps qs

theorem half_cell_chain_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) (i : Fin 10) {steps degree : ℕ}
    {err : ℚ} {qs : List ℚ}
    (hc : checkHalfCellChain B steps (finiteNodes i) err qs degree = true) :
    ∀ s ∈ Icc ((qs.headD 0 : ℚ) : ℝ) ((qs.getLast?.getD 0 : ℚ) : ℝ),
      s ≠ finiteNodes i → tail_curv_err (min (finiteNodes i : ℝ) s) ≤ err →
      tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
        LJMod36Operators.JR_fin H s ∧
      tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
        LJMod36Operators.JH_fin H s := by
  refine chain_sound (check := halfPair B steps (finiteNodes i) err degree)
    (steps := steps) (qs := qs) hc ?_
  intro r l u hf hcheck s hs hne he
  simp only [halfPair, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  have hp := pos_of_mul_pos_right
    (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) (of_decide_eq_true hcheck.1).1) cScale_pos.le
  rw [JR_fin_eq H hp, JH_fin_eq H hp.le]
  have hz := finite_zero_jet H i
  have finish {r' : RI} {fl fu : Six} (hf' : Bounds fl fu r')
      (hc' : halfOnce B steps (finiteNodes i) err degree r' fl fu = true) (hs' : r'.Mem s) :=
    let hpair := halfOnce_sound h hf' hc' hz hs' hne
    let hle := mul_le_mul_of_nonneg_right he (sq_nonneg (s-finiteNodes i))
    And.intro (hle.trans_lt hpair.1) (hle.trans_lt hpair.2)
  rcases hcheck.2 with hfull | ⟨⟨⟨⟨_,hfl⟩,hfu⟩,hl⟩,hu⟩
  · exact finish hf hfull hs
  · rcases le_total ((scale:ℝ)*s) (midpointInt r : ℝ) with hs' | hs'
    · exact finish (bounds_of_fits steps hfl) hl ⟨hs.1,hs'⟩
    · exact finish (bounds_of_fits steps hfu) hu ⟨hs',hs.2⟩

end LJBoxCerts
