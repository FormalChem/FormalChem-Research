import PerdewSunSchurPSD6.S6ChebyshevLobatto
import PerdewSunSchurPSD6.S6TailSlab
import PerdewSunSchurPSD6.S6SmallScale

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace PerdewSunSchurPSD6

/-! ## Rational replay of the compact interior

The compact interior `(t₀, 1] × (0, U_slab]` is certified by a purely rational certificate: a
gapless tiling into temporal bands, each tiled radially into tensor Chebyshev–Lobatto leaves, each
leaf carrying the rational coefficients of its interpolating polynomial and a rational enclosure of
its DCT-I remainder. `CompactInteriorOK` is decidable; the soundness theorem converts it into the
continuous inequality, taking only the per-leaf interpolant-plus-remainder bound as analytic input
(the Chebyshev–Lobatto content proved in `S6ChebyshevLobatto`).

**The leaf enclosure is signed, not absolute.**  A leaf used to be replayed against the *unsigned*
magnitude bound `∑ |c_m| t_b^{d_t} u_d^{d_u} + rem ≤ 0`, which is far too strong: an interpolant with
a negative constant coefficient is helping the inequality, yet `|c_m|` throws that sign away.  The
replay now uses the *signed* bound `s6BoxUpper`, which takes the upper corner `(t_b, u_d)` when
`c_m ≥ 0` and the lower corner `(t_a, u_c)` when `c_m < 0`, so the negative part of the interpolant
is retained.  The witness `signedTestBox` (constant monomial `-1`, remainder `1/2`) is refused by
the unsigned rule and accepted by the signed one, by `decide +kernel`.

Each band carries its **own** radial cutoff `U_slab`, checked against that band's own radial tiling;
`CompactInteriorOK` requires the global slab cutoff to be dominated by every band's cutoff, so the
union of the bands plus the tail slab still covers `u ≤ s.Uslab`.  The tagged tail cover
`TailCoverOK` of `S6TailSlab` is part of the certificate as well, so that the two tail branches
(`tailSlab_zero_sound`, `tailSlab_pos_sound`) are wired into the same object as the interior. -/

/-! ### Rational bivariate polynomials and the *signed* box upper bound -/

/-- Monomial `c · t^dt · u^du` with rational coefficient. -/
structure S6Term where
  dt : ℕ
  du : ℕ
  c : ℚ
  deriving DecidableEq, Repr

/-- Value of a monomial at `(t, u)`. -/
def s6TermEval (m : S6Term) (t u : ℝ) : ℝ := (m.c : ℝ) * t ^ m.dt * u ^ m.du

/-- **Signed rational upper bound of a monomial on a box.**  A nonnegative coefficient is bounded at
the upper corner `(t_b, u_d)`; a negative coefficient is bounded at the *lower* corner
`(t_a, u_c)`, where the monomial is largest in the negative direction.  The result is a genuine
upper bound and keeps the sign of the coefficient, unlike the magnitude bound `|c| · t_b^{d_t} ·
u_d^{d_u}`. -/
def s6TermUpper (ta tb uc ud : ℚ) (m : S6Term) : ℚ :=
  if 0 ≤ m.c then m.c * tb ^ m.dt * ud ^ m.du
  else m.c * ta ^ m.dt * uc ^ m.du

/-- Value of a rational tensor polynomial. -/
def s6Eval (l : List S6Term) (t u : ℝ) : ℝ := (l.map fun m => s6TermEval m t u).sum

theorem s6TermUpper_cast (ta tb uc ud : ℚ) (m : S6Term) :
    ((s6TermUpper ta tb uc ud m : ℚ) : ℝ)
      = if 0 ≤ m.c then (m.c : ℝ) * (tb : ℝ) ^ m.dt * (ud : ℝ) ^ m.du
          else (m.c : ℝ) * (ta : ℝ) ^ m.dt * (uc : ℝ) ^ m.du := by
  unfold s6TermUpper
  by_cases hc : (0 : ℚ) ≤ m.c
  · rw [ite_eq_left hc, ite_eq_left hc]
    push_cast
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    push_cast
    ring

/-- **Monomial soundness of the signed box upper bound.**  For `0 ≤ t_a ≤ t ≤ t_b` and
`0 ≤ u_c ≤ u ≤ u_d` the monomial is at most its signed box bound. -/
theorem s6TermEval_le_upper (m : S6Term) {ta tb uc ud : ℚ} {t u : ℝ}
    (hta0 : 0 ≤ (ta : ℝ)) (hta : (ta : ℝ) ≤ t) (htb : t ≤ (tb : ℝ))
    (huc0 : 0 ≤ (uc : ℝ)) (huc : (uc : ℝ) ≤ u) (hud : u ≤ (ud : ℝ)) :
    s6TermEval m t u ≤ ((s6TermUpper ta tb uc ud m : ℚ) : ℝ) := by
  rw [s6TermUpper_cast]
  unfold s6TermEval
  by_cases hc : (0 : ℚ) ≤ m.c
  · rw [ite_eq_left hc]
    have hc' : (0 : ℝ) ≤ (m.c : ℝ) := by exact_mod_cast hc
    have ht0 : (0 : ℝ) ≤ t := le_trans hta0 hta
    have hu0 : (0 : ℝ) ≤ u := le_trans huc0 huc
    have h1 : t ^ m.dt ≤ (tb : ℝ) ^ m.dt := pow_le_pow_left₀ ht0 htb m.dt
    have h2 : u ^ m.du ≤ (ud : ℝ) ^ m.du := pow_le_pow_left₀ hu0 hud m.du
    calc (m.c : ℝ) * t ^ m.dt * u ^ m.du
        ≤ (m.c : ℝ) * (tb : ℝ) ^ m.dt * u ^ m.du := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0 _)
          exact mul_le_mul_of_nonneg_left h1 hc'
      _ ≤ (m.c : ℝ) * (tb : ℝ) ^ m.dt * (ud : ℝ) ^ m.du :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hc' (pow_nonneg (le_trans ht0 htb) _))
  · rw [ite_eq_right hc]
    have hc' : (m.c : ℝ) < 0 := by
      have hneg : m.c < 0 := not_le.mp hc
      exact_mod_cast hneg
    have ht0 : (0 : ℝ) ≤ t := le_trans hta0 hta
    have hu0 : (0 : ℝ) ≤ u := le_trans huc0 huc
    have h1 : (ta : ℝ) ^ m.dt ≤ t ^ m.dt := pow_le_pow_left₀ hta0 hta m.dt
    have h2 : (uc : ℝ) ^ m.du ≤ u ^ m.du := pow_le_pow_left₀ huc0 huc m.du
    have hct : (m.c : ℝ) * t ^ m.dt ≤ (m.c : ℝ) * (ta : ℝ) ^ m.dt :=
      mul_le_mul_of_nonpos_left h1 hc'.le
    have hneg2 : (m.c : ℝ) * (ta : ℝ) ^ m.dt ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc'.le (pow_nonneg hta0 _)
    calc (m.c : ℝ) * t ^ m.dt * u ^ m.du
        ≤ (m.c : ℝ) * (ta : ℝ) ^ m.dt * u ^ m.du :=
          mul_le_mul_of_nonneg_right hct (pow_nonneg hu0 _)
      _ ≤ (m.c : ℝ) * (ta : ℝ) ^ m.dt * (uc : ℝ) ^ m.du :=
          mul_le_mul_of_nonpos_left h2 hneg2

/-! ### Boxes, bands and the replay checker -/

/-- A tensor Chebyshev–Lobatto leaf: half-open box `(ta, tb] × (uc, ud]` with the rational
interpolant and the rational remainder enclosure. -/
structure S6Box where
  ta : ℚ
  tb : ℚ
  uc : ℚ
  ud : ℚ
  poly : List S6Term
  rem : ℚ
  deriving DecidableEq, Repr

/-- **Signed rational upper bound of a leaf**: the signed monomial bound of every coefficient plus
the remainder enclosure. -/
def s6BoxUpper (b : S6Box) : ℚ :=
  b.poly.foldl (fun acc m => acc + s6TermUpper b.ta b.tb b.uc b.ud m) 0

/-- The fold `s6BoxUpper` is the plain sum of the signed monomial bounds. -/
theorem s6BoxUpper_eq (b : S6Box) :
    s6BoxUpper b = (b.poly.map (fun m => s6TermUpper b.ta b.tb b.uc b.ud m)).sum := by
  have h : ∀ (l : List S6Term) (acc : ℚ),
      l.foldl (fun acc m => acc + s6TermUpper b.ta b.tb b.uc b.ud m) acc
        = acc + (l.map (fun m => s6TermUpper b.ta b.tb b.uc b.ud m)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        ring
  unfold s6BoxUpper
  simpa using h b.poly 0

/-- **Polynomial soundness of the signed box upper bound.** -/
theorem s6Eval_le_boxUpper (b : S6Box) {t u : ℝ}
    (hta0 : 0 ≤ (b.ta : ℝ)) (hta : (b.ta : ℝ) ≤ t) (htb : t ≤ (b.tb : ℝ))
    (huc0 : 0 ≤ (b.uc : ℝ)) (huc : (b.uc : ℝ) ≤ u) (hud : u ≤ (b.ud : ℝ)) :
    s6Eval b.poly t u ≤ (s6BoxUpper b : ℝ) := by
  have hcast : ∀ l : List S6Term,
      (((l.map (fun m => s6TermUpper b.ta b.tb b.uc b.ud m)).sum : ℚ) : ℝ)
        = (l.map (fun m => ((s6TermUpper b.ta b.tb b.uc b.ud m : ℚ) : ℝ))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
  unfold s6Eval
  rw [s6BoxUpper_eq, hcast]
  suffices h : ∀ l : List S6Term,
      (l.map (fun m => s6TermEval m t u)).sum
        ≤ (l.map (fun m => ((s6TermUpper b.ta b.tb b.uc b.ud m : ℚ) : ℝ))).sum from h b.poly
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (s6TermEval_le_upper x hta0 hta htb huc0 huc hud) ih

/-- Signed upper bound of the leaf, interpolant plus remainder. -/
def S6Box.upperBound (b : S6Box) : ℚ := s6BoxUpper b + b.rem

theorem s6Box_upperBound_eq (b : S6Box) : b.upperBound = s6BoxUpper b + b.rem := rfl

/-- Non-degenerate leaf with nonnegative lower corners, a nonnegative remainder enclosure, and the
**signed** replay condition `s6BoxUpper b + rem ≤ 0`. -/
def S6Box.valid (b : S6Box) : Bool :=
  decide (0 ≤ b.ta) && decide (b.ta ≤ b.tb) && decide (0 ≤ b.uc) && decide (b.uc ≤ b.ud) &&
    decide (0 ≤ b.rem) && decide (s6BoxUpper b + b.rem ≤ 0)

theorem s6Box_valid_iff (b : S6Box) :
    b.valid = true ↔ (0 ≤ b.ta ∧ b.ta ≤ b.tb ∧ 0 ≤ b.uc ∧ b.uc ≤ b.ud ∧ 0 ≤ b.rem ∧
      s6BoxUpper b + b.rem ≤ 0) := by
  unfold S6Box.valid
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  tauto

/-- Replay of a single leaf: its signed rational upper bound must be nonpositive. -/
def replayBox (b : S6Box) : Bool := decide (s6BoxUpper b + b.rem ≤ 0)

/-- **Witness against the unsigned replay.**  The constant monomial `-1` with remainder `1 / 2`
gives `s6BoxUpper + rem = -1 / 2 ≤ 0`, so the signed rule accepts a leaf with a *positive*
remainder.  The old unsigned rule `|c| · t_b^{d_t} · u_d^{d_u} + rem ≤ 0` would compute
`1 + 1 / 2 = 3 / 2 > 0` and reject it, which is exactly the counterexample that made the unsigned
enclosure unusable. -/
def signedTestBox : S6Box :=
  { ta := 0, tb := 1, uc := 0, ud := 1, poly := [{ dt := 0, du := 0, c := -1 }], rem := 1 / 2 }

/-- The signed rule accepts `signedTestBox` (`decide +kernel`). -/
theorem signed_box_with_positive_rem_ok : S6Box.valid signedTestBox = true := by
  decide +kernel

/-- A temporal band of the compact interior, tiled radially into leaves up to its **own** slab
cutoff. -/
structure S6Band where
  tlo : ℚ
  thi : ℚ
  /-- Per-band radial cutoff `U_slab` of this band's tiling. -/
  Uslab : ℚ
  boxes : List S6Box
  deriving DecidableEq, Repr

/-- Consecutive-interval checker: the half-open intervals `(a, b]` start at `lo`, end at `hi`, and
leave no gaps. -/
def chainCheck (lo hi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => false
  | [(a, b)] => (a == lo) && (b == hi) && decide (a < b)
  | (a, b) :: (a', b') :: rest =>
      (a == lo) && decide (a < b) && (b == a') && chainCheck b hi ((a', b') :: rest)

/-- A gapless tiling covers every point of `(lo, hi]`, at the level of real points. -/
theorem chainCheck_sound : ∀ (l : List (ℚ × ℚ)) (lo hi : ℚ), chainCheck lo hi l = true →
    ∀ z : ℝ, (lo : ℝ) < z → z ≤ (hi : ℝ) → ∃ p ∈ l, (p.1 : ℝ) < z ∧ z ≤ (p.2 : ℝ)
  | [], lo, hi, h => by simp [chainCheck] at h
  | [(a, b)], lo, hi, h => by
    simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    refine fun z hz1 hz2 => ⟨(a, b), by simp, ?_, ?_⟩
    · have hc : (a : ℝ) = (lo : ℝ) := by rw [h1]
      rw [hc]; exact hz1
    · have hc : (b : ℝ) = (hi : ℝ) := by rw [h2]
      rw [hc]; exact hz2
  | (a, b) :: (a', b') :: rest, lo, hi, h => by
    simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, _⟩, -⟩, hrec⟩ := h
    refine fun z hz1 hz2 => ?_
    rcases lt_or_ge z ((b : ℚ) : ℝ) with hlt | hge
    · refine ⟨(a, b), by simp, ?_, le_of_lt hlt⟩
      have hc : (a : ℝ) = (lo : ℝ) := by rw [h1]
      rw [hc]; exact hz1
    · rcases lt_or_eq_of_le hge with hgt | heq
      · obtain ⟨p, hp, hp1, hp2⟩ := chainCheck_sound ((a', b') :: rest) b hi hrec z hgt hz2
        exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩
      · refine ⟨(a, b), by simp, ?_, le_of_eq heq.symm⟩
        have hc : (a : ℝ) = (lo : ℝ) := by rw [h1]
        rw [hc]; exact hz1

/-- Per-band check: nonempty temporal band, positive per-band slab cutoff, gapless radial tiling up
to that cutoff, and every leaf valid (signed bound with nonnegative remainder), consistent with the
band extents, and replayed. -/
def S6Band.check (b : S6Band) : Bool :=
  decide (b.tlo < b.thi) && decide (0 < b.Uslab) &&
    chainCheck 0 b.Uslab (b.boxes.map fun z => (z.uc, z.ud)) &&
      b.boxes.all (fun z => z.valid && (z.ta == b.tlo) && (z.tb == b.thi) && replayBox z)


/-- Full rational certificate of the compact interior.

Only *active* fields survive: the temporal threshold `t₀`, the damping `α`, the temporal bands (each
carrying its **own** radial cutoff), the small-scale strip and the tagged tail cover. -/
structure S6RatSpec where
  /-- Inner temporal threshold below `1`. -/
  t0 : ℚ
  /-- Damping `α`, shared with the tail cover and `SmallScaleOK`. -/
  alpha : ℚ
  /-- Temporal bands tiling `(t₀, 1]`, each with its own radial cutoff. -/
  bands : List S6Band
  /-- Small-scale certificate. -/
  small : SmallScaleData
  /-- Tagged tail cover of `(0, 1]`, chaining `tailSlab_zero_sound` and `tailSlab_pos_sound`. -/
  tailSlabs : List TailSlabData
  deriving DecidableEq, Repr

/-! ### The cleaned rational certificate

`S6RatSpec` carries only fields that the certificate actually constrains: the temporal threshold
`t₀`, the damping `α`, the temporal bands with their **own** per-band radial cutoffs, the
small-scale strip and the tagged tail cover.  Two fields of the earlier draft are gone:

* `hprof : ℚ` was declared but never read by `CompactInteriorOK`;
* `tail : TailData` duplicated the coarse tail data already implied by the tagged cover and was
  constrained only through an equality to a global `U_slab` that the per-band cutoffs have made
  obsolete.

The pair `(band, tail slab)` is aligned by a **decidable** check rather than by a prose convention:
the head slab of the cover is the zero-endpoint slab `(0, t₀]` whose cutoff is dominated by the
small-scale cutoff `s.small.Uslab`, and every band is matched one-to-one by a positive-endpoint
slab with the same temporal interval and a dominated cutoff.  This mirrors
`verify_m1_laguerre.cpp:929-939`, where each temporal band carries its radial cutoff `U, 2U, 4U, …`
rather than sharing one global slab. -/

/-- The tail slab `sl` matches the temporal band `b`: identical temporal interval and a radial
cutoff dominated by the band's own cutoff. -/
def tailSlabMatchesBand (sl : TailSlabData) (b : S6Band) : Bool :=
  decide (sl.tlo = b.tlo ∧ sl.thi = b.thi ∧ sl.Uslab ≤ b.Uslab)

/-- Every temporal band is matched by some slab of the remaining tail cover. -/
def bandsMatchedByTail (bands : List S6Band) (rest : List TailSlabData) : Bool :=
  bands.all (fun b => rest.any fun sl => tailSlabMatchesBand sl b)

/-- The head slab of the cover is the zero-endpoint slab `(0, t₀]`, and its radial cutoff is
dominated by the small-scale cutoff `U_small`. -/
def zeroSlabMatches (sl0 : TailSlabData) (t0 Usmall : ℚ) : Bool :=
  match sl0.branch with
  | .zeroEndpoint thi _ => decide (thi = t0) && decide (sl0.Uslab ≤ Usmall)
  | .posEndpoint _ _ _ => false

/-- Decidable body of `TailCoverMatchesSpec`. -/
def tailCoverMatchesSpecBool (s : S6RatSpec) : Bool :=
  decide (TailCoverOK s.alpha s.tailSlabs) &&
    (match s.tailSlabs with
     | [] => false
     | sl0 :: rest => zeroSlabMatches sl0 s.t0 s.small.Uslab && bandsMatchedByTail s.bands rest)

/-- **The per-band alignment of the interior with the tagged tail cover.**  The cover is admissible
for `s.alpha`; its head slab is the zero-endpoint slab `(0, t₀]` whose cutoff is dominated by the
small-scale cutoff; and every temporal band is matched by a positive-endpoint slab with the same
temporal interval and a dominated cutoff.  No global radial cutoff survives: each band carries its
own. -/
def TailCoverMatchesSpec (s : S6RatSpec) : Prop := tailCoverMatchesSpecBool s = true

instance (s : S6RatSpec) : Decidable (TailCoverMatchesSpec s) := by
  unfold TailCoverMatchesSpec
  infer_instance

theorem tailCoverMatchesSpec_cover {s : S6RatSpec} (h : TailCoverMatchesSpec s) :
    TailCoverOK s.alpha s.tailSlabs := by
  unfold TailCoverMatchesSpec tailCoverMatchesSpecBool at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

/-- The tagged cover is nonempty and splits into a head slab and the rest. -/
theorem tailCoverMatchesSpec_cons {s : S6RatSpec} (h : TailCoverMatchesSpec s) :
    ∃ sl0 rest, s.tailSlabs = sl0 :: rest := by
  cases htl : s.tailSlabs with
  | nil =>
      unfold TailCoverMatchesSpec tailCoverMatchesSpecBool at h
      rw [htl] at h
      simp at h
  | cons sl0 rest => exact ⟨sl0, rest, rfl⟩

theorem tailCoverMatchesSpec_zero {s : S6RatSpec} (h : TailCoverMatchesSpec s)
    {sl0 : TailSlabData} {rest : List TailSlabData} (hsl : s.tailSlabs = sl0 :: rest) :
    zeroSlabMatches sl0 s.t0 s.small.Uslab = true := by
  unfold TailCoverMatchesSpec tailCoverMatchesSpecBool at h
  rw [Bool.and_eq_true] at h
  rw [hsl] at h
  exact (Bool.and_eq_true _ _ ▸ h.2).1

theorem tailCoverMatchesSpec_bands {s : S6RatSpec} (h : TailCoverMatchesSpec s)
    {sl0 : TailSlabData} {rest : List TailSlabData} (hsl : s.tailSlabs = sl0 :: rest) :
    bandsMatchedByTail s.bands rest = true := by
  unfold TailCoverMatchesSpec tailCoverMatchesSpecBool at h
  rw [Bool.and_eq_true] at h
  rw [hsl] at h
  exact (Bool.and_eq_true _ _ ▸ h.2).2

/-- Unpacking of the zero-endpoint match: the head slab is exactly `(0, t₀]` with a cutoff
dominated by the small-scale cutoff. -/
theorem zeroSlabMatches_elim {sl0 : TailSlabData} {t0 Usmall : ℚ}
    (h : zeroSlabMatches sl0 t0 Usmall = true) :
    sl0.tlo = 0 ∧ sl0.thi = t0 ∧ sl0.Uslab ≤ Usmall := by
  unfold zeroSlabMatches at h
  cases hb : sl0.branch with
  | zeroEndpoint thi remDen =>
      rw [hb] at h
      rw [Bool.and_eq_true] at h
      have h1 : thi = t0 := of_decide_eq_true h.1
      have h2 : sl0.Uslab ≤ Usmall := of_decide_eq_true h.2
      have htlo : sl0.tlo = 0 := by simp [TailSlabData.tlo, hb]
      have hthi : sl0.thi = t0 := by simp [TailSlabData.thi, hb, h1]
      exact ⟨htlo, hthi, h2⟩
  | posEndpoint a0 thi den => rw [hb] at h; exact Bool.noConfusion h

/-- Unpacking of the band match: every band has a positive-endpoint slab partner. -/
theorem bandsMatchedByTail_elim {bands : List S6Band} {rest : List TailSlabData}
    (h : bandsMatchedByTail bands rest = true) :
    ∀ b ∈ bands, ∃ sl ∈ rest, sl.tlo = b.tlo ∧ sl.thi = b.thi ∧ sl.Uslab ≤ b.Uslab := by
  intro b hb
  unfold bandsMatchedByTail at h
  rw [List.all_eq_true] at h
  have hany := h b hb
  rw [List.any_eq_true] at hany
  obtain ⟨sl, hsl, hcond⟩ := hany
  exact ⟨sl, hsl, of_decide_eq_true hcond⟩

/-- Gapless tiling of `(t₀, 1]` by temporal bands. -/
def replayTree (s : S6RatSpec) : Bool :=
  chainCheck s.t0 1 (s.bands.map fun b => (b.tlo, b.thi))

/-- Per-band replay: every temporal band passes `S6Band.check`, which tiles its **own** radial
interval `(0, b.Uslab]` with signed, replayed leaves. -/
def replayBands (s : S6RatSpec) : Bool := s.bands.all S6Band.check

/-- **The decidable compact-interior condition.**  A gapless temporal tiling of `(t₀, 1]`, every
band's own radial tiling replayed against the *signed* leaf enclosure, parameter consistency of the
small-scale strip with the certificate (`small.alpha = alpha`, `small.t0 = t0`), positivity of
`alpha`, `t₀` and `small.Uslab`, and the per-band alignment `TailCoverMatchesSpec` of the tagged
tail cover. -/
def CompactInteriorOK (s : S6RatSpec) : Prop :=
  replayTree s = true ∧ s.bands.all S6Band.check = true ∧
    s.small.alpha = s.alpha ∧ s.small.t0 = s.t0 ∧
    ((0 : ℚ) < s.alpha ∧ (0 : ℚ) < s.t0 ∧ (0 : ℚ) < s.small.Uslab) ∧
    TailCoverMatchesSpec s

instance (s : S6RatSpec) : Decidable (CompactInteriorOK s) := by
  unfold CompactInteriorOK
  infer_instance

theorem compactInteriorOK_tree {s : S6RatSpec} (h : CompactInteriorOK s) : replayTree s = true :=
  h.1

theorem compactInteriorOK_bands {s : S6RatSpec} (h : CompactInteriorOK s) :
    s.bands.all S6Band.check = true :=
  h.2.1

theorem compactInteriorOK_small_alpha {s : S6RatSpec} (h : CompactInteriorOK s) :
    s.small.alpha = s.alpha :=
  h.2.2.1

/-- The inner temporal threshold of the small-scale strip is the compact-interior threshold:
checked *inside* the decidable certificate, not assumed externally. -/
theorem compactInteriorOK_small_t0 {s : S6RatSpec} (h : CompactInteriorOK s) :
    s.small.t0 = s.t0 :=
  h.2.2.2.1

theorem compactInteriorOK_alpha_pos {s : S6RatSpec} (h : CompactInteriorOK s) :
    (0 : ℚ) < s.alpha :=
  h.2.2.2.2.1.1

theorem compactInteriorOK_t0_pos {s : S6RatSpec} (h : CompactInteriorOK s) :
    (0 : ℚ) < s.t0 :=
  h.2.2.2.2.1.2.1

theorem compactInteriorOK_small_Uslab_pos {s : S6RatSpec} (h : CompactInteriorOK s) :
    (0 : ℚ) < s.small.Uslab :=
  h.2.2.2.2.1.2.2

/-- The per-band tail alignment is part of the certificate. -/
theorem compactInteriorOK_matches {s : S6RatSpec} (h : CompactInteriorOK s) :
    TailCoverMatchesSpec s :=
  h.2.2.2.2.2

/-- The tagged tail cover of the certificate is admissible. -/
theorem compactInteriorOK_cover {s : S6RatSpec} (h : CompactInteriorOK s) :
    TailCoverOK s.alpha s.tailSlabs :=
  tailCoverMatchesSpec_cover (compactInteriorOK_matches h)

/-! ### Extraction from the band replay -/

theorem bandCheck_chain {b : S6Band} (h : S6Band.check b = true) :
    chainCheck 0 b.Uslab (b.boxes.map fun z => (z.uc, z.ud)) = true := by
  unfold S6Band.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem bandCheck_boxes {b : S6Band} (h : S6Band.check b = true) :
    ∀ z ∈ b.boxes, z.valid = true ∧ z.ta = b.tlo ∧ z.tb = b.thi ∧ replayBox z = true := by
  unfold S6Band.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro z hz
  have hall := h.2
  rw [List.all_eq_true] at hall
  have hzok := hall z hz
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hzok
  obtain ⟨⟨⟨hv, hta⟩, htb⟩, hr⟩ := hzok
  exact ⟨hv, beq_iff_eq.mp hta, beq_iff_eq.mp htb, hr⟩

/-- Every leaf of a replayed chain is non-degenerate in the radial direction. -/
theorem chainCheck_strict : ∀ (l : List (ℚ × ℚ)) (lo hi : ℚ), chainCheck lo hi l = true →
    ∀ p ∈ l, p.1 < p.2
  | [], lo, hi, h => by simp [chainCheck] at h
  | [(a, b)], lo, hi, h => by
      simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact h.2
  | (a, b) :: (a', b') :: rest, lo, hi, h => by
      simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1.1.2
      · exact chainCheck_strict ((a', b') :: rest) b hi h.2 p hp'

/-- **Per-band interior soundness.**  Under the per-leaf analytic enclosure, every point
`t ∈ (t₀, 1]` falls into a temporal band `b` of the certificate, that band has a matching
positive-endpoint tail slab `sl` with the same temporal interval and dominated cutoff, and for every
`0 < u ≤ b.Uslab` the residual is nonpositive. -/
theorem compactInterior_band_sound (s : S6RatSpec) (hOK : CompactInteriorOK s) (R : ℝ → ℝ → ℝ)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        R t u ≤ s6Eval z.poly t u + (z.rem : ℝ)) :
    ∀ t : ℝ, (s.t0 : ℝ) < t → t ≤ 1 → ∃ b ∈ s.bands,
      (b.tlo : ℝ) < t ∧ t ≤ (b.thi : ℝ) ∧
        (∃ sl ∈ s.tailSlabs, sl.tlo = b.tlo ∧ sl.thi = b.thi ∧ sl.Uslab ≤ b.Uslab) ∧
        (∀ u : ℝ, 0 < u → u ≤ (b.Uslab : ℝ) → R t u ≤ 0) := by
  have htree := compactInteriorOK_tree hOK
  have hbands := compactInteriorOK_bands hOK
  have hmatch := compactInteriorOK_matches hOK
  obtain ⟨sl0, rest, hsl⟩ := tailCoverMatchesSpec_cons hmatch
  have hbandsMatch := tailCoverMatchesSpec_bands hmatch hsl
  have hslmem : ∀ sl ∈ rest, sl ∈ s.tailSlabs := by
    rw [hsl]; exact fun sl h => List.mem_cons_of_mem _ h
  intro t ht0 ht1
  obtain ⟨b, hb, hb1, hb2⟩ := chainCheck_sound (s.bands.map fun b => (b.tlo, b.thi)) s.t0 1
    (by simpa [replayTree] using htree) t ht0 (by simpa using ht1)
  obtain ⟨b', hb'mem, hb'eq⟩ := List.mem_map.mp hb
  obtain ⟨hbteq1, hbteq2⟩ := Prod.mk.inj hb'eq
  have hband1 : (b'.tlo : ℝ) < t := by rw [hbteq1]; exact hb1
  have hband2 : t ≤ (b'.thi : ℝ) := by rw [hbteq2]; exact hb2
  rw [List.all_eq_true] at hbands
  have hcheck : S6Band.check b' = true := hbands b' hb'mem
  refine ⟨b', hb'mem, hband1, hband2, ?_, ?_⟩
  · obtain ⟨sl, hsl', h1, h2, h3⟩ := bandsMatchedByTail_elim hbandsMatch b' hb'mem
    exact ⟨sl, hslmem sl hsl', h1, h2, h3⟩
  · intro u hu0 huU
    obtain ⟨z, hzmem, hz1, hz2⟩ := chainCheck_sound (b'.boxes.map fun z => (z.uc, z.ud)) 0
      b'.Uslab (bandCheck_chain hcheck) u (by simpa using hu0) huU
    obtain ⟨z', hz'mem, hz'eq⟩ := List.mem_map.mp hzmem
    obtain ⟨hcueq, hudueq⟩ := Prod.mk.inj hz'eq
    have hz1' : (z'.uc : ℝ) < u := by rw [hcueq]; exact hz1
    have hz2' : u ≤ (z'.ud : ℝ) := by rw [hudueq]; exact hz2
    obtain ⟨hvalid, hta', htb', hreplay⟩ := bandCheck_boxes hcheck z' hz'mem
    obtain ⟨hta0q, _htabq, huc0q, _hucudq, _hrem0q, _hsign⟩ := (s6Box_valid_iff z').mp hvalid
    have hta0 : (0 : ℝ) ≤ (z'.ta : ℝ) := by exact_mod_cast hta0q
    have huc0 : (0 : ℝ) ≤ (z'.uc : ℝ) := by exact_mod_cast huc0q
    have hta_t : (z'.ta : ℝ) < t := by rw [hta']; exact hband1
    have htb_t : t ≤ (z'.tb : ℝ) := by rw [htb']; exact hband2
    have hleaf := henc b' hb'mem z' hz'mem t u hta_t htb_t hz1' hz2'
    have hpoly := s6Eval_le_boxUpper z' hta0 (le_of_lt hta_t) htb_t huc0 (le_of_lt hz1') hz2'
    have hreplay' : s6BoxUpper z' + z'.rem ≤ 0 := by
      unfold replayBox at hreplay
      exact of_decide_eq_true hreplay
    have hsign' : (s6BoxUpper z' : ℝ) + (z'.rem : ℝ) ≤ 0 := by
      have hcast : ((s6BoxUpper z' + z'.rem : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by
        exact_mod_cast hreplay'
      push_cast at hcast
      exact hcast
    linarith

/-! ### The pole-free scaled smooth kernel

`complexOffDiagKernel cs 1 t u` carries two polar structures at `u = 0`:

* the Mellin prefactor `((1 * t : ℝ) : ℂ)⁻¹ = t⁻¹` inside every `cBlockKernel`, and
* the `1/u` of `yukawaSingle`/`yukawaPair` in the Yukawa blocks (and their `a = b t` confluent
  degeneracy).

Multiplying by `u` removes both, but it introduces a spurious `u = 0` zero of the sum.  The correct
object is the **scaled** kernel below: `u` multiplies each entry *individually*, the Yukawa entries
are rewritten in their pole-free forms, and the confluent pair case becomes the holomorphic divided
difference `u ∫₀¹ exp(-u((1-v)a + v b)) dv`, which is finite and smooth at `a = b` (this is
`verify_m1_laguerre.cpp:400-465`). -/

/-- Pole-free scaled Hermite–Laguerre entry: `u` times `hermiteEntry6`. -/
def hermiteScaledEntry6 {n : ℕ} (p : Fin n → ℝ) (a b r : ℝ) :
    Option (Fin n × Fin 7) → Option (Fin n × Fin 7) → ℝ
  | none, none => 0
  | some i, none => r * hermiteSingle6 (p i.1 * a ^ 2) i.2.val r
  | none, some j => r * hermiteSingle6 (p j.1 * b ^ 2) j.2.val r
  | some i, some j => r * hermitePair6 (p i.1 * a ^ 2) (p j.1 * b ^ 2) i.2.val j.2.val r

/-- Pole-free scaled Yukawa entry.  The single entries absorb the `1/u` exactly; the pair entry is
the divided difference, which is `u` times `yukawaPair` for every `u > 0` and is regular at
`a = b`. -/
def yukawaScaledEntry6 {n : ℕ} (y : Fin n → ℝ) (a b r : ℝ) :
    Option (Fin n) → Option (Fin n) → ℝ
  | none, none => 0
  | some i, none => (y i * a) ^ 2 / (4 * Real.pi) * Real.exp (-(y i * a) * r)
  | none, some j => (y j * b) ^ 2 / (4 * Real.pi) * Real.exp (-(y j * b) * r)
  | some i, some j =>
      (y i * a) ^ 2 * (y j * b) ^ 2 / (4 * Real.pi * (y i * a + y j * b)) * r *
        ∫ v in (0 : ℝ)..1, Real.exp (-r * ((1 - v) * (y i * a) + v * (y j * b)))

/-- **The pole-free scaled smooth kernel**: `u` times the complex off-diagonal kernel, with each
entry scaled individually so that no `1/u` survives. -/
def complexScaledSmoothKernel (cs : ComplexCertSpec) (t u : ℝ) : ℝ :=
  (∑ i, cBlockReal (cs.E i) (hermiteScaledEntry6 cs.p) 1 t u) +
    ∑ i, cBlockReal (cs.Y i) (yukawaScaledEntry6 cs.y) 1 t u

/-- **The scaled smooth residual**: `t³ + 2t³ K_s(t,u) - α t³ (1+t) u`, pole-free on `u = 0`. -/
def complexScaledSmoothResidual (cs : ComplexCertSpec) (α t u : ℝ) : ℝ :=
  t ^ 3 + 2 * t ^ 3 * complexScaledSmoothKernel cs t u - α * t ^ 3 * (1 + t) * u

/-! ### Entrywise scaling identities -/

/-- The Hermite entries are already pole-free, so scaling is plain multiplication by `u`. -/
theorem hermiteScaledEntry6_eq {n : ℕ} (p : Fin n → ℝ) (a b r : ℝ)
    (i j : Option (Fin n × Fin 7)) :
    hermiteScaledEntry6 p a b r i j = r * hermiteEntry6 p a b r i j := by
  rcases i with _ | ⟨ia, hi7⟩ <;> rcases j with _ | ⟨jb, hj7⟩ <;>
    simp [hermiteScaledEntry6, hermiteEntry6]

/-- The single Yukawa entries absorb the `1/r` pole exactly. -/
theorem yukawaSingle_scaled_eq (z r : ℝ) (hr : r ≠ 0) :
    z ^ 2 / (4 * Real.pi) * Real.exp (-z * r) = r * PerdewSunSchurPSD.yukawaSingle z r := by
  unfold PerdewSunSchurPSD.yukawaSingle
  field_simp

/-- **The divided-difference form of the scaled Yukawa pair.**  `u ∫₀¹ exp(-u((1-v)a + v c)) dv`
equals `u · yukawaPair a c u` for every `u > 0`, *including* the confluent case `a = c`. -/
theorem yukawaPair_scaled_eq {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) :
    a ^ 2 * c ^ 2 / (4 * Real.pi * (a + c)) * r *
        (∫ v in (0 : ℝ)..1, Real.exp (-r * ((1 - v) * a + v * c)))
      = r * PerdewSunSchurPSD.yukawaPair a c r := by
  have ha0 : a ≠ 0 := ha.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hsum : a + c ≠ 0 := by positivity
  have hr0 : r ≠ 0 := hr.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Step A: the divided difference is `exp(-rc) · yukawaPhi (r(a-c))`.
  have hI : (∫ v in (0 : ℝ)..1, Real.exp (-r * ((1 - v) * a + v * c)))
      = Real.exp (-(r * c)) * PerdewSunSchurPSD.yukawaPhi (r * (a - c)) := by
    have hexp : ∀ v : ℝ, Real.exp (-r * ((1 - v) * a + v * c))
        = Real.exp (-(r * c)) * Real.exp (-(r * (a - c)) * (1 - v)) := by
      intro v
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hexp]
    rw [intervalIntegral.integral_const_mul]
    refine congrArg (Real.exp (-(r * c)) * ·) ?_
    rw [intervalIntegral.integral_comp_sub_left (f := fun v : ℝ => Real.exp (-(r * (a - c)) * v))
      (a := 0) (b := 1) (d := 1)]
    simp only [sub_self, sub_zero]
    unfold PerdewSunSchurPSD.yukawaPhi
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    ring
  rw [hI]
  -- Step B: relate `exp(-rc) φ(r(a-c))` to `exp(-r min a c) φ(r|c-a|)`.
  have hflip : ∀ K : ℝ,
      PerdewSunSchurPSD.yukawaPhi K = Real.exp (-K) * PerdewSunSchurPSD.yukawaPhi (-K) := by
    intro K
    unfold PerdewSunSchurPSD.yukawaPhi
    have h1 : ∀ s : ℝ, Real.exp (-s * K) = Real.exp (-K) * Real.exp ((1 - s) * K) := by
      intro s
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul]
    refine congrArg (Real.exp (-K) * ·) ?_
    rw [intervalIntegral.integral_comp_sub_left (f := fun s : ℝ => Real.exp (s * K))
      (a := 0) (b := 1) (d := 1)]
    simp only [sub_self, sub_zero]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1
    ring
  have hmin : Real.exp (-(r * c)) * PerdewSunSchurPSD.yukawaPhi (r * (a - c))
      = Real.exp (-(r * min a c)) * PerdewSunSchurPSD.yukawaPhi (r * |c - a|) := by
    rcases le_total c a with hca | hca
    · rw [min_eq_right hca, abs_sub_comm c a, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - c)]
    · rw [min_eq_left hca, abs_sub_comm c a, abs_of_nonpos (by linarith : a - c ≤ 0)]
      rw [hflip (r * (a - c)), ← mul_assoc, ← Real.exp_add,
        show -(r * c) + -(r * (a - c)) = -(r * a) by ring,
        show -(r * (a - c)) = r * -(a - c) by ring]
  rw [hmin]
  unfold PerdewSunSchurPSD.yukawaPair
  field_simp

/-- Pointwise linearity of the complex block form in its kernel entries. -/
theorem cBlockForm_smul_at {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K K' : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r c : ℝ)
    (h : ∀ i j, K' a b r i j = c * K a b r i j) :
    cBlockForm B l K' a b r = (c : ℂ) * cBlockForm B l K a b r := by
  unfold cBlockForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]
  push_cast
  ring

theorem cBlockKernel_smul_at {ι : Type} [Fintype ι] (B : CBlock ι)
    (K K' : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r c : ℝ)
    (h : ∀ i j, K' a b r i j = c * K a b r i j) :
    cBlockKernel B K' a b r = (c : ℂ) * cBlockKernel B K a b r := by
  unfold cBlockKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cBlockForm_smul_at B l K K' a b r c h]
  ring

theorem cBlockReal_smul_at {ι : Type} [Fintype ι] (B : CBlock ι)
    (K K' : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r c : ℝ)
    (h : ∀ i j, K' a b r i j = c * K a b r i j) :
    cBlockReal B K' a b r = c * cBlockReal B K a b r := by
  unfold cBlockReal
  rw [cBlockKernel_smul_at B K K' a b r c h, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem yukawaScaledEntry6_eq {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (i j : Option (Fin n)) :
    yukawaScaledEntry6 y a b r i j = r * yukawaEntry6 y a b r i j := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [yukawaScaledEntry6, yukawaEntry6]
  · exact yukawaSingle_scaled_eq (y j * b) r hr.ne'
  · exact yukawaSingle_scaled_eq (y i * a) r hr.ne'
  · exact yukawaPair_scaled_eq (mul_pos (hy i) ha) (mul_pos (hy j) hb) hr

/-- **The scaled smooth kernel is `u` times the off-diagonal kernel.**  This is the pole-free
identity that lets the scaled residual be divided by `u` without any singularity at `u = 0`. -/
theorem complexScaledSmoothKernel_eq_mul_offDiag (cs : ComplexCertSpec) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) :
    complexScaledSmoothKernel cs t u = u * complexOffDiagKernel cs 1 t u := by
  have hE : (∑ i, cBlockReal (cs.E i) (hermiteScaledEntry6 cs.p) 1 t u)
      = ∑ i, u * cBlockReal (cs.E i) (hermiteEntry6 cs.p) 1 t u :=
    Finset.sum_congr rfl fun i _ =>
      cBlockReal_smul_at (cs.E i) (hermiteEntry6 cs.p) (hermiteScaledEntry6 cs.p) 1 t u u
        (fun i0 j0 => hermiteScaledEntry6_eq cs.p 1 t u i0 j0)
  have hY : (∑ i, cBlockReal (cs.Y i) (yukawaScaledEntry6 cs.y) 1 t u)
      = ∑ i, u * cBlockReal (cs.Y i) (yukawaEntry6 cs.y) 1 t u :=
    Finset.sum_congr rfl fun i _ =>
      cBlockReal_smul_at (cs.Y i) (yukawaEntry6 cs.y) (yukawaScaledEntry6 cs.y) 1 t u u
        (fun i0 j0 => yukawaScaledEntry6_eq cs.y cs.y_pos one_pos ht hu i0 j0)
  unfold complexScaledSmoothKernel complexOffDiagKernel
  rw [hE, hY, mul_add, Finset.mul_sum, Finset.mul_sum]

/-- **The complex residual as a divided scaled residual.**  For `t > 0` and `u > 0`,
`complexResidual` is the scaled smooth residual minus the profile terms, all divided by `u`. -/
theorem complexResidual_eq_scaled (cs : ComplexCertSpec) (α : ℝ) (h : ℝ → ℝ) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) :
    complexResidual cs α h t u
      = (complexScaledSmoothResidual cs α t u - h u - t ^ 6 * h (t * u)) / u := by
  unfold complexResidual complexScaledSmoothResidual
  rw [complexScaledSmoothKernel_eq_mul_offDiag cs ht hu]
  field_simp

/-! ### Polynomial and envelope data of the analytic amplitude

`poly_bound` of `verify_m1_laguerre.cpp:400-404` and `envelope` of `verify_m1_laguerre.cpp:436-464`.
The Laguerre polynomial `lag n` is bounded by `∑_j |c_j| x^j`, and `x^j e^{-x} ≤ (2j)^j e^{-j}`
attained at `x = 2j`; the Mellin factors are inflated by their Cauchy modulus on the disc
`|arg z| ≤ π/6`. -/

/-- `poly_bound n = ∑_{j ≤ n} |coeff_j(lag n)| · (2j)^j · e^{-j}`. -/
def s6PolyBound (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    |(lag n).coeff j| * (2 * (j : ℝ)) ^ j * Real.exp (-(j : ℝ))

theorem s6PolyBound_nonneg (n : ℕ) : 0 ≤ s6PolyBound n :=
  Finset.sum_nonneg fun j _ => by positivity

/-- Cauchy modulus inflation of a Mellin mode on the analytic disc `|arg z| ≤ π/6`. -/
def s6ModeInflation : CMode → ℝ
  | .phasor ω => Real.exp (|ω| * (Real.pi / 6))
  | .gauss β _ => Real.exp (β * (Real.pi / 6) ^ 2)

theorem s6ModeInflation_nonneg (m : CMode) : 0 ≤ s6ModeInflation m := by
  cases m with
  | phasor ω => unfold s6ModeInflation; positivity
  | gauss β _ => unfold s6ModeInflation; positivity

/-- Aggregate absolute weight of a complex block shape, `∑_l ‖coeff_l i‖ ‖coeff_l j‖`.

**Relation to the C++ Gram moduli.**  The block form of the kernel is the Hermitian Gram pairing
`∑_l star (coeff_l i) (coeff_l j) K i j`, whereas `+verify_m1_laguerre.cpp+` aggregates the entry
kernel against the *pre-computed* Gram matrix `H_{i,j} = ∑_l star (v_{l,i}) v_{l,j}`.  The weight
used here is the row-wise modulus sum

`cBlockAbsWeight B i j = ∑_l ‖v_{l,i}‖ · ‖v_{l,j}‖ ≥ ‖∑_l star (v_{l,i}) v_{l,j}‖ = ‖H_{i,j}‖`,

which dominates every Gram modulus `|H_{i,j}|` entry by the triangle inequality, entry by entry,
so every bound built from it (including `s6EnvOfSpec`) is a valid upper bound over `|H_{i,j}|`.
The C++ verifier instead weights a `cos`-mode entry by `|Re H_{i,j}| + |Im H_{i,j}|`, a second,
different upper bound on the same modulus: neither dominates the other in general, and the two are
not equal even on rank-one blocks (on the certificate's rank-one `E/cos0.625` block they are
≈ 0.133976341421 and ≈ 0.180267391208).  No complex amplitude cancels inside `cBlockAbsWeight`. -/
def cBlockAbsWeight {ι : Type} [Fintype ι] (B : CBlock ι) (i j : Option ι) : ℝ :=
  ∑ l : Fin B.rank, ‖B.coeff l i‖ * ‖B.coeff l j‖

theorem cBlockAbsWeight_nonneg {ι : Type} [Fintype ι] (B : CBlock ι) (i j : Option ι) :
    0 ≤ cBlockAbsWeight B i j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Absolute weight of a block entry including the Mellin Cauchy inflation. -/
def cBlockEnvWeight {ι : Type} [Fintype ι] (B : CBlock ι) (i j : Option ι) : ℝ :=
  s6ModeInflation B.mode * cBlockAbsWeight B i j

theorem cBlockEnvWeight_nonneg {ι : Type} [Fintype ι] (B : CBlock ι) (i j : Option ι) :
    0 ≤ cBlockEnvWeight B i j :=
  mul_nonneg (s6ModeInflation_nonneg B.mode) (cBlockAbsWeight_nonneg B i j)

/-- Half-integer width factor `(p/π)^{3/2}` of `hermiteSingle6`. -/
def s6Pi32 (p : ℝ) : ℝ := (p / Real.pi) ^ (3 / 2 : ℝ)

theorem s6Pi32_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ s6Pi32 p := by
  unfold s6Pi32
  exact Real.rpow_nonneg (div_nonneg hp Real.pi_pos.le) _

/-- `u`-free part `B` of the C++ envelope: the Hermite contact entries. -/
def s6EnvHermiteContact (cs : ComplexCertSpec) (upper : ℝ) : ℝ :=
  ∑ b : Fin cs.nBE, ∑ i : Fin cs.nE, ∑ k : Fin 7,
    cBlockEnvWeight (cs.E b) (some (i, k)) none * s6Pi32 (cs.p i) *
      (1 + ((3 / 2 : ℝ) * upper) ^ 3) * s6PolyBound k.val

/-- `u`-free part `B` of the C++ envelope: the Yukawa single entries. -/
def s6EnvYukawaContact (cs : ComplexCertSpec) (upper : ℝ) : ℝ :=
  ∑ b : Fin cs.nBY, ∑ i : Fin cs.nY,
    cBlockEnvWeight (cs.Y b) (some i) none * (cs.y i) ^ 2 *
      (1 + ((3 / 2 : ℝ) * upper) ^ 2) / (4 * Real.pi)

/-- `u`-linear part `A` of the C++ envelope: the Hermite–Laguerre pair entries, bounded at the
composite width `min (p_i) (p_j H²)`. -/
def s6EnvHermiteLinear (cs : ComplexCertSpec) (upper : ℝ) : ℝ :=
  ∑ b : Fin cs.nBE, ∑ i : Fin cs.nE, ∑ j : Fin cs.nE, ∑ k : Fin 7, ∑ l : Fin 7,
    cBlockEnvWeight (cs.E b) (some (i, k)) (some (j, l)) *
      s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * upper) ^ 2)) *
        s6PolyBound (k.val + l.val)

/-- `u`-linear part `A` of the C++ envelope: the Yukawa pair entries. -/
def s6EnvYukawaLinear (cs : ComplexCertSpec) (upper : ℝ) : ℝ :=
  ∑ b : Fin cs.nBY, ∑ i : Fin cs.nY, ∑ j : Fin cs.nY,
    cBlockEnvWeight (cs.Y b) (some i) (some j) * cs.y i *
      (cs.y j * ((3 / 2 : ℝ) * upper)) ^ 2 / (4 * Real.pi)

theorem s6EnvHermiteContact_nonneg (cs : ComplexCertSpec) {upper : ℝ} (hupper : 0 ≤ upper) :
    0 ≤ s6EnvHermiteContact cs upper := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  have h1 : 0 ≤ 1 + ((3 / 2 : ℝ) * upper) ^ 3 := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (cBlockEnvWeight_nonneg _ _ _)
    (s6Pi32_nonneg (cs.p_pos i).le)) h1) (s6PolyBound_nonneg _)

theorem s6EnvYukawaContact_nonneg (cs : ComplexCertSpec) {upper : ℝ} (_hupper : 0 ≤ upper) :
    0 ≤ s6EnvYukawaContact cs upper := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => ?_
  have h1 : 0 ≤ 1 + ((3 / 2 : ℝ) * upper) ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ (cs.y i) ^ 2 := sq_nonneg _
  have h3 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (cBlockEnvWeight_nonneg _ _ _) h2) h1) h3

theorem s6EnvHermiteLinear_nonneg (cs : ComplexCertSpec) {upper : ℝ} (_hupper : 0 ≤ upper) :
    0 ≤ s6EnvHermiteLinear cs upper := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => ?_
  refine mul_nonneg (mul_nonneg (cBlockEnvWeight_nonneg _ _ _) ?_) (s6PolyBound_nonneg _)
  exact s6Pi32_nonneg (le_min (cs.p_pos i).le (mul_nonneg (cs.p_pos j).le (sq_nonneg _)))

theorem s6EnvYukawaLinear_nonneg (cs : ComplexCertSpec) {upper : ℝ} (_hupper : 0 ≤ upper) :
    0 ≤ s6EnvYukawaLinear cs upper := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h1 : (0 : ℝ) ≤ (cs.y j * ((3 / 2 : ℝ) * upper)) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (cBlockEnvWeight_nonneg _ _ _) (cs.y_pos i).le) h1) h2

/-- **The analytic envelope of the pole-free scaled residual.**  With `H = (3/2) upper` (the radius
of the temporal disc `|z| ≤ ξ + t_a/2 ≤ H`), `base = H³ + 6H² B` and `slope = α H³ (1+H) + 6H² A`,
where `B` aggregates the `u`-free kernel entries and `A` the `u`-linear ones, both carrying the
Mellin Cauchy inflations `exp(|ω| π/6)` and `exp(β (π/6)²)`.  This is the
`Envelope envelope(double upper)` of `verify_m1_laguerre.cpp:436-464`.

The split between `base` and `slope` follows the `u`-dependence of the kernel entries exactly:
the **Yukawa** contact entries `u · y² e^{-yu}/(4π)` are `u`-free after the scaling by `u`
(hence `base`), while the **Hermite** contact entries `u · hermiteSingle6` carry one power of
`u` from the `u³` weight of the scaled Hermite kernel (hence `slope`, together with all pair
entries).  Splitting them in the other order would put a `u`-dependent term in the `u`-free slot
and break the matching with `s6EnvM` at the upper corner `u = u_d`. -/
def s6EnvOfSpec (cs : ComplexCertSpec) (α upper : ℝ) : S6Env :=
  let H : ℝ := (3 / 2 : ℝ) * upper
  { base := H ^ 3 + 6 * H ^ 2 * s6EnvYukawaContact cs upper
    slope := H ^ 3 * α * (1 + H) +
      6 * H ^ 2 * (s6EnvHermiteContact cs upper + s6EnvHermiteLinear cs upper +
        s6EnvYukawaLinear cs upper) }

theorem s6EnvOfSpec_base_nonneg (cs : ComplexCertSpec) {α upper : ℝ} (hupper : 0 ≤ upper) :
    0 ≤ (s6EnvOfSpec cs α upper).base := by
  have hH : (0 : ℝ) ≤ (3 / 2 : ℝ) * upper := by positivity
  simp only [s6EnvOfSpec]
  refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  exact s6EnvYukawaContact_nonneg cs hupper

theorem s6EnvOfSpec_slope_nonneg (cs : ComplexCertSpec) {α upper : ℝ} (hα : 0 ≤ α)
    (hupper : 0 ≤ upper) : 0 ≤ (s6EnvOfSpec cs α upper).slope := by
  simp only [s6EnvOfSpec]
  refine add_nonneg ?_ (mul_nonneg (by positivity) ?_)
  · have : (0 : ℝ) ≤ (3 / 2 : ℝ) * upper := by positivity
    positivity
  · exact add_nonneg (add_nonneg (s6EnvHermiteContact_nonneg cs hupper)
      (s6EnvHermiteLinear_nonneg cs hupper)) (s6EnvYukawaLinear_nonneg cs hupper)

/-! ### Per-panel physical DCT–Cauchy–envelope–Bernstein interior theorem

The three analytic ingredients are wired together here:

* the **complex-disc holomorphic envelope** `PhysEnvelope` of the pole-free scaled residual on a
  physical panel (the Cauchy radius `r_t = t_a/2` and the radial radius `r_u`, with the panel
  amplitude `s6PanelM`);
* `s6Dct_phys_subbox_bound_proved`, which converts nodal mid-values, a Bernstein box bound and the
  exact DCT-I remainder `s6DctRemainder` into a panel bound;
* the **signed** leaf enclosure `s6Eval z.poly t u + z.rem`.

There is no `[0,1]²` normalisation left: every panel is the physical `[t_a, t_b] × [u_c, u_d]`, the
temporal radius is `s6DctRt t_a = t_a/2`, the radial radius is `s6DctRu conservative r0 u_c`, and the
Bernstein representation is taken on the physical panel through `physDct2InterpMid`. -/

/-- The complex-disc holomorphic envelope of a bivariate amplitude on a physical panel: both
slices extend to discs of radius `rt` (temporal) / `ru` (radial) with the common norm bound `M`. -/
def PhysEnvelope (Ψ : ℝ → ℝ → ℝ) (ta tb uc ud rt ru M : ℝ) : Prop :=
  (∀ u ∈ Set.Icc uc ud, ∃ gt : ℂ → ℂ,
      (∀ t ∈ Set.Icc ta tb, Ψ t u = (gt (t : ℂ)).re) ∧
      (∀ ξ ∈ Set.Icc ta tb, DiffContOnCl ℂ gt (Metric.ball (ξ : ℂ) rt)) ∧
      (∀ ξ ∈ Set.Icc ta tb, ∀ z ∈ Metric.sphere (ξ : ℂ) rt, ‖gt z‖ ≤ M)) ∧
  (∀ i : Fin 17, ∃ gu : ℂ → ℂ,
      (∀ u ∈ Set.Icc uc ud, Ψ (physNode ta tb i) u = (gu (u : ℂ)).re) ∧
      (∀ η ∈ Set.Icc uc ud, DiffContOnCl ℂ gu (Metric.ball (η : ℂ) ru)) ∧
      (∀ η ∈ Set.Icc uc ud, ∀ w ∈ Metric.sphere (η : ℂ) ru, ‖gu w‖ ≤ M))

/-- The panel amplitude of the Cauchy estimate: `s6EnvM` of the spec envelope at the radial upper
corner `ud` and the radial Cauchy radius `s6DctRu conservative r0 uc`. -/
def s6PanelM (cs : ComplexCertSpec) (α upper ud uc r0 : ℝ) (conservative : Bool) : ℝ :=
  s6EnvM (s6EnvOfSpec cs α upper) ud (s6DctRu conservative r0 uc)

theorem bandCheck_tlo_lt {b : S6Band} (h : S6Band.check b = true) : b.tlo < b.thi := by
  unfold S6Band.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- **Per-panel interior enclosure.**  From the holomorphic envelope, the physical DCT–Cauchy
remainder and the Bernstein box bound, the complex residual is dominated on every leaf `(t_a, t_b] ×
(u_c, u_d]` by the leaf's rational enclosure divided by `u`. -/
theorem compactInterior_of_phys_dct (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (h : ℝ → ℝ) (conservative : Bool) (r0 : ℝ)
    (hr0 : 0 < r0)
    (htapos : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ))
    (sd yd ss ys : S6Box → ℝ)
    (hhat1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      sd z * u + yd z ≤ h u)
    (hhat2 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), ss z * (t * u) + ys z ≤ h (t * u))
    (G eps : S6Box → Fin 17 → Fin 17 → ℝ) (heps0 : ∀ z i j, 0 ≤ eps z i j)
    (U : S6Box → ℝ) (σ τ : S6Box → ℝ → ℝ) (m n : ℕ) (cc : S6Box → ℕ → ℕ → ℝ)
    (hU : ∀ z i j, cc z i j ≤ U z)
    (hσ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ σ z θ)
    (hσ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, σ z θ ≤ 1)
    (hτ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ τ z φ)
    (hτ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, τ z φ ≤ 1)
    (hbern : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (G z) t u
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            cc z i j * bernstein1D m i (σ z t) * bernstein1D n j (τ z u))
    (hnoise : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual cs (s.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((sd z * physNode (z.uc : ℝ) (z.ud : ℝ) j + yd z)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (ss z * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + ys z))
        - G z i j| ≤ eps z i j)
    (henv : ∀ b ∈ s.bands, ∀ z ∈ b.boxes,
      PhysEnvelope (complexScaledSmoothResidual cs (s.alpha : ℝ))
        (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ)
        (s6DctRt (z.ta : ℝ)) (s6DctRu conservative r0 (z.uc : ℝ))
        (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative))
    (hclose : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        U z + s6DctRemainder conservative
            (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu conservative r0 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (eps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ)) :
    ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        complexResidual cs (s.alpha : ℝ) h t u ≤ (s6Eval z.poly t u + (z.rem : ℝ)) / u := by
  intro b hb z hz t u h1 h2 h3 h4
  have hbandsall := compactInteriorOK_bands hOK
  rw [List.all_eq_true] at hbandsall
  have hcheck : S6Band.check b = true := hbandsall b hb
  obtain ⟨hvalid, hta, htb, _⟩ := bandCheck_boxes hcheck z hz
  obtain ⟨hta0q, _htabq, huc0q, _hucudq, _hrem0q, _hsignq⟩ := (s6Box_valid_iff z).mp hvalid
  have hta0 : (0 : ℝ) ≤ (z.ta : ℝ) := by exact_mod_cast hta0q
  have huc0 : (0 : ℝ) ≤ (z.uc : ℝ) := by exact_mod_cast huc0q
  have htab : (z.ta : ℝ) < (z.tb : ℝ) := by
    rw [hta, htb]
    exact_mod_cast bandCheck_tlo_lt hcheck
  have hucud : (z.uc : ℝ) < (z.ud : ℝ) := by
    exact_mod_cast (chainCheck_strict (b.boxes.map fun z => (z.uc, z.ud)) 0 b.Uslab
      (bandCheck_chain hcheck) (z.uc, z.ud) (List.mem_map.mpr ⟨z, hz, rfl⟩))
  have ht0 : (0 : ℝ) < t := lt_of_le_of_lt hta0 h1
  have hu0 : (0 : ℝ) < u := lt_of_le_of_lt huc0 h3
  have htb0 : (0 : ℝ) ≤ (z.tb : ℝ) := le_of_lt (lt_of_le_of_lt hta0 htab)
  have hud0 : (0 : ℝ) ≤ (z.ud : ℝ) := le_of_lt (lt_of_le_of_lt huc0 hucud)
  -- radii and amplitude
  have hrt : 0 < s6DctRt (z.ta : ℝ) := by
    rw [s6DctRt_eq]
    exact div_pos (htapos b hb z hz) two_pos
  have hru : 0 < s6DctRu conservative r0 (z.uc : ℝ) := s6DctRu_pos hr0 conservative
  have hα0 : (0 : ℝ) ≤ (s.alpha : ℝ) := by
    have := compactInteriorOK_alpha_pos hOK
    exact_mod_cast this.le
  have hM : 0 ≤ s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative := by
    unfold s6PanelM
    refine s6EnvM_nonneg (s6EnvOfSpec_base_nonneg cs htb0)
      (s6EnvOfSpec_slope_nonneg cs hα0 htb0) ?_
    linarith
  have henvz := henv b hb z hz
  have hsub := s6Dct_phys_subbox_bound_proved conservative htab hucud hrt hru hM
    (complexScaledSmoothResidual cs (s.alpha : ℝ)) henvz.1 henvz.2
    (sd z) (yd z) (ss z) (ys z) (G z) (eps z) (hnoise b hb z hz) (heps0 z)
    (U z) (σ z) (τ z) m n (cc z) (hU z) (hσ0 b hb z hz) (hσ1 b hb z hz) (hτ0 b hb z hz)
    (hτ1 b hb z hz) (hbern b hb z hz)
    ⟨le_of_lt h1, h2⟩ ⟨le_of_lt h3, h4⟩
  have hUbound := hclose b hb z hz t u h1 h2 h3 h4
  have hhat1' := hhat1 b hb z hz u ⟨le_of_lt h3, h4⟩
  have hhat2' := hhat2 b hb z hz t ⟨le_of_lt h1, h2⟩ u ⟨le_of_lt h3, h4⟩
  have ht6 : (0 : ℝ) ≤ t ^ 6 := by positivity
  have hkey : complexScaledSmoothResidual cs (s.alpha : ℝ) t u - h u - t ^ 6 * h (t * u)
      ≤ s6Eval z.poly t u + (z.rem : ℝ) := by
    have hhatle : (sd z * u + yd z) + t ^ 6 * (ss z * (t * u) + ys z) ≤ h u + t ^ 6 * h (t * u) := by
      have := mul_le_mul_of_nonneg_left hhat2' ht6
      linarith
    linarith
  rw [complexResidual_eq_scaled cs _ h ht0 hu0]
  exact div_le_div_of_nonneg_right hkey (le_of_lt hu0)

/-- **Per-band interior soundness from the physical DCT–Cauchy envelope.**  Combining the per-panel
enclosure with the replayed certificate, every band `b` of the certificate satisfies
`complexResidual ≤ 0` on `(b.tlo, b.thi] × (0, b.Uslab]`. -/
theorem compactInterior_sound_of_phys_dct (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (h : ℝ → ℝ) (conservative : Bool) (r0 : ℝ)
    (hr0 : 0 < r0)
    (htapos : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ))
    (sd yd ss ys : S6Box → ℝ)
    (hhat1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      sd z * u + yd z ≤ h u)
    (hhat2 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), ss z * (t * u) + ys z ≤ h (t * u))
    (G eps : S6Box → Fin 17 → Fin 17 → ℝ) (heps0 : ∀ z i j, 0 ≤ eps z i j)
    (U : S6Box → ℝ) (σ τ : S6Box → ℝ → ℝ) (m n : ℕ) (cc : S6Box → ℕ → ℕ → ℝ)
    (hU : ∀ z i j, cc z i j ≤ U z)
    (hσ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ σ z θ)
    (hσ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, σ z θ ≤ 1)
    (hτ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ τ z φ)
    (hτ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, τ z φ ≤ 1)
    (hbern : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (G z) t u
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            cc z i j * bernstein1D m i (σ z t) * bernstein1D n j (τ z u))
    (hnoise : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual cs (s.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((sd z * physNode (z.uc : ℝ) (z.ud : ℝ) j + yd z)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (ss z * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + ys z))
        - G z i j| ≤ eps z i j)
    (henv : ∀ b ∈ s.bands, ∀ z ∈ b.boxes,
      PhysEnvelope (complexScaledSmoothResidual cs (s.alpha : ℝ))
        (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ)
        (s6DctRt (z.ta : ℝ)) (s6DctRu conservative r0 (z.uc : ℝ))
        (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative))
    (hclose : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        U z + s6DctRemainder conservative
            (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu conservative r0 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (eps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ)) :
    ∀ b ∈ s.bands, ∀ t u : ℝ, (b.tlo : ℝ) < t → t ≤ (b.thi : ℝ) → 0 < u →
      u ≤ (b.Uslab : ℝ) → complexResidual cs (s.alpha : ℝ) h t u ≤ 0 := by
  have hbandsall := compactInteriorOK_bands hOK
  rw [List.all_eq_true] at hbandsall
  have hpanel := compactInterior_of_phys_dct cs s hOK h conservative r0 hr0 htapos sd yd ss ys
    hhat1 hhat2 G eps heps0 U σ τ m n cc hU hσ0 hσ1 hτ0 hτ1 hbern hnoise henv hclose
  intro b hb t u h1 h2 h3 h4
  have hcheck : S6Band.check b = true := hbandsall b hb
  obtain ⟨z, hzmem, hz1, hz2⟩ := chainCheck_sound (b.boxes.map fun z => (z.uc, z.ud)) 0 b.Uslab
    (bandCheck_chain hcheck) u (by simpa using h3) h4
  obtain ⟨z', hz'mem, hz'eq⟩ := List.mem_map.mp hzmem
  obtain ⟨hcueq, hudueq⟩ := Prod.mk.inj hz'eq
  have hz1' : (z'.uc : ℝ) < u := by rw [hcueq]; exact hz1
  have hz2' : u ≤ (z'.ud : ℝ) := by rw [hudueq]; exact hz2
  obtain ⟨hvalid, hta', htb', hreplay⟩ := bandCheck_boxes hcheck z' hz'mem
  obtain ⟨hta0q, _, huc0q, _, _, _⟩ := (s6Box_valid_iff z').mp hvalid
  have huc0 : (0 : ℝ) ≤ (z'.uc : ℝ) := by exact_mod_cast huc0q
  have hta0 : (0 : ℝ) ≤ (z'.ta : ℝ) := by exact_mod_cast hta0q
  have hta_t : (z'.ta : ℝ) < t := by rw [hta']; exact h1
  have htb_t : t ≤ (z'.tb : ℝ) := by rw [htb']; exact h2
  have hbound := hpanel b hb z' hz'mem t u hta_t htb_t hz1' hz2'
  have hpoly := s6Eval_le_boxUpper z' hta0 (le_of_lt hta_t) htb_t huc0 (le_of_lt hz1') hz2'
  have hreplay' : s6BoxUpper z' + z'.rem ≤ 0 := by
    unfold replayBox at hreplay
    exact of_decide_eq_true hreplay
  have hsign' : (s6BoxUpper z' : ℝ) + (z'.rem : ℝ) ≤ 0 := by
    have hcast : ((s6BoxUpper z' + z'.rem : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by
      exact_mod_cast hreplay'
    push_cast at hcast
    exact hcast
  have hnum : s6Eval z'.poly t u + (z'.rem : ℝ) ≤ 0 := by linarith
  have hu0' : (0 : ℝ) < u := lt_of_le_of_lt huc0 hz1'
  calc complexResidual cs (s.alpha : ℝ) h t u
      ≤ (s6Eval z'.poly t u + (z'.rem : ℝ)) / u := hbound
    _ ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hu0')
/-! ### The vanishing certificate's scaled residual -/

theorem zeroComplexSpec_scaledKernel (t u : ℝ) :
    complexScaledSmoothKernel zeroComplexSpec t u = 0 := by
  have hE : (∑ i, cBlockReal (zeroComplexSpec.E i)
      (hermiteScaledEntry6 zeroComplexSpec.p) 1 t u) = 0 :=
    Finset.sum_eq_zero fun b _ => Fin.elim0 b
  have hY : (∑ i, cBlockReal (zeroComplexSpec.Y i)
      (yukawaScaledEntry6 zeroComplexSpec.y) 1 t u) = 0 :=
    Finset.sum_eq_zero fun b _ => Fin.elim0 b
  unfold complexScaledSmoothKernel
  rw [hE, hY, add_zero]

theorem zeroComplexSpec_scaledResidual (t u : ℝ) :
    complexScaledSmoothResidual zeroComplexSpec 1 t u = t ^ 3 - t ^ 3 * (1 + t) * u := by
  unfold complexScaledSmoothResidual
  rw [zeroComplexSpec_scaledKernel]
  ring

/-! ### Non-vacuous witnesses -/

/-- Interpolant of the micro leaf: the constant `0`. -/
def microPoly : List S6Term := [{ dt := 0, du := 0, c := 0 }]

/-- Micro leaf: `(1/2, 1] × (0, 1]` with interpolant `0` and remainder enclosure `0`. -/
def microBox : S6Box :=
  { ta := 1 / 2, tb := 1, uc := 0, ud := 1, poly := microPoly, rem := 0 }

/-- Micro temporal band with its own slab cutoff `U_slab = 1`. -/
def microBand : S6Band := { tlo := 1 / 2, thi := 1, Uslab := 1, boxes := [microBox] }

/-- The micro certificate of the compact interior (`α = 1`), with the small-scale and tagged tail
data of `S6SmallScale` / `S6TailSlab`. -/
def microSpec : S6RatSpec :=
  { t0 := 1 / 2, alpha := 1, bands := [microBand], small := microSmall,
    tailSlabs := microTailSlabs }

theorem micro_replayTree : replayTree microSpec = true := by decide +kernel

theorem micro_replayBands : replayBands microSpec = true := by decide +kernel

theorem micro_tailCoverMatches : TailCoverMatchesSpec microSpec := by decide +kernel

theorem micro_compact_ok : CompactInteriorOK microSpec := by decide +kernel

theorem micro_small_ok : SmallScaleOK microSpec.small := by decide +kernel

theorem micro_cover_ok : TailCoverOK microSpec.alpha microSpec.tailSlabs := by decide +kernel

/-- The step profile of the micro instance: `h(u) = 1/2` on `(0, 1]` and `0` beyond. -/
def microH (u : ℝ) : ℝ := if u ≤ 1 then 1 / 2 else 0

theorem microH_nonneg (u : ℝ) : 0 ≤ microH u := by
  unfold microH
  split <;> norm_num

theorem microH_lower {u : ℝ} (h1 : u ≤ 1) : (1 / 2 : ℝ) ≤ microH u := by
  unfold microH
  rw [ite_eq_left h1]

theorem micro_poly_eval (t u : ℝ) : s6Eval microPoly t u = 0 := by
  simp [s6Eval, s6TermEval, microPoly]

/-! ### Slowest-ray witness -/

/-- The slowest-ray step profile. -/
def slowRayH (u : ℝ) : ℝ := if u ≤ 1 / 2 then 501 / 1000 else if u ≤ 1 then 1 / 1000 else 0

theorem slowRayH_nonneg (u : ℝ) : 0 ≤ slowRayH u := by
  unfold slowRayH
  split_ifs <;> norm_num

theorem slowRayH_le_one (u : ℝ) : slowRayH u ≤ 1 := by
  unfold slowRayH
  split_ifs <;> norm_num

/-- The profile is at least its small-scale lower bound `10⁻³` on `(0, 1]`. -/
theorem slowRayH_lower {u : ℝ} (_h0 : 0 < u) (h1 : u ≤ 1) : (1 / 1000 : ℝ) ≤ slowRayH u := by
  unfold slowRayH
  by_cases hA : u ≤ 1 / 2
  · rw [ite_eq_left hA]; norm_num
  · rw [ite_eq_right hA, ite_eq_left h1]

/-- Interior leaf of the slowest-ray certificate. -/
def slowRayInteriorBox : S6Box :=
  { ta := 1 / 16, tb := 1, uc := 0, ud := 1, poly := [], rem := 0 }

/-- Single temporal band of the slowest-ray certificate. -/
def slowRayInteriorBand : S6Band :=
  { tlo := 1 / 16, thi := 1, Uslab := 1, boxes := [slowRayInteriorBox] }

/-- The rational certificate of the slowest-ray instance (`α = 2`, `t₀ = 1/16`). -/
def slowRayRatSpec : S6RatSpec :=
  { t0 := 1 / 16, alpha := 2, bands := [slowRayInteriorBand], small := slowRaySmall,
    tailSlabs := slowRayTailSlabs }

theorem slowRay_replayTree : replayTree slowRayRatSpec = true := by decide +kernel

theorem slowRay_tailCoverMatches : TailCoverMatchesSpec slowRayRatSpec := by decide +kernel

theorem slowRay_compact_ok : CompactInteriorOK slowRayRatSpec := by decide +kernel

theorem slowRay_small_ok : SmallScaleOK slowRayRatSpec.small := by decide +kernel

theorem slowRay_tailSlabs_ok : TailCoverOK 2 slowRayTailSlabs := by decide +kernel

/-! ### The variable-cutoff DCT witness: two bands with cutoffs `1` and `2`

`dctWitnessSpec` is the smallest certificate that exhibits **all** the structures the interior
analysis needs at once:

* two temporal bands, `(1/2, 3/4]` at radial cutoff `1` and `(3/4, 1]` at radial cutoff **`2`**, so
  the per-band doubling `U, 2U` is really exercised and `u` ranges up to `2 > 1`;
* a matching three-slab tagged tail cover with cutoffs `[1, 1, 2]`;
* leaves with a **positive** remainder enclosure `rem = 1/2` accepted by the *signed* replay, so the
  signed box rule is exercised rather than the trivially-zero one. -/

/-- Three-slab cover with per-slab cutoffs `[1, 1, 2]`. -/
def dctWitnessTailSlabs : List TailSlabData :=
  [⟨1, 1, .zeroEndpoint (1 / 2) 0⟩,
   ⟨1, 1, .posEndpoint (1 / 2) (3 / 4) 0⟩,
   ⟨2, 1, .posEndpoint (3 / 4) 1 0⟩]

/-- First witness leaf `(1/2, 3/4] × (0, 1]`: constant interpolant `-1/2`, remainder `1/2`. -/
def dctWitnessBoxLo : S6Box :=
  { ta := 1 / 2, tb := 3 / 4, uc := 0, ud := 1, poly := [{ dt := 0, du := 0, c := -1 / 2 }],
    rem := 1 / 2 }

/-- Second witness leaf `(3/4, 1] × (0, 2]`: radial cutoff `2`. -/
def dctWitnessBoxHi : S6Box :=
  { ta := 3 / 4, tb := 1, uc := 0, ud := 2, poly := [{ dt := 0, du := 0, c := -1 / 2 }],
    rem := 1 / 2 }

/-- Band `(1/2, 3/4]` at radial cutoff `1`. -/
def dctWitnessBandLo : S6Band :=
  { tlo := 1 / 2, thi := 3 / 4, Uslab := 1, boxes := [dctWitnessBoxLo] }

/-- Band `(3/4, 1]` at radial cutoff `2`. -/
def dctWitnessBandHi : S6Band :=
  { tlo := 3 / 4, thi := 1, Uslab := 2, boxes := [dctWitnessBoxHi] }

/-- The variable-cutoff witness certificate. -/
def dctWitnessSpec : S6RatSpec :=
  { t0 := 1 / 2, alpha := 1, bands := [dctWitnessBandLo, dctWitnessBandHi],
    small := microSmall, tailSlabs := dctWitnessTailSlabs }

theorem dctWitness_cover_ok : TailCoverOK 1 dctWitnessTailSlabs := by decide +kernel

theorem dctWitness_tailCoverMatches : TailCoverMatchesSpec dctWitnessSpec := by decide +kernel

theorem dctWitness_compact_ok : CompactInteriorOK dctWitnessSpec := by decide +kernel

theorem dctWitness_both_bands_ok :
    dctWitnessBandLo.check = true ∧ dctWitnessBandHi.check = true := by decide +kernel

/-- The witness really carries the doubling per-band cutoffs `[1, 2]`. -/
theorem dctWitness_cutoffs : dctWitnessSpec.bands.map S6Band.Uslab = [1, 2] := rfl

/-- The second band's radial cutoff exceeds `1`. -/
theorem dctWitness_Uslab_gt_one : (1 : ℚ) < dctWitnessBandHi.Uslab := by decide +kernel

/-- The witness leaf carries a **strictly positive** remainder enclosure. -/
theorem dctWitness_positive_rem : (0 : ℚ) < dctWitnessBoxHi.rem := by decide +kernel

/-- Both witness leaves are accepted by the signed replay even though `rem > 0`. -/
theorem dctWitness_signed_replay :
    S6Box.valid dctWitnessBoxLo = true ∧ S6Box.valid dctWitnessBoxHi = true := by
  decide +kernel

/-- The witness profile: `h ≡ 1` on `[0, 2]`, `0` beyond. -/
def dctWitnessH (u : ℝ) : ℝ := if u ≤ 2 then 1 else 0

theorem dctWitnessH_nonneg (u : ℝ) : 0 ≤ dctWitnessH u := by
  unfold dctWitnessH
  split_ifs <;> norm_num

/-- **The variable-cutoff witness is genuinely sound.**  For the vanishing certificate, the profile
`dctWitnessH` makes the complex residual nonpositive on `(1/2, 1] × (0, 2]`, proved from the
certificate alone. -/
theorem dctWitness_sound :
    ∀ t u : ℝ, (1 / 2 : ℝ) < t → t ≤ 1 → 0 < u → u ≤ 2 →
      complexResidual zeroComplexSpec 1 dctWitnessH t u ≤ 0 := by
  intro t u h1 h2 h3 h4
  have ht0 : (0 : ℝ) < t := by linarith
  rw [complexResidual_eq_scaled zeroComplexSpec 1 dctWitnessH ht0 h3,
    zeroComplexSpec_scaledResidual]
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt h3)
  have hu2 : u ≤ 2 := h4
  have htu2 : t * u ≤ 2 := by nlinarith
  unfold dctWitnessH
  rw [ite_eq_left hu2, ite_eq_left htu2]
  have hA : (0 : ℝ) ≤ t ^ 3 * (1 + t) * u := by positivity
  have hB : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le h2
  have hC : (0 : ℝ) ≤ t ^ 6 := by positivity
  nlinarith

/-! ### The vanishing certificate's analytic envelope, discharged explicitly

For `zeroComplexSpec` the kernel vanishes, so the scaled residual is the polynomial
`t³ - t³(1+t)u`, whose complex extension `z ↦ z³ - z³(1+z)u` is entire.  Its Cauchy bound on the
temporal disc `|z - ξ| ≤ t_a/2` is exactly the C++ envelope value
`H³ + H³(1+H)(u_d + r_u)` with `H = (3/2) t_b`, so `s6EnvOfSpec` is attained rather than merely
dominated.  This discharges the `PhysEnvelope` interface non-vacuously. -/

theorem zeroComplexSpec_envHermiteContact (upper : ℝ) :
    s6EnvHermiteContact zeroComplexSpec upper = 0 := by
  unfold s6EnvHermiteContact
  exact Finset.sum_eq_zero fun b _ => Fin.elim0 b

theorem zeroComplexSpec_envYukawaContact (upper : ℝ) :
    s6EnvYukawaContact zeroComplexSpec upper = 0 := by
  unfold s6EnvYukawaContact
  exact Finset.sum_eq_zero fun b _ => Fin.elim0 b

theorem zeroComplexSpec_envHermiteLinear (upper : ℝ) :
    s6EnvHermiteLinear zeroComplexSpec upper = 0 := by
  unfold s6EnvHermiteLinear
  exact Finset.sum_eq_zero fun b _ => Fin.elim0 b

theorem zeroComplexSpec_envYukawaLinear (upper : ℝ) :
    s6EnvYukawaLinear zeroComplexSpec upper = 0 := by
  unfold s6EnvYukawaLinear
  exact Finset.sum_eq_zero fun b _ => Fin.elim0 b

theorem zeroComplexSpec_s6EnvOfSpec_base (α upper : ℝ) :
    (s6EnvOfSpec zeroComplexSpec α upper).base = ((3 / 2 : ℝ) * upper) ^ 3 := by
  simp only [s6EnvOfSpec, zeroComplexSpec_envHermiteContact, zeroComplexSpec_envYukawaContact,
    add_zero, mul_zero]

theorem zeroComplexSpec_s6EnvOfSpec_slope (α upper : ℝ) :
    (s6EnvOfSpec zeroComplexSpec α upper).slope
      = ((3 / 2 : ℝ) * upper) ^ 3 * α * (1 + (3 / 2 : ℝ) * upper) := by
  simp only [s6EnvOfSpec, zeroComplexSpec_envHermiteContact, zeroComplexSpec_envHermiteLinear,
    zeroComplexSpec_envYukawaLinear, add_zero, mul_zero]

/-- The panel amplitude of the vanishing certificate in closed form. -/
theorem zeroComplexSpec_panelM (upper ud uc r0 : ℝ) (conservative : Bool) :
    s6PanelM zeroComplexSpec 1 upper ud uc r0 conservative
      = ((3 / 2 : ℝ) * upper) ^ 3 +
          ((3 / 2 : ℝ) * upper) ^ 3 * (1 + (3 / 2 : ℝ) * upper) *
            (ud + s6DctRu conservative r0 uc) := by
  unfold s6PanelM s6EnvM
  rw [zeroComplexSpec_s6EnvOfSpec_base, zeroComplexSpec_s6EnvOfSpec_slope]
  ring

/-- **Non-vacuous complex-disc envelope for the vanishing certificate.**  On any physical panel with
`0 ≤ t_a < t_b`, the complex polynomial `z ↦ z³ - z³(1+z)u` extends the scaled residual, is entire,
and obeys the C++ panel bound on the temporal disc `|z - ξ| ≤ t_a/2` and the radial disc
`|w - η| ≤ r_u`. -/
theorem zeroComplexSpec_physEnvelope {ta tb uc ud ru M : ℝ}
    (hta0 : 0 ≤ ta) (htab : ta < tb) (huc0 : 0 ≤ uc) (hru : 0 ≤ ru)
    (hM : ((3 / 2 : ℝ) * tb) ^ 3 +
        ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) ≤ M) :
    PhysEnvelope (complexScaledSmoothResidual zeroComplexSpec 1) ta tb uc ud (s6DctRt ta) ru M := by
  have htb0 : 0 ≤ tb := le_of_lt (lt_of_le_of_lt hta0 htab)
  have hH0 : (0 : ℝ) ≤ (3 / 2 : ℝ) * tb := by positivity
  have htbH : tb ≤ (3 / 2 : ℝ) * tb := by linarith
  constructor
  · intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hu0 : 0 ≤ u := le_trans huc0 hu1
    refine ⟨fun z : ℂ => z ^ 3 - z ^ 3 * (1 + z) * (u : ℂ), ?_, ?_, ?_⟩
    · intro t _
      show complexScaledSmoothResidual zeroComplexSpec 1 t u
        = ((fun z : ℂ => z ^ 3 - z ^ 3 * (1 + z) * (u : ℂ)) ((t : ℂ))).re
      rw [zeroComplexSpec_scaledResidual]
      have hcast : ((fun z : ℂ => z ^ 3 - z ^ 3 * (1 + z) * (u : ℂ)) ((t : ℂ)))
          = ((t ^ 3 - t ^ 3 * (1 + t) * u : ℝ) : ℂ) := by
        show ((t : ℂ) ^ 3 - (t : ℂ) ^ 3 * (1 + (t : ℂ)) * (u : ℂ))
          = ((t ^ 3 - t ^ 3 * (1 + t) * u : ℝ) : ℂ)
        push_cast
        ring
      rw [hcast, Complex.ofReal_re]
    · intro ξ _
      have hd : Differentiable ℂ (fun z : ℂ => z ^ 3 - z ^ 3 * (1 + z) * (u : ℂ)) := by
        have h1 : Differentiable ℂ (fun z : ℂ => z ^ 3) := by fun_prop
        have h2 : Differentiable ℂ (fun z : ℂ => (1 + z)) := by fun_prop
        exact h1.sub ((h1.mul h2).mul_const (u : ℂ))
      exact hd.diffContOnCl
    · intro ξ hξ z hz
      obtain ⟨hξ1, _⟩ := hξ
      have hξ0 : 0 ≤ ξ := le_trans hta0 hξ1
      have hnormξ : ‖((ξ : ℂ))‖ = ξ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hξ0]
      have hzrt : ‖z - (ξ : ℂ)‖ = s6DctRt ta := by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        exact hz
      have hzle : ‖z‖ ≤ (3 / 2 : ℝ) * tb := by
        have h2 := norm_add_le (z - (ξ : ℂ)) ((ξ : ℂ))
        have h3 : z - (ξ : ℂ) + (ξ : ℂ) = z := by ring
        rw [h3] at h2
        rw [hzrt, hnormξ, s6DctRt_eq] at h2
        linarith
      have h1z : ‖z ^ 3‖ ≤ ((3 / 2 : ℝ) * tb) ^ 3 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hzle 3
      have h2z : ‖(1 : ℂ) + z‖ ≤ 1 + (3 / 2 : ℝ) * tb := by
        have h := norm_add_le (1 : ℂ) z
        rw [norm_one] at h
        linarith
      have h3z : ‖(u : ℂ)‖ ≤ ud + ru := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
        linarith
      have hmul : ‖z ^ 3‖ * ‖(1 : ℂ) + z‖ ≤ ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) :=
        mul_le_mul h1z h2z (norm_nonneg _) (by positivity)
      calc ‖z ^ 3 - z ^ 3 * (1 + z) * (u : ℂ)‖
          ≤ ‖z ^ 3‖ + ‖z ^ 3 * (1 + z) * (u : ℂ)‖ := norm_sub_le _ _
        _ = ‖z ^ 3‖ + ‖z ^ 3‖ * ‖(1 : ℂ) + z‖ * ‖(u : ℂ)‖ := by rw [norm_mul, norm_mul]
        _ ≤ ((3 / 2 : ℝ) * tb) ^ 3 +
              ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) :=
            add_le_add h1z (mul_le_mul hmul h3z (norm_nonneg _) (by positivity))
        _ ≤ M := hM
  · intro i
    obtain ⟨ht1, ht2⟩ : physNode ta tb i ∈ Set.Icc ta tb := physNode_mem_Icc htab i
    have ht0 : 0 ≤ physNode ta tb i := le_trans hta0 ht1
    refine ⟨fun w : ℂ => (physNode ta tb i : ℂ) ^ 3
        - (physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * w, ?_, ?_, ?_⟩
    · intro u _
      show complexScaledSmoothResidual zeroComplexSpec 1 (physNode ta tb i) u
        = ((fun w : ℂ => (physNode ta tb i : ℂ) ^ 3
            - (physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * w) ((u : ℂ))).re
      rw [zeroComplexSpec_scaledResidual]
      have hcast : ((fun w : ℂ => (physNode ta tb i : ℂ) ^ 3
            - (physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * w) ((u : ℂ)))
          = (((physNode ta tb i) ^ 3 - (physNode ta tb i) ^ 3
              * (1 + physNode ta tb i) * u : ℝ) : ℂ) := by
        show ((physNode ta tb i : ℂ) ^ 3
            - (physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * (u : ℂ))
          = (((physNode ta tb i) ^ 3 - (physNode ta tb i) ^ 3
              * (1 + physNode ta tb i) * u : ℝ) : ℂ)
        push_cast
        ring
      rw [hcast, Complex.ofReal_re]
    · intro η _
      have hd : Differentiable ℂ (fun w : ℂ => (physNode ta tb i : ℂ) ^ 3
          - (physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * w) := by
        fun_prop
      exact hd.diffContOnCl
    · intro η hη w hw
      obtain ⟨hη1, _⟩ := hη
      have hη0 : 0 ≤ η := le_trans huc0 hη1
      have hnormη : ‖((η : ℂ))‖ = η := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
      have hwrt : ‖w - (η : ℂ)‖ = ru := by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        exact hw
      have hwle : ‖w‖ ≤ ud + ru := by
        have h2 := norm_add_le (w - (η : ℂ)) ((η : ℂ))
        have h3 : w - (η : ℂ) + (η : ℂ) = w := by ring
        rw [h3] at h2
        rw [hwrt, hnormη] at h2
        linarith
      have hnormt3 : ‖(physNode ta tb i : ℂ) ^ 3‖ = (physNode ta tb i) ^ 3 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hnorm1t : ‖(1 : ℂ) + (physNode ta tb i : ℂ)‖ = 1 + physNode ta tb i := by
        have he : (1 : ℂ) + (physNode ta tb i : ℂ) = ((1 + physNode ta tb i : ℝ) : ℂ) := by
          push_cast
          ring
        rw [he, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + physNode ta tb i)]
      have ht3 : (physNode ta tb i) ^ 3 ≤ ((3 / 2 : ℝ) * tb) ^ 3 :=
        pow_le_pow_left₀ ht0 (by linarith) 3
      have ht1' : 1 + physNode ta tb i ≤ 1 + (3 / 2 : ℝ) * tb := by linarith
      calc ‖(physNode ta tb i : ℂ) ^ 3
            - (physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * w‖
          ≤ ‖(physNode ta tb i : ℂ) ^ 3‖
              + ‖(physNode ta tb i : ℂ) ^ 3 * (1 + (physNode ta tb i : ℂ)) * w‖ :=
            norm_sub_le _ _
        _ = (physNode ta tb i) ^ 3
              + (physNode ta tb i) ^ 3 * (1 + physNode ta tb i) * ‖w‖ := by
            rw [norm_mul, norm_mul, hnormt3, hnorm1t]
        _ ≤ ((3 / 2 : ℝ) * tb) ^ 3 +
              ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) := by
            have hmul : (physNode ta tb i) ^ 3 * (1 + physNode ta tb i)
                ≤ ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) :=
              mul_le_mul ht3 ht1' (by linarith : (0 : ℝ) ≤ 1 + physNode ta tb i)
                (by positivity)
            exact add_le_add ht3 (mul_le_mul hmul hwle (norm_nonneg _) (by positivity))
        _ ≤ M := hM

/-! ### Discharging the witness through the analytic interior theorem

`dctWitness_sound` above proves the variable-cutoff witness is sound by direct algebra.  The same
statement is re-derived here through `compactInterior_sound_of_phys_dct`, so that the analytic
interior path carries a *complete*, hypothesis-free instance: the complex-disc envelope comes from
`zeroComplexSpec_physEnvelope`, the Bernstein box data from an exact `ring` identity, and the DCT–I
remainder from the panel geometry.

The Bernstein identity is stated on the *clamped* panel coordinate `s6Clamp`.  The interpolation
identity `physDct2InterpMid … = F (s6Clamp …) (s6Clamp …)` holds for **every** real `t, u` — the
DCT–I cardinal functions reproduce any polynomial of degree `≤ 16` at `cos (arccos ·)` even off the
panel — so a Bernstein representation is only constrained on the range of the clamped coordinate,
which is exactly the panel.  That slack is what lets the coefficients be shifted below zero by a
multiple of `(s - t_a)(s - t_b)` while leaving the interpolant on the panel untouched. -/

/-- Clamped panel coordinate: `affineMap a b` applied to `cos (arccos ·)`.  This is the argument the
physical cardinal functions actually evaluate, it lies in `[a, b]` for **every** real input, and on
the panel it is the identity. -/
def s6Clamp (a b x : ℝ) : ℝ := affineMap a b (Real.cos (Real.arccos (invAffineMap a b x)))

theorem s6Clamp_mem_Icc {a b : ℝ} (hab : a < b) (x : ℝ) : s6Clamp a b x ∈ Set.Icc a b :=
  affineMap_mem_Icc hab ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem s6Clamp_eq_self {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    s6Clamp a b x = x := by
  unfold s6Clamp
  rw [Real.cos_arccos (invAffineMap_mem_Icc hab hx).1 (invAffineMap_mem_Icc hab hx).2,
    affineMap_invAffineMap hab]

theorem physDct1Interp_add (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    physDct1Interp a b (fun y => f y + g y) x = physDct1Interp a b f x + physDct1Interp a b g x := by
  unfold physDct1Interp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem physDct1Interp_smul (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    physDct1Interp a b (fun y => c * f y) x = c * physDct1Interp a b f x := by
  unfold physDct1Interp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Off-panel exact reproduction.**  Unlike `physDct1Interp_poly_exact`, this holds at *every*
real point: the panel coordinate is the clamped one. -/
theorem physDct1Interp_poly_exact_all {a b : ℝ} {P : Polynomial ℝ} (hP : P.natDegree ≤ 16)
    (x : ℝ) : physDct1Interp a b (fun y => P.eval y) x = P.eval (s6Clamp a b x) := by
  have hdeg : (P.comp (affinePoly a b)).natDegree ≤ 16 := by
    calc (P.comp (affinePoly a b)).natDegree
        ≤ P.natDegree * (affinePoly a b).natDegree := Polynomial.natDegree_comp_le
      _ ≤ 16 * 1 := Nat.mul_le_mul hP (affinePoly_natDegree_le a b)
      _ = 16 := by norm_num
  have hfun : (fun y : ℝ => P.eval (affineMap a b y))
      = (fun y => (P.comp (affinePoly a b)).eval y) := by
    funext y
    rw [Polynomial.eval_comp, affinePoly_eval]
  unfold s6Clamp
  rw [physDct1Interp_eq_dct1Interp, hfun,
    dct1Interp_poly_exact hdeg (Real.arccos (invAffineMap a b x))]
  rw [Polynomial.eval_comp, affinePoly_eval]

theorem physDct1Interp_monomial {a b : ℝ} {k : ℕ} (hk : k ≤ 16) (x : ℝ) :
    physDct1Interp a b (fun y => y ^ k) x = (s6Clamp a b x) ^ k := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℝ).natDegree ≤ 16 := by
    rw [Polynomial.natDegree_X_pow]; exact hk
  have h := physDct1Interp_poly_exact_all (a := a) (b := b) (P := Polynomial.X ^ k) hdeg x
  simpa using h

theorem physDct1Interp_const {a b : ℝ} (c : ℝ) (x : ℝ) :
    physDct1Interp a b (fun _ => c) x = c := by
  have hdeg : (Polynomial.C c : Polynomial ℝ).natDegree ≤ 16 := by
    rw [Polynomial.natDegree_C]; norm_num
  have h := physDct1Interp_poly_exact_all (a := a) (b := b) (P := Polynomial.C c) hdeg x
  simpa using h

/-- The witness amplitude: the scaled residual of the vanishing certificate minus the affine hat
`1 + t⁶`. -/
def dctWitnessF (t u : ℝ) : ℝ := t ^ 3 - t ^ 3 * (1 + t) * u - 1 - t ^ 6

theorem dctWitnessF_hat (t u : ℝ) :
    complexScaledSmoothResidual zeroComplexSpec 1 t u - (1 + t ^ 6) = dctWitnessF t u := by
  rw [zeroComplexSpec_scaledResidual]
  unfold dctWitnessF
  ring

theorem dctWitnessF_row {uc ud c u : ℝ} :
    physDct1Interp uc ud (fun y => dctWitnessF c y) u = dctWitnessF c (s6Clamp uc ud u) := by
  have hfun : (fun y : ℝ => dctWitnessF c y)
      = (fun y => (Polynomial.C (c ^ 3 - 1 - c ^ 6)
          + Polynomial.C (-(c ^ 3 + c ^ 4)) * Polynomial.X : Polynomial ℝ).eval y) := by
    funext y
    simp
    unfold dctWitnessF
    ring
  rw [hfun, physDct1Interp_poly_exact_all (a := uc) (b := ud) (by compute_degree!) u]
  simp
  unfold dctWitnessF
  ring

theorem dctWitnessF_col {ta tb c t : ℝ} :
    physDct1Interp ta tb (fun y => dctWitnessF y c) t = dctWitnessF (s6Clamp ta tb t) c := by
  have hfun : (fun y : ℝ => dctWitnessF y c)
      = (fun y => (Polynomial.X ^ 3 - Polynomial.C c * (Polynomial.X ^ 3 * (1 + Polynomial.X))
          - 1 - Polynomial.X ^ 6 : Polynomial ℝ).eval y) := by
    funext y
    simp
    unfold dctWitnessF
    ring
  rw [hfun, physDct1Interp_poly_exact_all (a := ta) (b := tb) (by compute_degree!) t]
  simp
  unfold dctWitnessF
  ring

/-- Nodal values of the witness amplitude on a physical panel. -/
def dctWitnessG (ta tb uc ud : ℝ) (i j : Fin 17) : ℝ :=
  dctWitnessF (physNode ta tb i) (physNode uc ud j)

/-- **Exact reproduction of the witness amplitude on every real pair.**  The tensor DCT–I
interpolant of the nodal values equals the amplitude at the *clamped* coordinates, with no
restriction to the panel. -/
theorem dctWitness_interp_all (ta tb uc ud : ℝ) (t u : ℝ) :
    physDct2InterpMid ta tb uc ud (dctWitnessG ta tb uc ud) t u
      = dctWitnessF (s6Clamp ta tb t) (s6Clamp uc ud u) := by
  have hrow : ∀ i : Fin 17,
      (∑ j : Fin 17, physDct1Lagrange uc ud j u * dctWitnessG ta tb uc ud i j)
        = dctWitnessF (physNode ta tb i) (s6Clamp uc ud u) := by
    intro i
    have h := dctWitnessF_row (uc := uc) (ud := ud) (c := physNode ta tb i) (u := u)
    simpa [physDct1Interp, dctWitnessG] using h
  refine Eq.trans ?_ (dctWitnessF_col (ta := ta) (tb := tb)
    (c := s6Clamp uc ud u) (t := t))
  unfold physDct2InterpMid physDct1Interp
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : (∑ j : Fin 17, physDct1Lagrange ta tb i t * physDct1Lagrange uc ud j u
        * dctWitnessG ta tb uc ud i j)
      = physDct1Lagrange ta tb i t
        * ∑ j : Fin 17, physDct1Lagrange uc ud j u * dctWitnessG ta tb uc ud i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, hrow i]

/-! #### Degree-16 Bernstein data of the witness panels

The witness amplitude `F (s, v) = (s³ - 1 - s⁶) + v · (-(s³ + s⁴))` is affine in `v`, so its
degree-`(16, 16)` tensor Bernstein coefficients are the degree-16 elevations of the two rows,
blended by the `v`-weights `(1 - j/16, j/16)`:

`cc i j = F₀ i + u_d · (j/16) · F₁ i`.

Because `F₁ i ≤ 0` for every `i` and `u_d ≥ 0`, every coefficient is at most `max F₀ = -197/280`,
which is what leaves room for the strictly positive DCT–I remainder.  Elevating to degree 16 is
essential: in the degree-6 row of `F₁` the coefficients at `i = 0, 1, 2` vanish exactly (`s³ + s⁴`
has a third-order zero at `s = 0`), so the degree-6 choice would force the Bernstein level `U` to
be nonnegative and leave no slack at all. -/

/-- `u`-free degree-16 Bernstein row: the elevation of `s³ - 1 - s⁶`. -/
def dctWitnessF0 (i : ℕ) : ℝ :=
  ((i * (i - 1) * (i - 2) : ℕ) : ℝ) / 3360
    - ((i * (i - 1) * (i - 2) * (i - 3) * (i - 4) * (i - 5) : ℕ) : ℝ) / 5765760 - 1

/-- `u`-linear degree-16 Bernstein row: the elevation of `-(s³ + s⁴)`. -/
def dctWitnessF1 (i : ℕ) : ℝ :=
  -((((i * (i - 1) * (i - 2) : ℕ) : ℝ) / 3360
    + ((i * (i - 1) * (i - 2) * (i - 3) : ℕ) : ℝ) / 43680))

theorem dctWitnessF1_nonpos (i : ℕ) : dctWitnessF1 i ≤ 0 := by
  unfold dctWitnessF1
  have h1 : (0 : ℝ) ≤ ((i * (i - 1) * (i - 2) : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ((i * (i - 1) * (i - 2) * (i - 3) : ℕ) : ℝ) := by positivity
  linarith

theorem dctWitnessF0_row (s : ℝ) :
    (∑ i ∈ Finset.range 17, dctWitnessF0 i * bernstein1D 16 i s) = s ^ 3 - 1 - s ^ 6 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [dctWitnessF0, bernstein1D, Nat.choose]
  ring

theorem dctWitnessF1_row (s : ℝ) :
    (∑ i ∈ Finset.range 17, dctWitnessF1 i * bernstein1D 16 i s) = -(s ^ 3 + s ^ 4) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [dctWitnessF1, bernstein1D, Nat.choose]
  ring

theorem dctWitness_row_sum (r : ℝ) :
    (∑ j ∈ Finset.range 17, bernstein1D 16 j r) = 1 := bernstein1D_sum_eq_one 16 r

theorem dctWitness_row_moment (r : ℝ) :
    (∑ j ∈ Finset.range 17, ((j : ℝ) / 16) * bernstein1D 16 j r) = r := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [bernstein1D, Nat.choose]
  ring

/-- Bernstein coefficients of the witness amplitude on a panel of radial cutoff `ud`. -/
def dctWitnessW (ud : ℝ) (i j : ℕ) : ℝ :=
  dctWitnessF0 i + ud * ((j : ℝ) / 16) * dctWitnessF1 i

/-- The uniform Bernstein level of the witness panels. -/
def dctWitnessU : ℝ := -(197 / 280)

theorem dctWitnessF0_le (i : ℕ) (hi : i ≤ 16) : dctWitnessF0 i ≤ dctWitnessU := by
  interval_cases i <;> norm_num [dctWitnessF0, dctWitnessU]

/-- The `S6Box`-indexed Bernstein coefficient of the witness.  It is clamped to `-1` off the
`17 × 17` grid and for nonpositive radial cutoffs, so that the coefficient bound holds for
**every** box and **every** index pair. -/
def dctWitnessCc (z : S6Box) (i j : ℕ) : ℝ :=
  if i ≤ 16 ∧ j ≤ 16 ∧ 0 ≤ z.ud then dctWitnessW (z.ud : ℝ) i j else -1

theorem dctWitnessCc_le (z : S6Box) (i j : ℕ) : dctWitnessCc z i j ≤ dctWitnessU := by
  unfold dctWitnessCc
  by_cases h : i ≤ 16 ∧ j ≤ 16 ∧ 0 ≤ z.ud
  · rw [ite_eq_left h]
    obtain ⟨hi, _hj, hud⟩ := h
    unfold dctWitnessW
    have h1 : dctWitnessF1 i ≤ 0 := dctWitnessF1_nonpos i
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / 16 := by positivity
    have hud' : (0 : ℝ) ≤ (z.ud : ℝ) := by exact_mod_cast hud
    have hprod : (0 : ℝ) ≤ (z.ud : ℝ) * ((j : ℝ) / 16) := mul_nonneg hud' hj0
    have hneg : (z.ud : ℝ) * ((j : ℝ) / 16) * dctWitnessF1 i ≤ 0 := by nlinarith
    have hbase := dctWitnessF0_le i hi
    linarith
  · rw [ite_eq_right h]
    norm_num [dctWitnessU]

/-- **The witness Bernstein identity.**  On the degree-`16 × 16` tensor basis, the witness
amplitude at `(s, u_d · r)` is the Bernstein form of the coefficients `dctWitnessW u_d`. -/
theorem dctWitnessW_bern (ud s r : ℝ) :
    (∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
        dctWitnessW ud i j * bernstein1D 16 i s * bernstein1D 16 j r)
      = dctWitnessF s (ud * r) := by
  have h0 := dctWitnessF0_row s
  have h1 := dctWitnessF1_row s
  have hm0 := dctWitness_row_sum r
  have hm1 := dctWitness_row_moment r
  have e1 : (∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
        dctWitnessF0 i * bernstein1D 16 i s * bernstein1D 16 j r)
      = (∑ i ∈ Finset.range 17, dctWitnessF0 i * bernstein1D 16 i s)
        * (∑ j ∈ Finset.range 17, bernstein1D 16 j r) := by
    rw [Finset.sum_mul_sum]
  have e2 : (∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
        ud * ((j : ℝ) / 16) * dctWitnessF1 i * bernstein1D 16 i s * bernstein1D 16 j r)
      = ud * ((∑ i ∈ Finset.range 17, dctWitnessF1 i * bernstein1D 16 i s)
        * (∑ j ∈ Finset.range 17, ((j : ℝ) / 16) * bernstein1D 16 j r)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have esplit : (∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
        dctWitnessW ud i j * bernstein1D 16 i s * bernstein1D 16 j r)
      = (∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
          dctWitnessF0 i * bernstein1D 16 i s * bernstein1D 16 j r)
        + (∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
          ud * ((j : ℝ) / 16) * dctWitnessF1 i * bernstein1D 16 i s
            * bernstein1D 16 j r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold dctWitnessW; ring
  rw [esplit, e1, e2, h0, h1, hm0, hm1]
  unfold dctWitnessF
  ring

/-! #### The variable-cutoff witness instantiated through the analytic interior theorem -/

/-- Clamped temporal Bernstein coordinate of a leaf. -/
def dctWitnessSigma (z : S6Box) (t : ℝ) : ℝ := s6Clamp (z.ta : ℝ) (z.tb : ℝ) t

/-- Normalised clamped radial Bernstein coordinate of a leaf. -/
def dctWitnessTau (z : S6Box) (u : ℝ) : ℝ :=
  (s6Clamp (z.uc : ℝ) (z.ud : ℝ) u - (z.uc : ℝ)) / ((z.ud : ℝ) - (z.uc : ℝ))

/-- The interpolant matches the amplitude exactly at the nodes, so the nodal perturbation vanishes. -/
def dctWitnessEps (_ : S6Box) (_ _ : Fin 17) : ℝ := 0

/-- Nodal values of the witness amplitude on a leaf. -/
def dctWitnessGz (z : S6Box) : Fin 17 → Fin 17 → ℝ :=
  dctWitnessG (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ)

theorem dctWitnessH_eq_one {u : ℝ} (hu : u ≤ 2) : dctWitnessH u = 1 := by
  unfold dctWitnessH
  rw [ite_eq_left hu]

theorem dctWitnessTau_mem {c d : ℝ} (hcd : c < d) (u : ℝ) :
    (s6Clamp c d u - c) / (d - c) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := s6Clamp_mem_Icc hcd u
  have hpos : (0 : ℝ) < d - c := by linarith
  constructor
  · rw [le_div_iff₀ hpos]
    linarith [h.1]
  · rw [div_le_iff₀ hpos]
    linarith [h.2]

/-- The two witness leaves are the only leaves of the certificate. -/
theorem dctWitness_boxes {b : S6Band} (hb : b ∈ dctWitnessSpec.bands) {z : S6Box}
    (hz : z ∈ b.boxes) : z = dctWitnessBoxLo ∨ z = dctWitnessBoxHi := by
  simp only [dctWitnessSpec, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · left
    simpa [dctWitnessBandLo] using hz
  · right
    simpa [dctWitnessBandHi] using hz

theorem dctWitnessBern_lo (t u : ℝ) :
    physDct2InterpMid (1 / 2) (3 / 4) 0 1 (dctWitnessG (1 / 2) (3 / 4) 0 1) t u
      = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
          dctWitnessW 1 i j * bernstein1D 16 i (s6Clamp (1 / 2) (3 / 4) t)
            * bernstein1D 16 j ((s6Clamp 0 1 u - 0) / (1 - 0)) := by
  rw [dctWitness_interp_all, dctWitnessW_bern]
  congr 1
  ring

theorem dctWitnessBern_hi (t u : ℝ) :
    physDct2InterpMid (3 / 4) 1 0 2 (dctWitnessG (3 / 4) 1 0 2) t u
      = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
          dctWitnessW 2 i j * bernstein1D 16 i (s6Clamp (3 / 4) 1 t)
            * bernstein1D 16 j ((s6Clamp 0 2 u - 0) / (2 - 0)) := by
  rw [dctWitness_interp_all, dctWitnessW_bern]
  congr 1
  ring

theorem dctWitnessBoxLo_rem :
    s6DctRemainder true (s6PanelM zeroComplexSpec 1 (3 / 4) 1 0 1 true) (1 / 4) (1 / 4) 1 1 0
      ≤ 197 / 280 := by
  rw [s6DctRemainder_cons, zeroComplexSpec_panelM, s6DctRu_cons]
  norm_num

theorem dctWitnessBoxHi_rem :
    s6DctRemainder true (s6PanelM zeroComplexSpec 1 1 2 0 1 true) (1 / 4) (3 / 8) 2 1 0
      ≤ 197 / 280 := by
  rw [s6DctRemainder_cons, zeroComplexSpec_panelM, s6DctRu_cons]
  norm_num

/-- **Concrete DCT–I remainder slack of the lower leaf.** -/
theorem dctWitnessClose_lo (t u : ℝ) :
    dctWitnessU +
      s6DctRemainder true
        (s6PanelM zeroComplexSpec ((dctWitnessSpec.alpha : ℚ) : ℝ) ((dctWitnessBoxLo.tb : ℚ) : ℝ)
          ((dctWitnessBoxLo.ud : ℚ) : ℝ) ((dctWitnessBoxLo.uc : ℚ) : ℝ) 1 true)
        (((dctWitnessBoxLo.tb : ℚ) : ℝ) - ((dctWitnessBoxLo.ta : ℚ) : ℝ))
        (s6DctRt ((dctWitnessBoxLo.ta : ℚ) : ℝ))
        (((dctWitnessBoxLo.ud : ℚ) : ℝ) - ((dctWitnessBoxLo.uc : ℚ) : ℝ))
        (s6DctRu true 1 ((dctWitnessBoxLo.uc : ℚ) : ℝ))
        (∑ i : Fin 17, ∑ j : Fin 17, (dctWitnessEps dctWitnessBoxLo i j) ^ 2)
      ≤ s6Eval dctWitnessBoxLo.poly t u + (dctWitnessBoxLo.rem : ℝ) := by
  simp only [dctWitnessBoxLo, dctWitnessSpec, dctWitnessU, dctWitnessEps, s6Eval, s6TermEval,
    s6DctRt_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  have hunc : (∑ i : Fin 17, ∑ j : Fin 17, (0 : ℝ) ^ 2) = 0 := by simp
  rw [hunc, s6DctRemainder_cons, zeroComplexSpec_panelM, s6DctRu_cons, Real.sqrt_zero]
  simp only [pow_zero, mul_one, add_zero]
  norm_num

/-- **Concrete DCT–I remainder slack of the upper leaf.** -/
theorem dctWitnessClose_hi (t u : ℝ) :
    dctWitnessU +
      s6DctRemainder true
        (s6PanelM zeroComplexSpec ((dctWitnessSpec.alpha : ℚ) : ℝ) ((dctWitnessBoxHi.tb : ℚ) : ℝ)
          ((dctWitnessBoxHi.ud : ℚ) : ℝ) ((dctWitnessBoxHi.uc : ℚ) : ℝ) 1 true)
        (((dctWitnessBoxHi.tb : ℚ) : ℝ) - ((dctWitnessBoxHi.ta : ℚ) : ℝ))
        (s6DctRt ((dctWitnessBoxHi.ta : ℚ) : ℝ))
        (((dctWitnessBoxHi.ud : ℚ) : ℝ) - ((dctWitnessBoxHi.uc : ℚ) : ℝ))
        (s6DctRu true 1 ((dctWitnessBoxHi.uc : ℚ) : ℝ))
        (∑ i : Fin 17, ∑ j : Fin 17, (dctWitnessEps dctWitnessBoxHi i j) ^ 2)
      ≤ s6Eval dctWitnessBoxHi.poly t u + (dctWitnessBoxHi.rem : ℝ) := by
  simp only [dctWitnessBoxHi, dctWitnessSpec, dctWitnessU, dctWitnessEps, s6Eval, s6TermEval,
    s6DctRt_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  have hunc : (∑ i : Fin 17, ∑ j : Fin 17, (0 : ℝ) ^ 2) = 0 := by simp
  rw [hunc, s6DctRemainder_cons, zeroComplexSpec_panelM, s6DctRu_cons, Real.sqrt_zero]
  simp only [pow_zero, mul_one, add_zero]
  norm_num

/-- **The variable-cutoff witness is sound through the analytic interior theorem.**

An unconditional invocation of `compactInterior_sound_of_phys_dct` on `dctWitnessSpec`: no
hypothesis survives, the complex-disc envelope comes from `zeroComplexSpec_physEnvelope`, the
Bernstein data from `dctWitnessBern_lo` / `dctWitnessBern_hi`, and the DCT–I remainder from
`dctWitnessBoxLo_rem` / `dctWitnessBoxHi_rem`.  The band `(1/2, 3/4]` carries cutoff `1`, so the
strip `(1/2, 3/4] × (1, 2]` is outside both bands; there the residual is nonpositive for a
structural reason (`u ≥ 1` and `t > 0` already give `t³ - t³(1+t)u - 1 - t⁶ ≤ -1`), and that step is
the only part not carried by the certificate. -/
theorem dctWitness_sound_via_phys_dct :
    ∀ t u : ℝ, (1 / 2 : ℝ) < t → t ≤ 1 → 0 < u → u ≤ 2 →
      complexResidual zeroComplexSpec 1 dctWitnessH t u ≤ 0 := by
  have hband := compactInterior_sound_of_phys_dct zeroComplexSpec dctWitnessSpec
    dctWitness_compact_ok dctWitnessH true 1 one_pos
    (by
      intro b hb z hz
      rcases dctWitness_boxes hb hz with rfl | rfl <;>
        norm_num [dctWitnessBoxLo, dctWitnessBoxHi])
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (by
      intro b hb z hz u hu
      have hud : (z.ud : ℝ) ≤ 2 := by
        rcases dctWitness_boxes hb hz with rfl | rfl <;>
          norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
      rw [dctWitnessH_eq_one (le_trans hu.2 hud)]
      norm_num)
    (by
      intro b hb z hz t ht u hu
      have htb : (z.tb : ℝ) ≤ 1 := by
        rcases dctWitness_boxes hb hz with rfl | rfl <;>
          norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
      have hud : (z.ud : ℝ) ≤ 2 := by
        rcases dctWitness_boxes hb hz with rfl | rfl <;>
          norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
      have hta0 : (0 : ℝ) ≤ (z.ta : ℝ) := by
        rcases dctWitness_boxes hb hz with rfl | rfl <;>
          norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
      have huc0 : (0 : ℝ) ≤ (z.uc : ℝ) := by
        rcases dctWitness_boxes hb hz with rfl | rfl <;>
          norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
      have ht1 : t ≤ 1 := le_trans ht.2 htb
      have ht0 : (0 : ℝ) ≤ t := le_trans hta0 ht.1
      rw [dctWitnessH_eq_one (by nlinarith [hu.2, hud, ht1, ht0])]
      norm_num)
    dctWitnessGz dctWitnessEps
    (by intro z i j; simp [dctWitnessEps])
    (fun _ => dctWitnessU) dctWitnessSigma dctWitnessTau 16 16 dctWitnessCc
    (fun z i j => dctWitnessCc_le z i j)
    (by
      intro b hb z hz θ
      rcases dctWitness_boxes hb hz with rfl | rfl
      · have h := (s6Clamp_mem_Icc (a := (1 / 2 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) θ).1
        have h' : (0 : ℝ) ≤ s6Clamp (1 / 2 : ℝ) (3 / 4 : ℝ) θ := by linarith
        simpa [dctWitnessSigma, dctWitnessBoxLo] using h'
      · have h := (s6Clamp_mem_Icc (a := (3 / 4 : ℝ)) (b := (1 : ℝ)) (by norm_num) θ).1
        have h' : (0 : ℝ) ≤ s6Clamp (3 / 4 : ℝ) (1 : ℝ) θ := by linarith
        simpa [dctWitnessSigma, dctWitnessBoxHi] using h')
    (by
      intro b hb z hz θ
      rcases dctWitness_boxes hb hz with rfl | rfl
      · have h := (s6Clamp_mem_Icc (a := (1 / 2 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) θ).2
        have h' : s6Clamp (1 / 2 : ℝ) (3 / 4 : ℝ) θ ≤ 1 := by linarith
        simpa [dctWitnessSigma, dctWitnessBoxLo] using h'
      · have h := (s6Clamp_mem_Icc (a := (3 / 4 : ℝ)) (b := (1 : ℝ)) (by norm_num) θ).2
        have h' : s6Clamp (3 / 4 : ℝ) (1 : ℝ) θ ≤ 1 := by linarith
        simpa [dctWitnessSigma, dctWitnessBoxHi] using h')
    (by
      intro b hb z hz φ
      rcases dctWitness_boxes hb hz with rfl | rfl
      · simpa [dctWitnessTau, dctWitnessBoxLo] using
          (dctWitnessTau_mem (c := (0 : ℝ)) (d := (1 : ℝ)) (by norm_num) φ).1
      · simpa [dctWitnessTau, dctWitnessBoxHi] using
          (dctWitnessTau_mem (c := (0 : ℝ)) (d := (2 : ℝ)) (by norm_num) φ).1)
    (by
      intro b hb z hz φ
      rcases dctWitness_boxes hb hz with rfl | rfl
      · simpa [dctWitnessTau, dctWitnessBoxLo] using
          (dctWitnessTau_mem (c := (0 : ℝ)) (d := (1 : ℝ)) (by norm_num) φ).2
      · simpa [dctWitnessTau, dctWitnessBoxHi] using
          (dctWitnessTau_mem (c := (0 : ℝ)) (d := (2 : ℝ)) (by norm_num) φ).2)
    (by
      intro b hb z hz t u
      rcases dctWitness_boxes hb hz with rfl | rfl
      · have h := dctWitnessBern_lo t u
        have hgoal : physDct2InterpMid ((dctWitnessBoxLo.ta : ℚ) : ℝ) ((dctWitnessBoxLo.tb : ℚ) : ℝ)
              ((dctWitnessBoxLo.uc : ℚ) : ℝ) ((dctWitnessBoxLo.ud : ℚ) : ℝ)
              (dctWitnessGz dctWitnessBoxLo) t u
            = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
                dctWitnessCc dctWitnessBoxLo i j * bernstein1D 16 i (dctWitnessSigma dctWitnessBoxLo t)
                  * bernstein1D 16 j (dctWitnessTau dctWitnessBoxLo u) := by
          rw [show physDct2InterpMid ((dctWitnessBoxLo.ta : ℚ) : ℝ) ((dctWitnessBoxLo.tb : ℚ) : ℝ)
                ((dctWitnessBoxLo.uc : ℚ) : ℝ) ((dctWitnessBoxLo.ud : ℚ) : ℝ)
                (dctWitnessGz dctWitnessBoxLo)
              = physDct2InterpMid (1 / 2) (3 / 4) 0 1 (dctWitnessG (1 / 2) (3 / 4) 0 1) from by
            funext t u
            norm_num [dctWitnessBoxLo, dctWitnessGz]]
          rw [h]
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          have hi' : i ≤ 16 := by have := Finset.mem_range.mp hi; omega
          have hj' : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
          have hcc : dctWitnessCc dctWitnessBoxLo i j = dctWitnessW 1 i j := by
            unfold dctWitnessCc dctWitnessW
            rw [ite_eq_left (show i ≤ 16 ∧ j ≤ 16 ∧ 0 ≤ dctWitnessBoxLo.ud from
              ⟨hi', hj', by norm_num [dctWitnessBoxLo]⟩)]
            norm_num [dctWitnessBoxLo]
          have hσ : dctWitnessSigma dctWitnessBoxLo t = s6Clamp (1 / 2) (3 / 4) t := by
            unfold dctWitnessSigma
            norm_num [dctWitnessBoxLo]
          have hτ : dctWitnessTau dctWitnessBoxLo u = (s6Clamp 0 1 u - 0) / (1 - 0) := by
            unfold dctWitnessTau
            norm_num [dctWitnessBoxLo]
          rw [hcc, hσ, hτ]
        exact hgoal
      · have h := dctWitnessBern_hi t u
        have hgoal : physDct2InterpMid ((dctWitnessBoxHi.ta : ℚ) : ℝ) ((dctWitnessBoxHi.tb : ℚ) : ℝ)
              ((dctWitnessBoxHi.uc : ℚ) : ℝ) ((dctWitnessBoxHi.ud : ℚ) : ℝ)
              (dctWitnessGz dctWitnessBoxHi) t u
            = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
                dctWitnessCc dctWitnessBoxHi i j * bernstein1D 16 i (dctWitnessSigma dctWitnessBoxHi t)
                  * bernstein1D 16 j (dctWitnessTau dctWitnessBoxHi u) := by
          rw [show physDct2InterpMid ((dctWitnessBoxHi.ta : ℚ) : ℝ) ((dctWitnessBoxHi.tb : ℚ) : ℝ)
                ((dctWitnessBoxHi.uc : ℚ) : ℝ) ((dctWitnessBoxHi.ud : ℚ) : ℝ)
                (dctWitnessGz dctWitnessBoxHi)
              = physDct2InterpMid (3 / 4) 1 0 2 (dctWitnessG (3 / 4) 1 0 2) from by
            funext t u
            norm_num [dctWitnessBoxHi, dctWitnessGz]]
          rw [h]
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          have hi' : i ≤ 16 := by have := Finset.mem_range.mp hi; omega
          have hj' : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
          have hcc : dctWitnessCc dctWitnessBoxHi i j = dctWitnessW 2 i j := by
            unfold dctWitnessCc dctWitnessW
            rw [ite_eq_left (show i ≤ 16 ∧ j ≤ 16 ∧ 0 ≤ dctWitnessBoxHi.ud from
              ⟨hi', hj', by norm_num [dctWitnessBoxHi]⟩)]
            norm_num [dctWitnessBoxHi]
          have hσ : dctWitnessSigma dctWitnessBoxHi t = s6Clamp (3 / 4) 1 t := by
            unfold dctWitnessSigma
            norm_num [dctWitnessBoxHi]
          have hτ : dctWitnessTau dctWitnessBoxHi u = (s6Clamp 0 2 u - 0) / (2 - 0) := by
            unfold dctWitnessTau
            norm_num [dctWitnessBoxHi]
          rw [hcc, hσ, hτ]
        exact hgoal)
    (by
      intro b hb z hz i j
      have halpha : ((dctWitnessSpec.alpha : ℚ) : ℝ) = 1 := by norm_num [dctWitnessSpec]
      have hzero : complexScaledSmoothResidual zeroComplexSpec ((dctWitnessSpec.alpha : ℚ) : ℝ)
            (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
          - ((0 * physNode (z.uc : ℝ) (z.ud : ℝ) j + 1)
              + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
                * (0 * (physNode (z.ta : ℝ) (z.tb : ℝ) i * physNode (z.uc : ℝ) (z.ud : ℝ) j)
                  + 1))
          - dctWitnessGz z i j = 0 := by
        rw [halpha, zeroComplexSpec_scaledResidual]
        unfold dctWitnessGz dctWitnessG dctWitnessF
        ring
      simp only [dctWitnessEps]
      rw [hzero, abs_zero])
    (by
      intro b hb z hz
      have halpha : ((dctWitnessSpec.alpha : ℚ) : ℝ) = 1 := by norm_num [dctWitnessSpec]
      rw [halpha]
      rcases dctWitness_boxes hb hz with rfl | rfl
      · have h := zeroComplexSpec_physEnvelope (ta := (1 / 2 : ℝ)) (tb := (3 / 4 : ℝ))
          (uc := (0 : ℝ)) (ud := (1 : ℝ)) (ru := s6DctRu true 1 0)
          (M := s6PanelM zeroComplexSpec 1 (3 / 4) 1 0 1 true)
          (by norm_num) (by norm_num) (by norm_num) (s6DctRu_pos one_pos true).le
          (by rw [zeroComplexSpec_panelM])
        simpa [dctWitnessBoxLo] using h
      · have h := zeroComplexSpec_physEnvelope (ta := (3 / 4 : ℝ)) (tb := (1 : ℝ))
          (uc := (0 : ℝ)) (ud := (2 : ℝ)) (ru := s6DctRu true 1 0)
          (M := s6PanelM zeroComplexSpec 1 1 2 0 1 true)
          (by norm_num) (by norm_num) (by norm_num) (s6DctRu_pos one_pos true).le
          (by rw [zeroComplexSpec_panelM])
        simpa [dctWitnessBoxHi] using h)
    (by
      intro b hb z hz t u h1 h2 h3 h4
      rcases dctWitness_boxes hb hz with rfl | rfl
      · exact dctWitnessClose_lo t u
      · exact dctWitnessClose_hi t u)
  intro t u h1 h2 h3 h4
  have halpha : ((dctWitnessSpec.alpha : ℚ) : ℝ) = 1 := by norm_num [dctWitnessSpec]
  by_cases ht : (3 / 4 : ℝ) < t
  · have htlo : ((dctWitnessBandHi.tlo : ℚ) : ℝ) = 3 / 4 := by norm_num [dctWitnessBandHi]
    have hthi : ((dctWitnessBandHi.thi : ℚ) : ℝ) = 1 := by norm_num [dctWitnessBandHi]
    have hus : ((dctWitnessBandHi.Uslab : ℚ) : ℝ) = 2 := by norm_num [dctWitnessBandHi]
    have hb := hband dctWitnessBandHi (by simp [dctWitnessSpec]) t u
      (by rw [htlo]; exact ht) (by rw [hthi]; exact h2) h3 (by rw [hus]; exact h4)
    rw [halpha] at hb
    exact hb
  · have htle : t ≤ 3 / 4 := le_of_not_gt ht
    by_cases hu : u ≤ 1
    · have htlo : ((dctWitnessBandLo.tlo : ℚ) : ℝ) = 1 / 2 := by norm_num [dctWitnessBandLo]
      have hthi : ((dctWitnessBandLo.thi : ℚ) : ℝ) = 3 / 4 := by norm_num [dctWitnessBandLo]
      have hus : ((dctWitnessBandLo.Uslab : ℚ) : ℝ) = 1 := by norm_num [dctWitnessBandLo]
      have hb := hband dctWitnessBandLo (by simp [dctWitnessSpec]) t u
        (by rw [htlo]; exact h1) (by rw [hthi]; exact htle) h3 (by rw [hus]; exact hu)
      rw [halpha] at hb
      exact hb
    · have hu1 : (1 : ℝ) < u := lt_of_not_ge hu
      have ht0 : (0 : ℝ) < t := by linarith
      have htu2 : t * u ≤ 2 := by nlinarith
      rw [complexResidual_eq_scaled zeroComplexSpec 1 dctWitnessH ht0 h3,
        zeroComplexSpec_scaledResidual]
      apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt h3)
      have hu2 : u ≤ 2 := h4
      unfold dctWitnessH
      rw [ite_eq_left hu2, ite_eq_left htu2]
      have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
      have h1t : (0 : ℝ) ≤ 1 + t := by linarith
      have ht4 : (0 : ℝ) ≤ t ^ 4 := by positivity
      have ht6 : (0 : ℝ) ≤ t ^ 6 := by positivity
      nlinarith [mul_nonneg h1t (show (0 : ℝ) ≤ u - 1 by linarith)]

end PerdewSunSchurPSD6
