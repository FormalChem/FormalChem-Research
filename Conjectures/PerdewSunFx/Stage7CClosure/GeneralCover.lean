import Stage7CClosure.GeneralKernel
import Stage7CClosure.GeneralTranslate
import Stage7CClosure.FullCover
import Stage7CClosure.Direct

noncomputable section
namespace Stage7C.General
open PerdewSunSchurPSD6 Factored
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {w : Table} {a b c d q h : ℕ} {t u : ℝ}

open Signed in
theorem time_le {p : Cache} {z : ℕ} {U : Jet} {xs : Slices w} {v : ℝ} {f : ℕ → ℝ}
    (hw : w.ok = true) (hs : (sweep w p U a b c d h q z xs).all id = true)
    (ht : val a < t) (ht' : t ≤ val b) (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d)
    (hp : (h:ℝ)/2^96 ≤ profile (t*u)) (hu : Has U.base v)
    (hf : ∀ j, j < w.rows.length → Has (p.get j).1 (f j)) :
    value t v (series f 0 w.rows.length (displacement w.m t) +
      (t*u*complexNonDirectKernel certificate t u - t^4*profile (t*u)/2)) -
      (z:ℝ)/2^120 ≤ -(q:ℝ)/2^100 := by
  induction xs generalizing a with
  | nil =>
    simp [sweep] at hs
    exact False.elim (ht.not_ge (hs.symm ▸ ht'))
  | cons x xs ih =>
    obtain ⟨s,g,right⟩ := x
    simp only [sweep,List.all_cons,id_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    rcases le_or_gt t (val s.b) with hr | hr
    · rw [hs.1.1.1] at ht
      have hk := fee_le hw hs.1.1.2 ht hr hc hd hp
      have H := at_time (Bool.and_eq_true_iff.mp s.checked).1 ht hr hu hf
        (fee s.a s.b c d h s.word g) right
      refine (sub_le_sub (le_trans ?_ H.2) le_rfl).trans
        (price_sub (q := q) (h := z) hs.1.2 le_rfl)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl hk) (by norm_num))) (mul_self_nonneg _)
    · exact ih hs.2 hr

open Signed in
theorem far_le (k : ℤ) (ht : val a < t) (ht' : t ≤ val b) :
    value t (Dyad.pos c) (val k) ≤ val (far a b c k).hi := by
  have hT : Has ⟨a,b⟩ t := ⟨ht.le,ht'⟩
  have hD : Has (point (↑(c*2^111:ℕ) : ℤ)) (Dyad.pos c) := by rw [radius_val]; exact point_has _
  have h := (hT.mul hT).mul ((hT.mul (unit_has.sub ((alpha_has.mul (unit_has.add hT)).mul hD))).add
    ((point_has k).scale 2))
  rw [Nat.cast_ofNat] at h
  exact h.2

theorem piece_sound {p : Part w} (hw : w.ok = true) (hs : safe w a b = true)
    (hx : check w a b c q p = true) (ht : Signed.val a < t) (ht' : t ≤ Signed.val b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos p.1) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  obtain ⟨r,h,idx,data⟩ := p
  dsimp only at hd
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) Signed.upos.le) ht
  have hcheck : (scaledPrice a b c r h idx && Sum.elim (checkLocal w a b c r h q)
      (checkFar w a b c r h q) data) = true := hx
  clear hx
  rw [Bool.and_eq_true] at hcheck
  have hp := scaled_le hcheck.1 ht ht' hc hd
  have e : u * complexResidual certificate spec.alpha profile t u =
      value t u (t*u*complexDirectCol certificate t u +
        (t*u*complexNonDirectKernel certificate t u - t^4*profile (t*u)/2)) - profile u := by
    unfold complexResidual value
    rw [complexOffDiagKernel_eq_direct_add_nondirect]
    field_simp
    ring
  rw [e]
  cases data with
  | inl l =>
    have hL := hcheck.2
    rw [Sum.elim_inl] at hL
    obtain ⟨code,z,j,right,p,ts⟩ := l
    simp only [checkLocal,Bool.and_eq_true] at hL
    have hU := argU_has hc hd right
    have hδ := safe_delta hs ht.le ht'
    have hT : Signed.Has ⟨a,b⟩ t := ⟨ht.le,ht'⟩
    obtain ⟨f,δ,hf,hδ',eq⟩ :=
      polynomial_at hw hδ.2 hL.1.1.1 hU.1 ht0 hu hU.2 hL.1.1.2 hδ.1
    have hb := time_le hw hL.2 ht ht' hc hd hp hU.1.base hf
    have hl := priced_sound hL.1.2 (slope_sound (w := w) (p := p) hT hδ') hc hd
    rw [eq]
    exact assemble hb hl
  | inr v =>
    have hL := hcheck.2
    rw [Sum.elim_inr] at hL
    obtain ⟨s,g⟩ := v
    simp only [checkFar,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hL
    obtain ⟨⟨⟨⟨ha,hb⟩,hmin⟩,hg⟩,hm⟩ := hL
    subst a b
    have hmin' : 768 ≤ Dyad.pos c := by
      rw [Dyad.pos,le_div_iff₀ (by positivity)]; exact_mod_cast hmin
    have hq := s7_directTailNonpos_of_signOK certificate (by norm_num) direct t u ht0 ht' (hmin'.trans hc.le)
    have hk := fee_le hw hg ht ht' hc hd hp
    have H := Signed.price_sub (q := q) (h := 0) (z := profile u) (by simpa using hm)
      (by simpa using profile_nonneg u)
    refine le_trans (sub_le_sub (le_trans ?_ (far_le _ ht ht')) le_rfl) H
    have ha : 0 ≤ (spec.alpha : ℝ) := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
    have h0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos ht0 hu).le hq
    apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left hc.le (by positivity))) ht0.le)
      (mul_le_mul_of_nonneg_right ((add_le_of_nonpos_left h0).trans hk) (by norm_num))

theorem chain_sound {xs : List (Record w a b)}
    (hw : w.ok = true) (hs : safe w a b = true)
    (hc : chain c d q xs = true) {t u : ℝ}
    (ht : Signed.val a < t) (ht' : t ≤ Signed.val b)
    (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos d) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  induction xs generalizing c with
  | nil =>
    simp [chain] at hc
    exact False.elim (hu.not_ge (hc.symm ▸ hu'))
  | cons x xs ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at hc
    rcases le_or_gt u (Dyad.pos x.part.1) with hr | hr
    · rw [hc.1.2]
      exact piece_sound hw hs x.ok ht ht' (hc.1.1 ▸ hu) hr
    · exact ih hc.2 hr

theorem selection {l r lo code : ℕ} {cs : List Cell}
    {ps : List (List (Record w (l*2^97) (r*2^97)))}
    (hw : w.ok = true) (hs : safe w (l*2^97) (r*2^97) = true)
    (hc : matchesCells ps lo code cs = true) :
    ∀ z ∈ Dyad.select true l r lo code cs, LeafBound z := by
  induction cs generalizing lo code with
  | nil => simp [Dyad.select]
  | cons x xs ih =>
    simp only [matchesCells,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    intro z hz
    rw [Dyad.select] at hz
    split at hz
    · rename_i hne
      rcases List.mem_cons.mp hz with rfl | hz
      · intro t u ht ht' hu hu'
        change (scale l : ℝ) < t at ht
        change t ≤ (scale r : ℝ) at ht'
        change (radius lo : ℝ) < u at hu
        change u ≤ (radius x.hi : ℝ) at hu'
        rw [Dyad.radial_eq,← Dyad.pos_eq] at hu hu'
        rw [Signed.scale_val'] at ht ht'
        refine (chain_sound hw hs (hc.1.resolve_left (by simpa using hne)) ht ht' hu hu').trans ?_
        have hn : (x.negTop : ℝ) ≤ ((x.negTop - x.err : ℕ) : ℝ) + x.err := by
          exact_mod_cast (show x.negTop ≤ x.negTop - x.err + x.err by omega)
        norm_num [box,s6Eval,s6TermEval]
        linarith only [hn]
      · exact ih hc.2 z hz
    · exact ih hc.2 z hz

def covers {p : Signed.RowPlan} (r : BandProof p) :=
  masks p.1.1.2 p.1.2.code p.2.code r.code p.1.1.1.cells

theorem complete {p : Signed.RowPlan} (r : BandProof p) (hc : covers r = true)
    (hr : p.1 ∈ Dyad.refinedRows) (hp : ∀ z ∈ Signed.picked p, LeafBound z) :
    ∀ z ∈ (band p.1.1.1).boxes, LeafBound z := by
  have hw : p.1.1 ∈ Dyad.checkedRows := Dyad.rows_eq ▸ List.mem_map_of_mem hr
  obtain ⟨w,a,b,code,ps,ht,ha,hb,hs,hs'⟩ := r
  subst a b
  intro z hz
  rcases mask_cover (l := p.1.1.1.left) (r := p.1.1.1.right) (lo := 0)
    (d := code) (a := p.1.1.2) (b := p.1.2.code) (c := p.2.code) hc hz with h1 | h2 | h3 | h4
  · exact certified_interior _ hw z h1
  · exact refined_interior _ hr z h2
  · exact hp z h3
  · exact selection (l := p.1.1.1.left) (r := p.1.1.1.right) ht hs hs' z h4

end Stage7C.General
