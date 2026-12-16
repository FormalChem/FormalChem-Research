import Stage7CClosure.FullSignedSeparable
import Stage7CClosure.FactoredCover

noncomputable section
namespace Stage7C.Full
open PerdewSunSchurPSD6 Factored
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {w : Table} {h : Caps} {a b c d q : ℕ}

theorem chain_sound {xs : List (Record w h a b)}
    (hw : w.ok = true) (hs : safe w a b = true) (hh : checkCaps w h = true)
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
      exact piece_sound hw hs hh x.ok ht ht' (hc.1.1 ▸ hu) hr
    · exact ih hc.2 hr

theorem selection {l r lo code : ℕ} {cs : List Cell}
    {ps : List (List (Record w h (l*2^97) (r*2^97)))}
    (hw : w.ok = true) (hs : safe w (l*2^97) (r*2^97) = true)
    (hh : checkCaps w h = true) (hc : matchesCells ps lo code cs = true) :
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
        refine (chain_sound hw hs hh (hc.1.resolve_left (by simpa using hne)) ht ht' hu hu').trans ?_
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
  obtain ⟨w,h,a,b,code,ps,ht,hh,ha,hb,hs,hs'⟩ := r
  subst a b
  intro z hz
  rcases mask_cover (l := p.1.1.1.left) (r := p.1.1.1.right) (lo := 0)
    (d := code) (a := p.1.1.2) (b := p.1.2.code) (c := p.2.code) hc hz with h1 | h2 | h3 | h4
  · exact certified_interior _ hw z h1
  · exact refined_interior _ hr z h2
  · exact hp z h3
  · exact selection (l := p.1.1.1.left) (r := p.1.1.1.right) ht hs hh hs' z h4

def Complete (p : Signed.RowPlan) : Prop :=
  p.1 ∈ Dyad.refinedRows → (∀ z ∈ Signed.picked p, LeafBound z) → ∀ z ∈ (band p.1.1.1).boxes, LeafBound z

theorem prepend {p : Signed.RowPlan} {xs : List Signed.RowPlan} (h : Complete p)
    (hs : ∀ y ∈ xs, Complete y) : ∀ y ∈ p::xs, Complete y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hs _ hy

end Stage7C.Full
