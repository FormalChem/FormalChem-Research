import Stage7CClosure.SignGrid
import Stage7CClosure.AdaptiveCover
import Stage7CClosure.Reduced7C4

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

/-- The sign needed by the reduced slice, independent of the polynomial
and remainder chosen by the original compact certificate. -/
def LeafNonpos (z : S6Box) : Prop :=
  ∀ t u : ℝ, (z.ta : ℝ) < t → t ≤ z.tb → (z.uc : ℝ) < u → u ≤ z.ud →
    u * complexResidual certificate spec.alpha profile t u ≤ 0

theorem LeafBound.nonpos {b : S6Band} {z : S6Box} (h : LeafBound z)
    (hb : b ∈ spec.bands) (hz : z ∈ b.boxes) : LeafNonpos z := by
  intro t u ht ht' hu hu'
  obtain ⟨ha,_,_,hc,_⟩ := corners hb hz
  have hr := (bandCheck_boxes
    (List.all_eq_true.mp (compactInteriorOK_bands compact_ok) b hb) z hz).2.2.2
  have hq : s6BoxUpper z + z.rem ≤ 0 := of_decide_eq_true hr
  exact (h t u ht ht' hu hu').trans ((add_le_add_left
    (s6Eval_le_boxUpper z ha.le ht.le ht' hc hu.le hu') _).trans (by exact_mod_cast hq))

namespace Sign
open Factored Adaptive
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem selection {w : Table} {l r lo code : ℕ} {cs : List Cell}
    {ps : List (List (Record w (l*2^97) (r*2^97)))}
    (hw : w.ok = true) (hs : safe w (l*2^97) (r*2^97) = true)
    (hc : matchesZero ps lo code cs = true) :
    ∀ z ∈ Dyad.select true l r lo code cs, LeafNonpos z := by
  induction cs generalizing lo code with
  | nil => simp [Dyad.select]
  | cons x xs ih =>
    simp only [matchesZero,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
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
        simpa only [Nat.cast_zero,neg_zero,zero_div] using
          Adaptive.chain_sound hw hs (hc.1.resolve_left (by simpa using hne)) ht ht' hu hu'
      · exact ih hc.2 z hz
    · exact ih hc.2 z hz

def covers {p : Signed.RowPlan} (r : Proof p) :=
  masks p.1.1.2 p.1.2.code p.2.code r.code p.1.1.1.cells

def Complete (p : Signed.RowPlan) : Prop :=
  p ∈ Signed.plans → ∀ z ∈ (band p.1.1.1).boxes, LeafNonpos z

theorem complete {p : Signed.RowPlan} (r : Proof p) (hc : covers r = true) : Complete p := by
  intro hp z hz
  have hr : p.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  have hw : p.1.1 ∈ Dyad.checkedRows := Dyad.rows_eq ▸ List.mem_map_of_mem hr
  have hb := Dyad.row_band hw
  obtain ⟨w,a,b,code,ps,ht,ha,hb',hs,hs'⟩ := r
  subst a b
  rcases mask_cover (l := p.1.1.1.left) (r := p.1.1.1.right) (lo := 0)
    (d := code) (a := p.1.1.2) (b := p.1.2.code) (c := p.2.code) hc hz with h1 | h2 | h3 | h4
  · exact (certified_interior _ hw z h1).nonpos hb hz
  · exact (refined_interior _ hr z h2).nonpos hb hz
  · exact (signed_interior _ hp z h3).nonpos hb hz
  · exact selection (l := p.1.1.1.left) (r := p.1.1.1.right) ht hs hs' z h4

end Sign
end Stage7C
