import Stage7CClosure.SignDomain
import Stage7CClosure.SignTailGrid

noncomputable section
namespace Stage7C.Sign
open PerdewSunSchurPSD6 Dyad
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def localCells (r : Region) :=
  match r.localProof with
  | none => []
  | some q => selected true (r.plan.1.1.1,q.code)

theorem local_sign {r : Region} : ∀ z ∈ localCells r, LeafNonpos z := by
  unfold localCells
  split
  · simp
  · rename_i p _
    obtain ⟨w,a,b,code,ps,ht,ha,hb,hs,hs'⟩ := p
    subst a b
    exact selection (l := r.plan.1.1.1.left) (r := r.plan.1.1.1.right) ht hs hs'

/-- The same time subdivision works for the entire outer radial interval. -/
theorem exterior {r : Region} (hp : r.plan ∈ Signed.plans) (hc : r.check = true)
    {t u : ℝ} (ht : (scale r.plan.1.1.1.left : ℝ) < t)
    (ht' : t ≤ (scale r.plan.1.1.1.right : ℝ))
    (hu : (radius r.cut : ℝ) < u) (hu' : u ≤ r.plan.1.1.1.cutoff) :
    u * complexResidual certificate spec.alpha profile t u ≤ 0 := by
  have hr : r.plan.1 ∈ refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  have hg := (check_cons (x := amplitudesOK (r.plan.1.1.1.left*2^321)
    (r.plan.1.1.1.right*2^321) r.plan.1.2.gramBounds)
    (xs := cellChecks r.plan.1.2 (r.plan.1.1.1.left*2^321) (r.plan.1.1.1.right*2^321)
      0 r.plan.1.2.code r.plan.1.1.1.cells) (List.all_eq_true.mp refined_all _ hr)).1
  rw [Region.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [scale_val] at ht ht'
  rw [radial_eq] at hu
  have h0 := hc.1
  have hl : 0 < Dyad.val (r.plan.1.1.1.left*2^321) := div_pos (by positivity) dpos
  have hw : StripAt r.plan.1.2.gramBounds t := ⟨⟨_,_,hg,hl,ht,ht'⟩⟩
  have hs : u ≤ Dyad.val (radial (r.plan.1.1.1.cutoff*2^17)) := by
    rw [← radial_eq]
    refine hu'.trans_eq ?_
    norm_num [radius]
  have hh : Dyad.val 0 ≤ profile u := by simpa [Dyad.val] using profile_nonneg u
  simpa [Dyad.val] using Dyad.time_sound hc.2 hw ht ht' hu hs hh

theorem exterior_leaf {r : Region} (hp : r.plan ∈ Signed.plans) (hc : r.check = true)
    {z : S6Box} (hz : z ∈ (band r.plan.1.1.1).boxes) (hu : radius r.cut ≤ z.uc) :
    LeafNonpos z := by
  have hb := List.all_eq_true.mp (compactInteriorOK_bands compact_ok) _ (plan_band hp)
  obtain ⟨_,ha,he,_⟩ := bandCheck_boxes hb z hz
  have hd : z.ud ≤ (band r.plan.1.1.1).Uslab := chainCheck_snd_le _ _ _ (bandCheck_chain hb)
    (z.uc,z.ud) (List.mem_map_of_mem hz)
  intro t u ht ht' hu' hd'
  rw [ha] at ht
  rw [he] at ht'
  have hd'' := hd'.trans (Rat.cast_le.mpr hd)
  change u ≤ ((r.plan.1.1.1.cutoff : ℚ) : ℝ) at hd''
  rw [Rat.cast_natCast] at hd''
  exact exterior hp hc ht ht' ((Rat.cast_le.mpr hu).trans_lt hu') hd''

end Stage7C.Sign
