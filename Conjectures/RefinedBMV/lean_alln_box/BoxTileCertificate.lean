import BoxStageSound
import BoxTraceCheck

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

structure BoxMergedTile (kb lb d : ℕ) (g h p q : BoxInputNumbers) where
  ws : ℕ
  wk : ℕ
  wn : ℕ
  wu : ℕ
  wm : ℕ
  signed : BoxF1Stage g.signed h.signed p.signed q.signed kb lb d (3*d+1) ws
  kept : BoxF1Stage g.kept h.kept p.kept q.kept kb lb d (3*d+1) wk
  lower : BoxF1Stage (boxLiftScalar g.norm) (boxLiftScalar h.norm) (boxLiftScalar p.norm)
    (boxLiftScalar q.norm) kb lb 0 1 wn
  upper : BoxF1Stage (boxLiftScalar g.upperNorm) (boxLiftScalar h.upperNorm) (boxLiftScalar p.upperNorm)
    (boxLiftScalar q.upperNorm) kb lb 0 1 wu
  total : BoxF1Stage (boxLiftScalar g.mass) (boxLiftScalar h.mass) (boxLiftScalar p.mass)
    (boxLiftScalar q.mass) kb lb 0 1 wm

def BoxMergedTile.errorAt {kb lb d g h p q} (T : BoxMergedTile kb lb d g h p q) (k l : ℕ) : ℤ :=
  boxLane T.wu (lb+1) l (T.upper.word k false) - boxLane T.wn (lb+1) l (T.lower.word k false) +
    boxLane T.wm (lb+1) l (T.total.word k false) -
    boxStagePrefixSum T.wk ((3*d+1)*(lb+1)) l (3*d+1) d (T.kept.word k false)

theorem box_tile_error {kb lb d g h p q} (T : BoxMergedTile kb lb d g h p q) (k l : ℕ)
    (hk : k≤kb) (hl : l≤lb) : T.errorAt k l = boxOutputError g h p q d k l := by
  rw [BoxMergedTile.errorAt,box_scalar_stage_read T.upper k l hk hl,box_scalar_stage_read T.lower k l hk hl,
    box_scalar_stage_read T.total k l hk hl,box_stage_kept_read T.kept k l hk hl]
  rfl

abbrev BoxPhaseTile (kb lb prec d : ℕ) :=
  BoxMergedTile kb lb d (boxInputNumbers boxInputG kb lb prec d (fun _ _ => 1))
    (boxInputNumbers boxInputH kb lb prec d (fun _ _ => 1))
    (boxInputNumbers boxInputP kb lb prec d (fun _ _ => 1))
    (boxInputNumbers boxInputQ kb lb prec d boxQDelta)

theorem box_tile_check {kb lb prec d : ℕ} (T : BoxPhaseTile kb lb prec d) (k l : ℕ)
    (hk : k≤kb) (hl : l≤lb) (r : BoxIntegerJet) (hcheck : r.signCheck d=true)
    (hblock : boxStageBlock T.ws ((3*d+1)*(lb+1)) l (3*d+1) d (T.signed.word k true) =
        boxUnsignedBlock T.ws r.coeffs)
    (hsize : d<r.coeffs.size)
    (bounds : ∀ v ∈ r.coeffs.toList, 0≤v+((1 <<< T.ws:ℕ):ℤ)/2 ∧ v+((1 <<< T.ws:ℕ):ℤ)/2 < ((1 <<< T.ws:ℕ):ℤ))
    (herr : T.errorAt k l≤r.err) :
    boxTraceCheck kb lb prec d k l r=true := by
  simp only [boxTraceCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨?_,(box_tile_error T k l hk hl).symm.le.trans herr⟩,hcheck⟩
  intro j hj
  have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
  exact (box_stage_signed_entry T.ws _ _ _ d j hj' _ r hsize bounds hblock).symm.trans
    (box_stage_read T.signed k l j hk hl hj' true)

end
end RefinedBMV.AllNCubic.Interior
