import BoxTileBinding
import BoxBlockSound

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

def boxStageModulus (w slots : ℕ) : ℤ := (1 <<< (w*slots):ℕ)

structure BoxF1Stage (g h p q : BoxIntegerTable) (kb lb d stride w : ℕ) where
  G : BoxPackedTable g kb lb d stride w
  H : BoxPackedTable h kb lb d stride w
  P : BoxPackedTable p kb lb d stride w
  Q : BoxPackedTable q kb lb d stride w
  gs : Array ℤ
  ps : Array ℤ
  positive_width : 0<w
  carries : d+d+d<stride
  safe : 2*(G.mass^2*H.mass + P.mass^2*Q.mass)<((1 <<< w:ℕ):ℤ)
  g_square : ∀ i≤kb, gs[i]?.getD 0 ≡ boxSquareRow (boxStageModulus w (stride*(lb+1))) G.rows i [ZMOD boxStageModulus w (stride*(lb+1))]
  p_square : ∀ i≤kb, ps[i]?.getD 0 ≡ boxSquareRow (boxStageModulus w (stride*(lb+1))) P.rows i [ZMOD boxStageModulus w (stride*(lb+1))]

def BoxF1Stage.word {g h p q kb lb d stride w} (S : BoxF1Stage g h p q kb lb d stride w)
    (k : ℕ) (signed : Bool) : ℤ :=
  boxStageF1 (boxStageModulus w (stride*(lb+1))) S.gs S.H.rows S.ps S.Q.rows k signed

theorem box_stage_read {g h p q kb lb d stride w} (S : BoxF1Stage g h p q kb lb d stride w)
    (k l j : ℕ) (hk : k≤kb) (hl : l≤lb) (hj : j≤d) (signed : Bool) :
    boxLane w (stride*(lb+1)) (stride*l+j) (S.word k signed) =
      if signed then boxJetTriple g h k l j-boxJetTriple p q k l j else boxJetTriple g h k l j+boxJetTriple p q k l j := by
  have mod_eq : boxStageModulus w (stride*(lb+1)) = ((1 <<< w:ℕ):ℤ)^(stride*(lb+1)) := box_shift_as_power .. 
  unfold BoxF1Stage.word
  rw [mod_eq]
  apply box_tile_product_digit S.G S.H S.P S.Q S.gs S.ps k l j hk hl hj S.positive_width S.carries S.safe signed
  · intro i hi; rw [←mod_eq]; exact S.g_square i (hi.trans hk)
  · intro i hi; rw [←mod_eq]; exact S.p_square i (hi.trans hk)

theorem box_scalar_stage_read {a b p q kb lb w}
    (S : BoxF1Stage (boxLiftScalar a) (boxLiftScalar b) (boxLiftScalar p) (boxLiftScalar q) kb lb 0 1 w)
    (k l : ℕ) (hk : k≤kb) (hl : l≤lb) :
    boxLane w (lb+1) l (S.word k false) = boxScalarTriple a b k l + boxScalarTriple p q k l := by
  simpa [box_scalar_triple_zero] using box_stage_read S k l 0 hk hl (le_refl _) false

theorem box_stage_kept_read {g h p q kb lb d stride w} (S : BoxF1Stage g h p q kb lb d stride w)
    (k l : ℕ) (hk : k≤kb) (hl : l≤lb) :
    boxStagePrefixSum w (stride*(lb+1)) l stride d (S.word k false) =
      ∑ j ∈ range (d+1), (boxJetTriple g h k l j+boxJetTriple p q k l j) := by
  rw [box_stage_prefix_values]
  exact sum_congr rfl fun j hj => box_stage_read S k l j hk hl (by simpa using hj) false

theorem box_square_checkpoint (m s f : ℤ) (h : s%m=f) : s ≡ f [ZMOD m] := by
  rw [←h]; exact (Int.emod_emod _ _).symm

end
end RefinedBMV.AllNCubic.Interior
