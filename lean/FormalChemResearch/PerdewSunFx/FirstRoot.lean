module

public import FormalChemResearch.PerdewSunFx.LimitSound

public import FormalChemResearch.PerdewSunFx.Blocks.First
public import FormalChemResearch.PerdewSunFx.Blocks.FirstNatural

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

private theorem firstX : Correct 130 false (radialPanel (0,71538049024)) dataR00 :=
  pass_correct checkedR00

private theorem firstY : Correct 130 true (pre (columns true (0,35769024512))) dataM100 :=
  middle_correct (pass_correct checkedA00) mat1_eq checkedM100

theorem first_corner : gridEntry (0,71538049024) (0,35769024512) true 0 0 = 2 :=
  (block_eq firstX firstY (by decide : 0 < 61) (by decide : 0 < 61)).symm.trans corner

theorem first_sign : signAt true (root (0,71538049024) (0,35769024512))
    (baseGrid (0,71538049024) (0,35769024512) true
      (gridEntry (0,71538049024) (0,35769024512) true)) :=
  root_limit firstX firstY first_limit (by decide +kernel)

theorem first_paid : Paid true (root (0,71538049024) (0,35769024512)) :=
  paid_of_sign (below_root (by decide +kernel) (by decide +kernel) _) first_sign

theorem first_residues : (x0.all fun x => scan (2^81+19*2^44) x y0) = true := by
  rw [x0_spec,y0_spec,List.all_map]
  exact first_limit

end Blocks

end FormalChemResearch.PerdewSunFx.D128
