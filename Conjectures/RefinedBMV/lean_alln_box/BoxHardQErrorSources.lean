import BoxHardQSource
import BoxHardMassQ
import BoxHardLowerNormQ
import BoxHardUpperNormQ
import BoxHardMajorJetQ

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem box_q_major_seed_support (kb lb prec k l j : ℕ) (h : k≠0 ∨ l≠j+4) :
    boxMajorSeed boxInputQ kb lb prec k l j = 0 := by
  have hq : boxInputQ.map BoxAtom.majorSigned = boxInputQ := by decide +kernel
  simp [boxMajorSeed,hq,box_q_raw_support kb lb k l j h]

theorem box_q_mass_support (kb lb prec k l : ℕ) (hk : k≠0) :
    boxMassUpper boxInputQ kb lb prec k l = 0 := by
  simp [boxMassUpper,boxInputQ,boxAxisMassUpper,boxMassDiff,boxCeilDiv,zero_pow hk]

def boxHardQLowerNormSource : ℤ := ((List.range 49).foldl (fun s j => s + |boxSeed boxInputQ 18 98 256 0 (j+4) j| * (((1 <<< (952*(j+4)) : ℕ):ℤ))) 0)
theorem boxHardQLowerNormSource_checked :
    BoxHardLowerNormQRows = #[boxHardQLowerNormSource,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

def boxHardQUpperNormSource : ℤ := ((List.range 99).foldl (fun s l => s + (if 4≤l then (if l-4≤48 then |boxSeed boxInputQ 18 98 256 0 l (l-4)| else 0)+49 else 0)*(((1 <<< (952*l) : ℕ):ℤ))) 0)
theorem boxHardQUpperNormSource_checked :
    BoxHardUpperNormQRows = #[boxHardQUpperNormSource,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

def boxHardQMassSource : ℤ := ((List.range 99).foldl (fun s l => s + boxMassUpper boxInputQ 18 98 256 0 l * (((1 <<< (1000*l) : ℕ):ℤ))) 0)
theorem boxHardQMassSource_checked :
    BoxHardMassQRows = #[boxHardQMassSource,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

def boxHardQMajorJetSource : ℤ := ((List.range 49).foldl (fun s j => s + boxMajorSeed boxInputQ 18 98 256 0 (j+4) j * (((1 <<< (1000*(145*(j+4)+j)) : ℕ):ℤ))) 0)
theorem boxHardQMajorJetSource_checked :
    BoxHardMajorJetQRows = #[boxHardQMajorJetSource,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

end RefinedBMV.AllNCubic.Interior
