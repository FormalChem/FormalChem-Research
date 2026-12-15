import Phase4AQZeroCheck
import Phase4AWordRun
namespace RefinedBMV.AllNCubic.Interior

def chartWordLeaf (s n : Nat) : Phase4ARun :=
  if n=0 then ⟨0,0⟩ else phase4aRunWord (phase4aChartZeroWord s)

def chartWordRun : Nat → Nat → Nat → Phase4ARun
  | 0,s,n => chartWordLeaf s n
  | fuel+1,s,n =>
    if n≤1 then chartWordLeaf s n
    else let left := n/2
         (chartWordRun fuel s left).join (chartWordRun fuel (s+left) (n-left))

end RefinedBMV.AllNCubic.Interior
