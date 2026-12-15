import Phase4AJetNumbers
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets

def factor (k rate h : Nat) := 2^192*Nat.fast_choose k h*rate^(k-h)

def jetPrefix (b : Basis) (k : Nat) : Nat → Nat → Nat → Nat → Nat × Int
  | 0,_,_,_ => (0,0)
  | n+1,i,a,den =>
    let q := if b.degree+i > k then 0 else (a*(b.moments[i]?.getD 0))/den
    let next := (a*(k-(b.degree+i)))/((b.degree+i+1)*b.rate)
    let tail := jetPrefix b k n (i+1) next (den*22)
    (q+tail.1,(-1:Int)^i*(q:Int)*hWeight 32 i+tail.2)

def Snapshot.fastCheck (v : Snapshot) (b : Basis) (k peak : Nat) : Bool :=
  let p := jetPrefix b k 33 0 (factor k b.rate b.degree) (peak^k)
  let endpoint := (2:Int)^192*22^b.degree*difference b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k)
  decide (0 < b.rate ∧ 0 < peak ∧ endpoint ≤ (v.mass:Int)*(22*(peak:Int))^k ∧
    v.mass=v.error+p.1 ∧ v.homogeneous=p.2)

end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
