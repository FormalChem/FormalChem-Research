import Phase4AJetNumbers
import Phase4AIndexedAll
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
variable {α : Type} {p : Nat → α → Bool}

structure TableSlice (p : Nat → α → Bool) (start n : Nat) where
  get : Nat → α
  checked : ∀ i, start ≤ i → i < start+n → p i (get i)=true

def TableSlice.leaf (p : Nat→α→Bool) (xs : List α) (default : α) (start n : Nat)
    (c : CheckedRange p start n xs) : TableSlice p start n :=
  ⟨fun i => xs[i-start]?.getD default,by
    intro i lo hi
    have hd : i-start < xs.length := by rw [c.length]; omega
    have h := indexed_at c.checked (i-start) hd
    simpa [hd,show start+(i-start)=i by omega] using h⟩

def TableSlice.join {s n m : Nat} (a : TableSlice p s n) (b : TableSlice p (s+n) m) :
    TableSlice p s (n+m) :=
  ⟨fun i => if i < s+n then a.get i else b.get i,by
    intro i lo hi
    split
    · exact a.checked i lo (by assumption)
    · exact b.checked i (by omega) (by omega)⟩

def defaultBasis : Basis := ⟨0,0,0,#[]⟩
def defaultJet : Jet := ⟨fun _ => 0,0,0,0⟩
def defaultSnapshot : Snapshot := ⟨0,0,0⟩

theorem snapshot_sound (v : Snapshot) (b : Basis) (k peak : Nat) (ok : v.check b k peak=true) :
    (v.jet b k peak).check b k peak=true := by
  obtain ⟨bounds,values⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bounds,List.all_eq_true.mpr ?_⟩,values⟩
  intro i _
  by_cases h : b.degree+i > k
  · simp [Jet.lowOK,Snapshot.jet,cachedJet,Basis.floor,h]
  · simp only [Jet.lowOK,Snapshot.jet,cachedJet,Basis.floor,h,ite_false,decide_eq_true_eq]
    let num := 2^192*Nat.fast_choose k (b.degree+i)*b.rate^(k-(b.degree+i))*(b.moments[i]?.getD 0)
    change (num/(peak^k*22^i))*peak^k*22^i ≤ num
    rw [Nat.mul_assoc (num/(peak^k*22^i)) (peak^k) (22^i)]
    exact Nat.div_mul_le_self num _


end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
