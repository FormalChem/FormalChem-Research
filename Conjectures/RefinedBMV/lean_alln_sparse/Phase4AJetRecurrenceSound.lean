import Phase4AJetRecurrence
import Phase4AJetSlice
import Mathlib.Tactic
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets

private theorem next_factor (k r h : Nat) (hr : 0 < r) :
    factor k r h*(k-h)/((h+1)*r)=factor k r (h+1) := by
  by_cases lt : h < k
  · have ex : k-h = k-(h+1)+1 := by omega
    have eq : factor k r h*(k-h)=factor k r (h+1)*((h+1)*r) := by
      unfold factor
      simp only [←Nat.choose_eq_fast_choose]
      rw [show r^(k-h)=r^(k-(h+1))*r by rw [←pow_succ,ex]]
      have cf := Nat.choose_succ_right_eq k h
      calc
        _ = 2^192*r^(k-(h+1))*r*(k.choose h*(k-h)) := by ring
        _ = _ := by rw [←cf]; ring
    rw [eq,Nat.mul_div_cancel _ (by positivity)]
  · have h0 : k-h=0 := by omega
    simp [factor,h0,←Nat.choose_eq_fast_choose,Nat.choose_eq_zero_of_lt (by omega : k < h+1)]

private theorem prefix_eq (b : Basis) (k peak : Nat) (hr : 0 < b.rate) (n i : Nat) :
    jetPrefix b k n i (factor k b.rate (b.degree+i)) (peak^k*22^i) =
      (((List.range' i n).map (b.floor k peak)).sum,
       ((List.range' i n).map fun j => (-1:Int)^j*(b.floor k peak j:Int)*hWeight 32 j).sum) := by
  induction n generalizing i with
  | zero => simp [jetPrefix]
  | succ n ih =>
    simp only [jetPrefix,List.range'_succ,List.map_cons,List.sum_cons]
    rw [next_factor k b.rate (b.degree+i) hr]
    have shift : b.degree+i+1=b.degree+(i+1) := by omega
    have den : peak^k*22^i*22=peak^k*22^(i+1) := by ring
    rw [shift,den,ih]
    rfl

theorem snapshot_of_fast (v : Snapshot) (b : Basis) (k peak : Nat) (ok : v.fastCheck b k peak=true) :
    v.check b k peak=true := by
  obtain ⟨hr,hp,hm,he,hw⟩ := of_decide_eq_true ok
  have pp := prefix_eq b k peak hr 33 0
  simp only [Nat.add_zero,pow_zero,mul_one,←List.range_eq_range'] at pp
  rw [pp] at he hw
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hp,hm⟩,decide_eq_true ⟨he,hw⟩⟩

def checkedSnapshots {b : Nat→Basis} {k peak s n : Nat}
    (a : TableSlice (fun i (v : Snapshot) => v.fastCheck (b i) k peak) s n) :
    TableSlice (fun i (v : Snapshot) => v.check (b i) k peak) s n :=
  ⟨a.get,fun i hl hu => snapshot_of_fast _ _ _ _ (a.checked i hl hu)⟩

end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
