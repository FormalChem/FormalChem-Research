import Phase4AJetSlice
import Phase4AJetMatrixBound
import Phase4AStripAssembly
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
open Finset Phase4ARatio
noncomputable section

theorem checked_groups (rev : Bool) (fixed peak : Nat) (hp : 0 < peak) (ts : List Target) (K : Nat) (r : Phase4AChargeRow) (place : Placement)
    {n : Nat} (bases : TableSlice (fun _ (b : Basis) => b.valid) 0 n)
    (snaps : TableSlice (fun i (v : Snapshot) => v.check (bases.get i) K peak) 0 n)
    (groups : List Group) (linked : List.Forall₂ (fun g t => g.check t rev fixed n bases.get=true) groups ts)
    (checked : indexedAll (rowCheck bases.get snaps.get K peak r place) 0 groups=true) :
    ∀ i : Fin ts.length, ∀ x, InRange 22 x →
      modelValue (tagControl r (place.tag i.val)) (r.controls-1) (22*x) ≤ scale K peak*groupValue rev ts[i.val] fixed K x := by
  intro i x hx
  have hi : i.val < groups.length := linked.length_eq.symm ▸ i.isLt
  have ok : groups[i.val].check ts[i.val] rev fixed n bases.get=true := linked.get hi i.isLt
  have row := indexed_at checked i.val hi
  exact matrix_projection rev fixed n K peak ts[i.val] groups[i.val] bases.get
    (fun a => (snaps.get a).jet (bases.get a) K peak) r (place.tag i.val) hp ok
    (fun a ha => bases.checked a (Nat.zero_le _) (by simpa using ha))
    (fun a ha => snapshot_sound _ _ _ _ (snaps.checked a (Nat.zero_le _) (by simpa using ha)))
    (by simpa only [Nat.zero_add,rowCheck] using row) x hx


theorem verified_beta_matrix (ts : List Target) (family : Family false 4 ts) (axes : AxisTable)
    (eq : (ts.map Target.axis).toArray=axes.asArray) (K : Nat) (r : Phase4AChargeRow) (place : Placement)
    (ids : Array Nat) (atlas : VerifiedBank) (cut : r.cutoff=phase4aLcut K) (hc : r.check=true)
    (hax : coversRow atlas r ids 4 ⟨0,0,6⟩=true) (location : place.valid r (0,0,6) axes=true)
    {n : Nat} (bases : TableSlice (fun _ (b : Basis) => b.valid) 0 n)
    (snaps : TableSlice (fun i (v : Snapshot) => v.check (bases.get i) K 58) 0 n)
    (groups : List Group) (linked : List.Forall₂ (fun g t => g.check t false 20 n bases.get=true) groups ts)
    (checked : indexedAll (rowCheck bases.get snaps.get K 58 r place) 0 groups=true)
    (e : ℝ) (he : InRange 22 e) (L : Nat) (hL : phase4aLcut K ≤ L) :
    0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  apply verified_beta_groups ts family axes eq K r place ids atlas cut hc hax location _ e he L hL
  exact checked_groups false 20 58 (by decide +kernel) ts K r place bases snaps groups linked checked


theorem verified_gap_matrix (ts : List Target) (family : Family true 20 ts) (axes : AxisTable)
    (eq : (ts.map Target.axis).toArray=axes.asArray) (L : Nat) (r : Phase4AChargeRow) (place : Placement)
    (ids : Array Nat) (atlas : VerifiedBank) (cut : r.cutoff=phase4aKcut L) (hc : r.check=true)
    (hax : coversRow atlas r ids 20 ⟨-2,0,8⟩=true) (location : place.valid r (-2,0,8) axes=true)
    {n : Nat} (bases : TableSlice (fun _ (b : Basis) => b.valid) 0 n)
    (snaps : TableSlice (fun i (v : Snapshot) => v.check (bases.get i) L 12) 0 n)
    (groups : List Group) (linked : List.Forall₂ (fun g t => g.check t true 4 n bases.get=true) groups ts)
    (checked : indexedAll (rowCheck bases.get snaps.get L 12 r place) 0 groups=true)
    (e : ℝ) (he : InRange 22 e) (K : Nat) (hK : phase4aKcut L ≤ K) :
    0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  apply verified_gap_groups ts family axes eq L r place ids atlas cut hc hax location _ e he K hK
  exact checked_groups true 4 12 (by decide +kernel) ts L r place bases snaps groups linked checked

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
