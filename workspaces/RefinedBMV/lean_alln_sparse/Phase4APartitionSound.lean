import Phase4ALowGridSound
import Phase4ARatePartition
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open Finset
noncomputable section

theorem perm_cells (lookup : Nat → Cell) (a b : List Packet)
    (ha : ∀ p ∈ a, p.Linked lookup) (hb : ∀ p ∈ b, p.Linked lookup)
    (sort : (a.flatMap Packet.ids).mergeSort = (b.flatMap Packet.ids).mergeSort) :
    (a.flatMap Packet.cells).Perm (b.flatMap Packet.cells) := by
  have hmap (xs : List Packet) (vs : ∀ p ∈ xs, p.Linked lookup) :
      (xs.flatMap Packet.ids).map lookup = xs.flatMap Packet.cells := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.map_append]
      rw [show p.ids.map lookup = p.cells from vs p (by simp),
            ih (fun t ht => vs t (by simp [ht]))]
  have perm : (a.flatMap Packet.ids).Perm (b.flatMap Packet.ids) := by
    apply (List.mergeSort_perm _ _).symm.trans
    rw [sort]
    exact List.mergeSort_perm _ _
  simpa only [hmap a ha,hmap b hb] using perm.map lookup

private theorem admissible {c : Cell} (h : cellLegal c = true) : c.beta.legal ∧ c.gap.legal := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  simp only [legalRate,decide_eq_true_eq] at a b
  exact ⟨a,b⟩

theorem Column.beta_zero (x : Column) (h : x.Checked) (k l : Nat) (hk : k<18)
    (e : ℝ) (he : 0<e) : (x.packet.cells.map fun c => c.term.moment 20 4 k l e).sum = 0 := by
  have vs (c) (hc : c ∈ x.packet.cells) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.rates c hc)
  apply extend_beta _ x.rate _ _ _ (fun c hc => eq_of_beq (vs c hc).2)
  apply axial_zero _ _ _ _ he (by omega) h.digits h.small (fun c hc => admissible (vs c hc).1)
  rw [two_beta]
  exact eq_of_beq (List.all_eq_true.mp h.low k (List.mem_range.mpr hk))

theorem Row.gap_zero (x : Row) (h : x.Checked) (k l : Nat) (hl : l<5)
    (e : ℝ) (he : 0<e) : (x.packet.cells.map fun c => c.term.moment 20 4 k l e).sum = 0 := by
  have vs (c) (hc : c ∈ x.packet.cells) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.rates c hc)
  apply extend_gap _ x.rate _ _ _ (fun c hc => eq_of_beq (vs c hc).2)
  apply axial_zero _ _ _ _ he (by omega) h.digits h.small (fun c hc => admissible (vs c hc).1)
  rw [two_gap]
  exact eq_of_beq (List.all_eq_true.mp h.low l (List.mem_range.mpr hl))

def columnCells (xs : List Column) := xs.flatMap fun x => x.packet.cells
def rowCells (xs : List Row) := xs.flatMap fun x => x.packet.cells

private theorem joined {ι : Type*} (xs : List ι) (v : ι → List Cell) (f : Cell → ℝ)
    (ok : ∀ x ∈ xs, ((v x).map f).sum=0) : ((xs.flatMap v).map f).sum=0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ok x (by simp),
      ih (fun y hy => ok y (by simp [hy])),zero_add]

private theorem column_mass (xs : List Column) (hc : ∀ x ∈ xs, x.Checked) :
    ((columnCells xs).map Cell.mass).sum ≤ xs.length*2^60 := by
  induction xs with
  | nil => simp [columnCells]
  | cons x xs ih =>
    change ((x.packet.cells++columnCells xs).map Cell.mass).sum ≤ _
    rw [List.map_append,List.sum_append,List.length_cons,Nat.succ_mul]
    have ht := ih (fun y hy => hc y (by simp [hy]))
    have hh := (hc x (by simp)).small
    omega

private theorem column_valid (xs : List Column) (hc : ∀ x ∈ xs, x.Checked) :
    (columnCells xs).all Cell.valid=true := by
  apply List.all_eq_true.mpr
  intro c hc'
  obtain ⟨u,hu,hin⟩ := List.mem_flatMap.mp hc'
  exact List.all_eq_true.mp (hc u hu).digits c hin

private theorem column_legal (xs : List Column) (hc : ∀ x ∈ xs, x.Checked)
    (c : Cell) (hc' : c ∈ columnCells xs) : c.beta.legal ∧ c.gap.legal := by
  obtain ⟨u,hu,hin⟩ := List.mem_flatMap.mp hc'
  exact admissible (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hc u hu).rates c hin)).1

private theorem contract_column (x : Column) (h : x.Checked) (k l : Nat) :
    twoMoment x.packet.cells k l = betaMoment x.packet.cells k * (x.rate.atInt radix)^l := by
  have eq : (x.packet.cells.map fun c => c.digits*(c.beta.atInt radix)^k*(c.gap.atInt radix)^l) =
      (x.packet.cells.map fun c => c.digits*(c.beta.atInt radix)^k*(x.rate.atInt radix)^l) := by
    apply List.map_congr_left; intro c hc
    rw [eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.rates c hc)).2]
  unfold twoMoment betaMoment
  rw [eq,List.sum_map_mul_right]

def middleSum (xs : List Column) (i l : Nat) : Int :=
  (xs.map fun c => (c.middle[i]?.getD 0)*(c.rate.atInt radix)^l).sum

private theorem corners_contract (xs : List Column) (h : ∀ x ∈ xs, x.Checked) (i : Fin 8) (l : Nat) :
    twoMoment (columnCells xs) (18+i.val) l = middleSum xs i.val l := by
  induction xs with
  | nil => simp [columnCells,twoMoment,middleSum]
  | cons x xs ih =>
    have split (a b : List Cell) (k : Nat) :
        twoMoment (a++b) k l = twoMoment a k l+twoMoment b k l := by
      simp [twoMoment,List.map_append,List.sum_append]
    change twoMoment (x.packet.cells++columnCells xs) (18+i.val) l = _
    rw [split,contract_column x (h x (by simp)),(h x (by simp)).middle i,
      ih (fun y hy => h y (by simp [hy]))]
    rfl

theorem partition_vanish (xs : List Column) (ys : List Row) (n : xs.length=85)
    (vc : ∀ x ∈ xs,x.Checked) (vr : ∀ x ∈ ys,x.Checked) (reorder : (columnCells xs).Perm (rowCells ys))
    (corner : ∀ i : Fin 8, ∀ l : Fin 13, 5≤l.val → 18+i.val+l.val<31 → middleSum xs i.val l.val=0)
    (e : ℝ) (he : 0<e) (k l : Nat) (h : k<18 ∨ l<5 ∨ k+l<31) :
    ((columnCells xs).map fun c => c.term.moment 20 4 k l e).sum = 0 := by
  by_cases hk : k<18
  · exact joined xs _ _ (fun x hx => x.beta_zero (vc x hx) k l hk e he)
  by_cases hl : l<5
  · rw [(reorder.map (fun c => c.term.moment 20 4 k l e)).sum_eq]
    exact joined ys _ _ (fun y hy => y.gap_zero (vr y hy) k l hl e he)
  have hkl : k+l<31 := by omega
  let i : Fin 8 := ⟨k-18,by omega⟩
  let j : Fin 13 := ⟨l,by omega⟩
  have keq : 18+i.val=k := by dsimp [i]; omega
  apply zero_of_moment_poly _ _ _ _ he (column_legal xs vc)
  apply moment_poly_zero _ _ _ (by omega) (column_valid xs vc)
  · have hm := column_mass xs vc; rw [n] at hm
    exact hm.trans_lt (by decide +kernel)
  · rw [← keq,corners_contract xs vc i l]
    exact corner i j (by dsimp [j]; omega) (by rw [keq]; exact hkl)

end
end RefinedBMV.AllNCubic.Interior.LowOrders
