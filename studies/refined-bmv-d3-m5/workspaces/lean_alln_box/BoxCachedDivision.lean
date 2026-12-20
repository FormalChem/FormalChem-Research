import BoxCellDivisionData
import BoxRawGridData

namespace RefinedBMV.AllNCubic.Interior

def boxDivisionCells (d num den : ℕ) (ins outs : Array ℤ) (m : Bool) : Prop :=
  ∀ j : Fin (d+1),
    let v:=ins[j.val]?.getD 0
    (if m then (-1)^j.val*v else v)*(num:ℤ)/((den*22^j.val:ℕ):ℤ)=outs[j.val]?.getD 0

instance (d num den : ℕ) (ins outs : Array ℤ) (m : Bool) :
    Decidable (boxDivisionCells d num den ins outs m) := by unfold boxDivisionCells; infer_instance

def BoxSeedLayout.checkedColumn (c : BoxSeedLayout) (a out : Array ℤ) (packed : ℤ)
    (num den k l : ℕ) (m : Bool) : Prop :=
  (c.degree<a.size ∧ ∀ v ∈ a.toList, 0≤v+c.sourceBase/2 ∧ v+c.sourceBase/2<c.sourceBase) ∧
  boxShiftedColumn c.sourceWidth a=packed ∧
  num=2^c.precision*c.betaCap^k*c.qCap^l ∧
  den=c.betaCap.factorial*c.qCap.factorial*63^k*12^l ∧
  boxDivisionCells c.degree num den a out m

instance (c : BoxSeedLayout) (a out : Array ℤ) (packed : ℤ) (num den k l : ℕ) (m : Bool) :
    Decidable (c.checkedColumn a out packed num den k l m) := by unfold BoxSeedLayout.checkedColumn; infer_instance

theorem box_checked_column (c : BoxSeedLayout) (a out : Array ℤ) (packed : ℤ)
    (num den k l : ℕ) (m : Bool) (h : c.checkedColumn a out packed num den k l m) :
    (c.degree<a.size ∧ ∀ v ∈ a.toList, 0≤v+c.sourceBase/2 ∧ v+c.sourceBase/2<c.sourceBase) ∧
    c.roundedCells a out k l m ∧ boxShiftedColumn c.sourceWidth a=packed := by
  refine ⟨h.1,?_,h.2.1⟩
  intro j
  obtain ⟨hn,hd,hv⟩ := h.2.2
  simpa only [BoxSeedLayout.round,boxSeedDen,←hn,←hd] using hv j

end RefinedBMV.AllNCubic.Interior
