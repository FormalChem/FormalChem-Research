import Stage7CClosure.PhaseEdge
import Stage7CClosure.PhaseCover
import Stage7CClosure.PhasePrice100
import Stage7CClosure.PhaseBoundary100
import Stage7CClosure.SignedBatch100
import Stage7CClosure.PhasePrice125
import Stage7CClosure.PhaseBoundary125
import Stage7CClosure.SignedBatch125
import Stage7CClosure.PhasePrice132
import Stage7CClosure.PhaseBoundary132
import Stage7CClosure.SignedBatch132

noncomputable section
namespace Stage7C.Phase
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def fits (e : Edge) (d : Data) :=
  let eq := fun x y : Box => x.lo == y.lo && x.hi == y.hi
  eq e.yd (ofRat d.yd) && eq e.ys (ofRat d.ys) &&
    each (fun k => control d.panel k 0 == control (edgePanel e) k 0) 17

theorem fits_sound {e : Edge} {d : Data} (h : fits e d = true) : e.Fits d.sample := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
  have eq {x y : Box} (h : x.lo = y.lo ∧ x.hi = y.hi) : x = y := by
    cases x; cases y; simp_all only
  refine ⟨(eq h.1.1).symm ▸ ofRat_has _,(eq h.1.2).symm ▸ ofRat_has _,?_⟩
  intro k
  have he := beq_iff_eq.mp (each_lt h.2 k.isLt)
  simp only [Data.sample,net,Fin.val_zero,he]

theorem samples100 (i : Fin 17) :
    sample100.sample.nodeOK (sample100.box 277573048 311127480) i 16 :=
  edge_sound (fits_sound (by decide +kernel)) origin100 rfl rfl (by decide +kernel) i

theorem member100 : sample100.box 277573048 311127480 ∈ (band Signed.signed100.1.1.1).boxes := by
  exact List.mem_cons_self

theorem samples125 (i : Fin 17) :
    sample125.sample.nodeOK (sample125.box 1544252856 1628138936) i 16 :=
  edge_sound (fits_sound (by decide +kernel)) origin125 rfl rfl (by decide +kernel) i

theorem member125 : sample125.box 1544252856 1628138936 ∈ (band Signed.signed125.1.1.1).boxes := by
  exact List.mem_cons_self

theorem samples132 (i : Fin 17) :
    sample132.sample.nodeOK (sample132.box 2114678200 2147483648) i 16 :=
  edge_sound (fits_sound (by decide +kernel)) origin132 rfl rfl (by decide +kernel) i

theorem member132 : sample132.box 2114678200 2147483648 ∈ (band Signed.signed132.1.1.1).boxes := by
  exact List.mem_cons_self

end Stage7C.Phase
