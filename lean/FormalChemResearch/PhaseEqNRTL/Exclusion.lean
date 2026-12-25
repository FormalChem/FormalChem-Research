module

public import FormalChemResearch.PhaseEqNRTL.Strip

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics
namespace Transverse

def cyclePoint (w : Triple) : Triple := ![w 1,w 2,w 0]
def cycleParams (p : RegParams) : RegParams := ⟨p.bc,p.ca,p.ab⟩

theorem cycle_mem {w : Triple} (hw : w ∈ OpenSimplex 3) : cyclePoint w ∈ OpenSimplex 3 := by
  refine ⟨?_,?_⟩
  · intro i; fin_cases i <;> apply hw.1
  · change ∑ i, cyclePoint w i = 1
    simpa [cyclePoint,Fin.sum_univ_three,add_comm,add_assoc,add_left_comm] using
      (show ∑ i, w i = 1 from hw.2)

theorem cycle_cube (w : Triple) : cyclePoint (cyclePoint (cyclePoint w)) = w := by
  ext i; fin_cases i <;> rfl

theorem cycle_gap (p : RegParams) (a : Triple) {w : Triple} (hw : w ∈ OpenSimplex 3) :
    gap (cycleParams p) (cyclePoint a) (cyclePoint w) = gap p a w := by
  rw [gap,gap,regSolGmix_simplex _ (cycle_mem hw).2,regSolGmix_simplex _ hw.2]
  simp [cyclePoint,cycleParams,Fin.sum_univ_three,interaction,plane]
  ring

variable {p : RegParams} {a x y z : Triple}

theorem rotate_contacts (c : Contacts p a x y z) :
    Contacts (cycleParams p) (cyclePoint a) (cyclePoint x) (cyclePoint y) (cyclePoint z) := by
  have inj : Function.Injective cyclePoint := by
    intro u w eq
    rw [← cycle_cube u,← cycle_cube w,eq]
  refine ⟨?_,⟨cycle_mem c.left.1,(cycle_gap p a c.left.1).trans c.left.2⟩,
    ⟨cycle_mem c.middle.1,(cycle_gap p a c.middle.1).trans c.middle.2⟩,
    ⟨cycle_mem c.right.1,(cycle_gap p a c.right.1).trans c.right.2⟩,
    inj.ne c.xy,inj.ne c.yz,inj.ne c.zx⟩
  intro w hw
  have h := cycle_gap p a (cycle_mem (cycle_mem hw))
  rw [cycle_cube] at h
  exact (c.support _ (cycle_mem (cycle_mem hw))).trans_eq h.symm

theorem contacts_of_LLLE (e : IsThreePhaseEquilibrium (regSolChemPot p) x y z) :
    Contacts p (regSolChemPot p x) x y z := by
  have eq (w : Triple) (hw : w ∈ OpenSimplex 3) :
      gap p (regSolChemPot p x) w = tpdFromChemPot (regSolChemPot p) w x := by
    simp only [gap,plane,potentialDifferential_apply,tpdFromChemPot,mul_sub,
      Finset.sum_sub_distrib,regSol_euler p hw.1]
    simp [mul_comm]
  refine ⟨fun w hw => (e.xy.support w hw).trans_eq (eq w hw).symm,
    ⟨e.xy.left,?_⟩,⟨e.xy.right,?_⟩,⟨e.xz.right,?_⟩,e.xy.distinct,e.yz,e.xz.distinct.symm⟩
  · rw [eq _ e.xy.left]; simp [tpdFromChemPot]
  · rw [eq _ e.xy.right]; simp [tpdFromChemPot,e.xy.contact]
  · rw [eq _ e.xz.right]; simp [tpdFromChemPot,e.xz.contact]

end Transverse
open Transverse

theorem regStrip_no_LLLE (p : RegParams) (h : |p.bc| + |p.ab-p.ca| ≤ 1/4) (x y z : Triple) :
    ¬ IsThreePhaseEquilibrium (regSolChemPot p) x y z :=
  fun e => no_contacts _ (contacts_of_LLLE e) h

theorem regStrip_no_LLLE_cyclic (p : RegParams)
    (h : |p.bc| + |p.ab-p.ca| ≤ 1/4 ∨ |p.ca| + |p.bc-p.ab| ≤ 1/4 ∨
      |p.ab| + |p.ca-p.bc| ≤ 1/4) (x y z : Triple) :
    ¬ IsThreePhaseEquilibrium (regSolChemPot p) x y z := by
  intro e
  have c := contacts_of_LLLE e
  rcases h with h|h|h
  · exact no_contacts _ c h
  · exact no_contacts _ (rotate_contacts c) h
  · exact no_contacts _ (rotate_contacts (rotate_contacts c)) h
