module

public import FormalChemResearch.CoupledCluster.SD.Shift
public import FormalChemResearch.CoupledCluster.Fibre

@[expose] public section
namespace FormalChemResearch.CoupledCluster.Fibre
open CCSD

abbrev Double := CCSD.Exc 5 6 2
abbrev Quad := CCSD.Exc 5 6 4

def summand {R : Type*} [CommRing R] (t : Double → R) (z : Quad) (a : Double) : R :=
  if h : inside a z then
    (-1 : R) ^ crossings a (rest (q:=2) a z h rfl) * (t a * t (rest (q:=2) a z h rfl)) else 0

theorem half {R : Type*} [CommRing R] (t : Double → R) (z : Quad)
    (h : Fin 5) (hh : h ∈ z.1.val) :
    CCSD.wedge rfl t t z = 2 * ∑ a : Double, if h ∈ a.1.val then summand t z a else 0 := by
  let f (a : Part z 2) := summand t z a.val
  let g (a : Part z 2) := if h ∈ a.val.1.val then f a else 0
  have hf (a : Part z 2) : f (partSwap (p:=2) (q:=2) rfl z a) = f a := by
    have ha := a.property
    have hb := (partSwap (p:=2) (q:=2) rfl z a).property
    have he : partSwap (p:=2) (q:=2) rfl z (partSwap (p:=2) (q:=2) rfl z a) = a :=
      (partSwap (p:=2) (q:=2) rfl z).symm_apply_apply a
    unfold f summand
    rw [dite_eq_left hb, dite_eq_left ha]
    change (-1:R) ^ crossings (partSwap (p:=2) (q:=2) rfl z a).val
        (partSwap (p:=2) (q:=2) rfl z (partSwap (p:=2) (q:=2) rfl z a)).val *
        (t (partSwap (p:=2) (q:=2) rfl z a).val * t (partSwap (p:=2) (q:=2) rfl z (partSwap (p:=2) (q:=2) rfl z a)).val) =
      (-1:R)^crossings a.val (partSwap (p:=2) (q:=2) rfl z a).val * (t a.val * t (partSwap (p:=2) (q:=2) rfl z a).val)
    rw [he, crossing_sign a.val (partSwap (p:=2) (q:=2) rfl z a).val Finset.disjoint_sdiff
      Finset.disjoint_sdiff, mul_comm (t a.val)]
  have hs : (∑ a : Double, if h ∈ a.1.val then summand t z a else 0) = ∑ a, g a := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Double => inside a z)]
    conv_rhs => rw [← add_zero (∑ a, g a)]
    congr 1
    apply Finset.sum_eq_zero
    intro a _
    simp [summand,a.property]
  rw [hs, two_mul]
  conv_rhs => lhs; rw [← Equiv.sum_comp (partSwap (p:=2) (q:=2) rfl z) g]
  rw [← Finset.sum_add_distrib, wedge_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm : h ∈ (partSwap (p:=2) (q:=2) rfl z a).val.1.val ↔ h ∉ a.val.1.val :=
    Finset.mem_sdiff.trans (and_iff_right hh)
  simp only [g, hf, hm]
  by_cases ha : h ∈ a.val.1.val <;> simp [ha, f, summand, a.property] <;> rfl

end FormalChemResearch.CoupledCluster.Fibre
