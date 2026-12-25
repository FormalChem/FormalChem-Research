module

public import FormalChemResearch.CoupledCluster.Support.WedgeMinors
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.Tactic.Module

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Matrix Module

namespace FormalChemResearch.CoupledCluster.Trivectors

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The arguments are covectors on the original seven-space. -/
abbrev Trivector (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  AlternatingMap K V K (Fin 3)

namespace Trivector

variable (ω : Trivector K V)

def ev (x y : V) : V →ₗ[K] K where
  toFun := fun z => ω ![x,y,z]
  map_add' z t := by
    change ((ω.curryLeft x).curryLeft y).curryLeft (z+t) ![] = _
    rw [map_add]
    rfl
  map_smul' c z := by
    change ((ω.curryLeft x).curryLeft y).curryLeft (c • z) ![] = _
    rw [map_smul]
    rfl

theorem swap (x y z : V) : ev ω x z y = -ev ω x y z := by
  have e : ![x,y,z] ∘ Equiv.swap 1 2 = ![x,z,y] := by funext i; fin_cases i <;> rfl
  exact (congrArg ω e).symm.trans (ω.map_swap ![x,y,z] (by decide : (1 : Fin 3) ≠ 2))

theorem flip (x y z : V) : ev ω y x z = -ev ω x y z := by
  have e : ![x,y,z] ∘ Equiv.swap 0 1 = ![y,x,z] := by funext i; fin_cases i <;> rfl
  exact (congrArg ω e).symm.trans (ω.map_swap ![x,y,z] (by decide : (0 : Fin 3) ≠ 1))

theorem cycle (x y z : V) : ev ω y z x = ev ω x y z := by
  rw [swap ω y x z, flip, neg_neg]

@[simp] theorem rep (x y : V) : ev ω x y y = 0 :=
  ω.map_eq_zero_of_eq (i := 1) (j := 2) ![x,y,y] rfl (by decide : (1 : Fin 3) ≠ 2)

@[simp] theorem rep' (x y : V) : ev ω x y x = 0 := by rw [flip, rep, neg_zero]

@[simp] theorem rep'' (x y : V) : ev ω x x y = 0 := by rw [swap, rep', neg_zero]

theorem nonzero_pivot (h : ω ≠ 0) : ∃ x y z, ev ω x y z = 1 := by
  have he : ∃ x y z, ev ω x y z ≠ 0 := by
    by_contra! hn
    apply h
    ext v
    have hv : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
    exact (congrArg ω hv).symm.trans (hn _ _ _)
  obtain ⟨x,y,z,hz⟩ := he
  exact ⟨x, y, (ev ω x y z)⁻¹ • z, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]⟩

theorem split_three [FiniteDimensional K V] (hd : finrank K V = 7)
    (x y z : V) (h : ev ω x y z = 1) :
    ∃ W : Submodule K V, finrank K W = 4 ∧
      ∀ u : W, ev ω y z u = 0 ∧ ev ω z x u = 0 ∧ ev ω x y u = 0 := by
  let L := LinearMap.pi ![ev ω y z, ev ω z x, ev ω x y]
  have hx : ev ω y z x = 1 := (cycle ω x y z).trans h
  have hy : ev ω z x y = 1 := (cycle ω y z x).trans hx
  have hs : Function.Surjective L := by
    intro t
    refine ⟨t 0 • x + t 1 • y + t 2 • z, ?_⟩
    funext i
    fin_cases i <;> simp [L, h, hx, hy]
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, Fintype.card_fin, hd] at hr
  refine ⟨L.ker, by omega, fun u => ?_⟩
  have hu : L u = 0 := u.property
  exact ⟨congrFun hu 0, congrFun hu 1, congrFun hu 2⟩

def SpansFour {E : Type*} [AddCommGroup E] (w : Fin 4 → E) (k : Type*)
    [Field k] [Module k E] : Prop :=
  ∀ z : E, ∃ (a b c d : k), z = a • w 0 + b • w 1 + c • w 2 + d • w 3

theorem split_pair (W : Submodule K V) [FiniteDimensional K V] (hd : finrank K W = 4)
    (z : V) (he : ∃ a b : W, ev ω z a b ≠ 0) :
    ∃ w : Fin 4 → W, SpansFour w K ∧ ev ω z (w 0) (w 1) = 1 ∧
      ev ω z (w 0) (w 2) = 0 ∧ ev ω z (w 0) (w 3) = 0 ∧
      ev ω z (w 1) (w 2) = 0 ∧ ev ω z (w 1) (w 3) = 0 := by
  obtain ⟨a,u,hu⟩ := he
  let b := (ev ω z a u)⁻¹ • u
  have hab : ev ω z a b = 1 := by
    simp only [b, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hba : ev ω z b a = -1 := by rw [swap, hab]
  let L := LinearMap.pi ![(ev ω z a).comp W.subtype, (ev ω z b).comp W.subtype]
  have section_eq (t : Fin 2 → K) : L (t 0 • b - t 1 • a) = t := by
    funext i
    fin_cases i <;> simp [L, hab, hba]
  have hs : Function.Surjective L := fun t => ⟨_, section_eq t⟩
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, Fintype.card_fin, hd] at hr
  let e := finBasisOfFinrankEq K L.ker (show finrank K L.ker = 2 by omega)
  have hh (i : Fin 2) : L (e i) = 0 := (e i).property
  refine ⟨![a,b,(e 0).val,(e 1).val], ?_, hab, congrFun (hh 0) 0,
    congrFun (hh 1) 0, congrFun (hh 0) 1, congrFun (hh 1) 1⟩
  intro v
  let t := L v
  let u' : L.ker := ⟨v - (t 0 • b - t 1 • a), by
    rw [LinearMap.mem_ker, map_sub, section_eq]; exact sub_self t⟩
  have hu' := congrArg Subtype.val (e.sum_repr u')
  rw [Fin.sum_univ_two] at hu'
  change e.repr u' 0 • (e 0).val + e.repr u' 1 • (e 1).val =
    v - (t 0 • b - t 1 • a) at hu'
  refine ⟨-t 1,t 0,e.repr u' 0,e.repr u' 1,?_⟩
  change v = -t 1 • a + t 0 • b + e.repr u' 0 • (e 0).val + e.repr u' 1 • (e 1).val
  rw [add_assoc _ (_ • _) (_ • _), hu']
  module

end Trivector

end

end FormalChemResearch.CoupledCluster.Trivectors
