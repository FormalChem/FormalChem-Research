module

public import FormalChemResearch.CoupledCluster.Support.TrivectorFrame

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Matrix Module

namespace FormalChemResearch.CoupledCluster.Trivectors.Trivector

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (ω : Trivector K V)

def sectionTwo (x : V) (w : Fin 4 → V) : Two K :=
  ⟨ev ω x (w 0) (w 1), ev ω x (w 0) (w 2), ev ω x (w 0) (w 3),
    ev ω x (w 1) (w 2), ev ω x (w 1) (w 3), ev ω x (w 2) (w 3)⟩

def readCoords (x y z : V) (w : Fin 4 → V) : Coords K :=
  ⟨![sectionTwo ω x w, sectionTwo ω y w, sectionTwo ω z w],
    ![ev ω (w 1) (w 2) (w 3), -ev ω (w 0) (w 2) (w 3),
      ev ω (w 0) (w 1) (w 3), -ev ω (w 0) (w 1) (w 2)]⟩

def Orth (W : Submodule K V) (x y z : V) : Prop :=
  ∀ u : W, ev ω y z u = 0 ∧ ev ω z x u = 0 ∧ ev ω x y u = 0

/-- A basis of the four-plane annihilated by the first three pair
contractions, together with a unit volume triple complementary to it. -/
def Represents (a : Coords K) : Prop :=
  ∃ (W : Submodule K V) (x y z : V) (w : Fin 4 → W),
    finrank K W = 4 ∧ SpansFour w K ∧ ev ω x y z = 1 ∧
      Orth ω W x y z ∧ a = readCoords ω x y z (W.subtype ∘ w)

def Reduced (a : Coords K) : Prop :=
  Represents ω a ∧ (a.b = (Coords.simple K).b ∨ a.Pivot)

private theorem shear (W : Submodule K V) (x y z : V)
    (ht : ev ω x y z = 1) (ho : Orth ω W x y z) (a b : K) :
    ev ω (x - a • z) (y - b • z) z = 1 ∧
      Orth ω W (x - a • z) (y - b • z) z := by
  have hs (x y u : V) (s : K) :
      ev ω (x - s • z) y u = ev ω x y u - s * ev ω z y u := by
    rw [← cycle, map_sub, map_smul, smul_eq_mul, cycle ω x y u, cycle ω z y u]
  have ht' (x y u : V) (s : K) :
      ev ω x (y - s • z) u = ev ω x y u - s * ev ω x z u := by
    rw [flip, hs, flip ω x y u, flip ω x z u]
    ring
  constructor
  · simp [hs, ht', ht]
  intro u
  obtain ⟨h₁,h₂,h₃⟩ := ho u
  have h₄ : ev ω x z u = 0 := by rw [flip, h₂, neg_zero]
  have h₅ : ev ω z y u = 0 := by rw [flip, h₁, neg_zero]
  simp [hs, ht', h₁, h₂, h₃, h₄, h₅]

variable [FiniteDimensional K V]

private theorem active (W : Submodule K V) (hw : finrank K W = 4) (x y z : V)
    (ht : ev ω x y z = 1) (ho : Orth ω W x y z)
    (he : ∃ a b : W, ev ω z a b ≠ 0) : ∃ a, Reduced ω a := by
  obtain ⟨w, hspan, h, hq, hr, hs, ht'⟩ := split_pair ω W hw z he
  let s := ev ω x (w 0) (w 1)
  let t := ev ω y (w 0) (w 1)
  let a := x - s • z
  let b := y - t • z
  obtain ⟨hab,ho'⟩ := shear ω W x y z ht ho s t
  refine ⟨readCoords ω a b z (W.subtype ∘ w),
    ⟨W,a,b,z,w,hw,hspan,hab,ho',rfl⟩, Or.inr ?_⟩
  have hz (v : V) : ev ω (v - ev ω v (w 0) (w 1) • z) (w 0) (w 1) = 0 := by
    rw [← cycle, map_sub, map_smul, smul_eq_mul, cycle ω v (w 0) (w 1), cycle ω z (w 0) (w 1), h, mul_one, sub_self]
  refine ⟨?_,hz x,hz y⟩
  simp [readCoords, sectionTwo, h, hq, hr, hs, ht']

theorem exists_reduced (hd : finrank K V = 7) (hn : ω ≠ 0) : ∃ a, Reduced ω a := by
  obtain ⟨x,y,z,h⟩ := nonzero_pivot ω hn
  obtain ⟨W,hw,ho⟩ := split_three ω hd x y z h
  by_cases hz : ∃ a b : W, ev ω z a b ≠ 0
  · exact active ω W hw x y z h ho hz
  by_cases hx : ∃ a b : W, ev ω x a b ≠ 0
  · exact active ω W hw y z x ((cycle ω x y z).trans h)
      (fun u => ⟨(ho u).2.1,(ho u).2.2,(ho u).1⟩) hx
  by_cases hy : ∃ a b : W, ev ω y a b ≠ 0
  · exact active ω W hw z x y ((cycle ω y z x).trans ((cycle ω x y z).trans h))
      (fun u => ⟨(ho u).2.2,(ho u).1,(ho u).2.1⟩) hy
  push Not at hx hy hz
  let e := finBasisOfFinrankEq K W hw
  have he : SpansFour e K := by
    intro v
    refine ⟨e.repr v 0, e.repr v 1, e.repr v 2, e.repr v 3, ?_⟩
    simpa only [Fin.sum_univ_four] using (e.sum_repr v).symm
  refine ⟨readCoords ω x y z (W.subtype ∘ e), ⟨W,x,y,z,e,hw,he,h,ho,rfl⟩, .inl ?_⟩
  funext i
  fin_cases i <;> simp [readCoords, sectionTwo, Coords.simple, hx, hy, hz]

theorem represents_basis {a : Coords K} (ha : Represents ω a) (hd : finrank K V = 7) :
    ∃ e : Module.Basis (Fin 3 ⊕ Fin 4) K V,
      ev ω (e (.inl 0)) (e (.inl 1)) (e (.inl 2)) = 1 ∧
      (∀ j, ev ω (e (.inl 1)) (e (.inl 2)) (e (.inr j)) = 0 ∧
        ev ω (e (.inl 2)) (e (.inl 0)) (e (.inr j)) = 0 ∧
        ev ω (e (.inl 0)) (e (.inl 1)) (e (.inr j)) = 0) ∧
      a = readCoords ω (e (.inl 0)) (e (.inl 1)) (e (.inl 2)) (e ∘ Sum.inr) := by
  obtain ⟨W,x,y,z,w,hw,hs,h,ho,he⟩ := ha
  let L := LinearMap.pi ![ev ω y z, ev ω z x, ev ω x y]
  let s := fun t : Fin 3 → K => t 0 • x + t 1 • y + t 2 • z
  have hx : ev ω y z x = 1 := (cycle ω x y z).trans h
  have hy : ev ω z x y = 1 := (cycle ω y z x).trans hx
  have hr (t) : L (s t) = t := by
    funext i
    fin_cases i <;> simp [L, s, h, hx, hy]
  have hd' := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from fun t => ⟨_,hr t⟩),
    finrank_top, finrank_pi, Fintype.card_fin, hd] at hd'
  have hW : W = L.ker := by
    apply Submodule.eq_of_le_of_finrank_eq _ (by omega)
    intro u hu
    apply LinearMap.mem_ker.mpr
    have h0 : ev ω y z u = 0 ∧ ev ω z x u = 0 ∧ ev ω x y u = 0 := ho ⟨u,hu⟩
    funext i
    fin_cases i <;> simp [L, h0.1, h0.2.1, h0.2.2]
  let f : Fin 3 ⊕ Fin 4 → V := Sum.elim ![x,y,z] (W.subtype ∘ w)
  let U := Submodule.span K (Set.range f)
  have hf (i) : f i ∈ U := Submodule.subset_span ⟨i,rfl⟩
  have htop : ⊤ ≤ U := by
    intro u _
    have hv : u - s (L u) ∈ W := by rw [hW, LinearMap.mem_ker, map_sub, hr, sub_self]
    have hv' : u - s (L u) ∈ U := by
      obtain ⟨a,b,c,d,heq⟩ := hs ⟨_,hv⟩
      have heq' := congrArg W.subtype heq
      change u - s (L u) = _ at heq'
      rw [heq', map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ (hf (.inr 0)))
        (U.smul_mem _ (hf (.inr 1)))) (U.smul_mem _ (hf (.inr 2)))) (U.smul_mem _ (hf (.inr 3)))
    have hu : s (L u) ∈ U := U.add_mem (U.add_mem (U.smul_mem _ (hf (.inl 0)))
      (U.smul_mem _ (hf (.inl 1)))) (U.smul_mem _ (hf (.inl 2)))
    exact (sub_add_cancel u (s (L u))) ▸ U.add_mem hv' hu
  refine ⟨basisOfTopLeSpanOfCardEqFinrank f htop (by simp [hd]), ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨h, fun j => ho (w j), he⟩

end

end FormalChemResearch.CoupledCluster.Trivectors.Trivector
