module

public import FormalChemResearch.CoupledCluster.Exterior.Weights

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Graded
open Cartan Chart Certificates Invariants
open Reduction hiding lo hi
open Orbit hiding lo hi
open FormalChemResearch.CoupledCluster.Exterior.Lie
open BigOperators Polynomial Topology
noncomputable section
/-! ## Section 4: Non-Circular 4-Step Graded Jacobson-Morozov on `e_7 ⊂ M_56(C)` -/

/-- Adjoint action `ad(A)` restricted to `e_7 ⊂ M_56(C)`. -/
def adE7 (A : Matrix (Fin 56) (Fin 56) ℂ) (hA : A ∈ e7Subspace) : Module.End ℂ e7Subspace where
  toFun U := ⟨A * U.1 - U.1 * A, e7_bracket_mem hA U.2⟩
  map_add' U V := by apply Subtype.ext; dsimp; noncomm_ring
  map_smul' c U := by apply Subtype.ext; dsimp; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Linear algebra helper: if `B : W →ₗ Dual W` is injective and `T` is `B`-self-adjoint,
then every `w` orthogonal to `ker T` lies in `range T`. -/
theorem mem_range_of_orth_ker_selfAdj {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W]
    (B : W →ₗ[ℂ] Module.Dual ℂ W) (hB_inj : Function.Injective B)
    (T : Module.End ℂ W) (hT_adj : ∀ u v : W, B (T u) v = B u (T v))
    (w : W) (horth : ∀ x ∈ LinearMap.ker T, B w x = 0) :
    ∃ y : W, T y = w := by
  let R : Submodule ℂ (Module.Dual ℂ W) := (LinearMap.range T).map B
  let A : Submodule ℂ (Module.Dual ℂ W) := LinearMap.ker (LinearMap.ker T).subtype.dualMap
  have hRA : R ≤ A := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨x, hx⟩
    change B (T u) x = 0
    rw [hT_adj u x, LinearMap.mem_ker.mp hx, map_zero]
  have hR_dim : Module.finrank ℂ R = Module.finrank ℂ (LinearMap.range T) :=
    (Submodule.equivMapOfInjective B hB_inj (LinearMap.range T)).finrank_eq.symm
  have hsurj_dual : Function.Surjective (LinearMap.ker T).subtype.dualMap := by
    obtain ⟨Wc, hcompl⟩ := Submodule.exists_isCompl (LinearMap.ker T)
    let e := Submodule.prodEquivOfIsCompl (LinearMap.ker T) Wc hcompl
    let pK : W →ₗ[ℂ] LinearMap.ker T := (LinearMap.fst ℂ _ _).comp e.symm.toLinearMap
    intro φ
    refine ⟨φ.comp pK, ?_⟩
    ext ⟨x, hx⟩
    have h1 : e.symm x = (⟨x, hx⟩, 0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change x = x + 0
      rw [add_zero]
    change φ (pK x) = φ ⟨x, hx⟩
    simp [pK, h1]
  have hA_dim : Module.finrank ℂ A = Module.finrank ℂ (LinearMap.range T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.ker T).subtype.dualMap
    rw [LinearMap.range_eq_top.mpr hsurj_dual, finrank_top,
      Subspace.dual_finrank_eq (K := ℂ) (V := LinearMap.ker T),
      Subspace.dual_finrank_eq (K := ℂ) (V := W)] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    change Module.finrank ℂ (LinearMap.ker (LinearMap.ker T).subtype.dualMap) = _
    omega
  have hReqA : R = A := Submodule.eq_of_le_of_finrank_eq hRA (hR_dim.trans hA_dim.symm)
  have hBw_A : B w ∈ A := by
    rw [LinearMap.mem_ker]; ext ⟨x, hx⟩; exact horth x hx
  rw [← hReqA] at hBw_A
  obtain ⟨z, ⟨y, rfl⟩, hz⟩ := hBw_A
  exact ⟨y, hB_inj hz⟩

/-- Polymorphic commutator identity `[D^(m+1), Y] = (m+1) • ((Had - m • 1) * D^m)` for `Module.End`. -/
theorem ad_pow_comm_step {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D Had Yad : Module.End ℂ W)
    (hHD : Had * D - D * Had = (2 : ℂ) • D)
    (hDY : D * Yad - Yad * D = Had) (m : ℕ) :
    D ^ (m + 1) * Yad - Yad * D ^ (m + 1) =
      ((m + 1 : ℕ) : ℂ) • ((Had - (m : ℂ) • (1 : Module.End ℂ W)) * D ^ m) := by
  induction m with
  | zero => simp [hDY]
  | succ m ih =>
    have hDH : D * Had = (Had - (2 : ℂ) • (1 : Module.End ℂ W)) * D := by
      have h1 : Had * D = D * Had + (2 : ℂ) • D := eq_add_of_sub_eq' hHD
      rw [sub_mul, smul_mul_assoc, one_mul, h1, add_sub_cancel_right]
    calc
      D ^ (m + 2) * Yad - Yad * D ^ (m + 2)
        = D * (D ^ (m + 1) * Yad - Yad * D ^ (m + 1)) + (D * Yad - Yad * D) * D ^ (m + 1) := by
            rw [pow_succ', pow_succ']; noncomm_ring
      _ = D * (((m + 1 : ℕ) : ℂ) • ((Had - (m : ℂ) • (1 : Module.End ℂ W)) * D ^ m)) +
            Had * D ^ (m + 1) := by
            rw [ih, hDY]
      _ = ((m + 1 : ℕ) : ℂ) • ((Had - ((m + 2 : ℕ) : ℂ) • (1 : Module.End ℂ W)) * D ^ (m + 1)) +
            Had * D ^ (m + 1) := by
            congr 1
            rw [mul_smul_comm, ← mul_assoc, mul_sub, hDH, mul_smul_comm, mul_one,
              show (m : ℂ) • D = ((m : ℂ) • (1 : Module.End ℂ W)) * D by rw [smul_mul_assoc, one_mul],
              ← sub_mul, mul_assoc, ← pow_succ']
            congr 2
            push_cast; rw [add_smul, sub_sub, add_comm ((2 : ℂ) • (1 : Module.End ℂ W))]
      _ = ((m + 2 : ℕ) : ℂ) • ((Had - ((m + 1 : ℕ) : ℂ) • (1 : Module.End ℂ W)) * D ^ (m + 1)) := by
            rw [← smul_mul_assoc, ← add_mul, ← smul_mul_assoc]
            congr 1
            rw [smul_sub, smul_sub, smul_smul, smul_smul]
            push_cast
            have hc : ((m : ℂ) + 1) * ((m : ℂ) + 2) = ((m : ℂ) + 2) * ((m : ℂ) + 1) := mul_comm _ _
            rw [hc]; module

/-- Any injective endomorphism preserving a finite-dimensional complex submodule is surjective on it. -/
lemma submodule_surj_of_inj {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) (f : Module.End ℂ V)
    (hinv : ∀ u ∈ S, f u ∈ S) (hinj : ∀ u ∈ S, f u = 0 → u = 0)
    (r : V) (hr : r ∈ S) : ∃ z ∈ S, f z = r := by
  have hle : S.map f ≤ S := Submodule.map_le_iff_le_comap.mpr hinv
  have hmap_eq : S.map f = S := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    let b : Module.Basis (Fin (Module.finrank ℂ S)) ℂ S := Module.finBasis ℂ S
    let v : Fin (Module.finrank ℂ S) → V := fun i => f (b i).1
    have hv_li : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum_mem : (∑ i, c i • (b i).1) ∈ S :=
        Submodule.sum_mem S fun i _ => Submodule.smul_mem S (c i) (b i).2
      have hf_sum : f (∑ i, c i • (b i).1) = 0 := by
        rw [map_sum]; simpa [v, map_smul] using hc
      have hzero : (∑ i, c i • (b i).1) = 0 := hinj _ hsum_mem hf_sum
      have hzeroS : (∑ i, c i • b i) = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hzero
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hzeroS
    have hspan_le : Submodule.span ℂ (Set.range v) ≤ S.map f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨(b i).1, (b i).2, rfl⟩
    have hge : Module.finrank ℂ S ≤ Module.finrank ℂ (S.map f) := by
      calc Module.finrank ℂ S = Fintype.card (Fin (Module.finrank ℂ S)) := (Fintype.card_fin _).symm
        _ = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := (finrank_span_eq_card hv_li).symm
        _ ≤ Module.finrank ℂ (S.map f) := Submodule.finrank_mono hspan_le
    exact le_antisymm (Submodule.finrank_mono hle) hge
  have hr_map : r ∈ S.map f := hmap_eq.symm ▸ hr
  exact Submodule.mem_map.mp hr_map


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
