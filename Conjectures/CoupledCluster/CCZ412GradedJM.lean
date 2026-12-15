import Conjectures.CoupledCluster.CCZ412E7Lie
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Connected.PathConnected
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Non-Circular Graded Jacobson-Morozov, Dynkin-Kostant Bound, and Open-Orbit Uniqueness

This module proves the three core structural theorems on the Z/2-graded Lie algebra
`e_7 = g_0 ⊕ g_1 ⊂ M_56(C)` from `CCZ412E7Lie`:
1. `e7_graded_jacobson_morozov`: non-circular 4-step finite-dimensional graded Jacobson-Morozov
   theorem producing a graded `sl_2`-triple `(e, h, f)` with `e, f ∈ g_1`, `h ∈ g_0`, together with
   `SL_8(C)`-diagonalization of `H` to descending rational diagonal form, ungraded and graded
   weight-space monotonicity, surjectivity `ad(e) : g_0(h, 0) → g_1(h, 2)`, and trace orthogonality.
2. `e7_characteristic_in_012`: Dynkin-Kostant simple-root bound pulling back the negative simple
   root via `w⁻¹` directly to the original root decomposition at `h` (without lifting `W(E_7)` to
   `Aut(e_7)`), proving `α_i(h') ∈ {0, 1, 2}` for all `i : Fin 7` and `4 * h', 4 * h ∈ Z^8`.
3. `graded_open_orbit_unique`: Euclidean path-connectedness of the surjective locus `U_h` (via
   common zero set of maximal minors along complex lines) and openness of every `Z_{SL_8}(h)`-orbit
   (via block-GL plus single last-row determinant correction and `HasStrictFDerivAt.map_nhds_eq_of_surj`),
   concluding that `U_h` is a single `Z_{SL_8}(h)`-orbit.
-/

namespace W4_CoupledCluster.CCZ412GradedJM

set_option autoImplicit false
set_option maxRecDepth 8192

open Matrix BigOperators Polynomial Topology
open W4_CoupledCluster.CCZ412CompleteIntersection
open W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412AGReduction
open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates
open W4_CoupledCluster.CCZ412CasimirInvariants
open W4_CoupledCluster.CCZ412OrbitDimension
open W4_CoupledCluster.CCZ412E7Lie

noncomputable section

/-! ## Section 0: Abstract 56×56 Matrix Commutator Identities (O(1) without unfolding `phi0`/`phi1`) -/

private theorem mat_comm_add (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B + C) - (B + C) * A = (A * B - B * A) + (A * C - C * A) := by
  noncomm_ring

private theorem mat_comm_add_swap (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B + C) - (B + C) * A = (A * C - C * A) - (B * A - A * B) := by
  noncomm_ring

private theorem mat_jacobi (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B * C - C * B) - (B * C - C * B) * A =
      ((A * B - B * A) * C - C * (A * B - B * A)) +
      (B * (A * C - C * A) - (A * C - C * A) * B) := by
  noncomm_ring

private theorem mat_jacobi_sub (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B * C - C * B) - (B * C - C * B) * A -
      (B * (A * C - C * A) - (A * C - C * A) * B) =
      (A * B - B * A) * C - C * (A * B - B * A) := by
  noncomm_ring

private theorem mat_double_comm_smul_sub (c : ℂ) (E A B : Matrix (Fin 56) (Fin 56) ℂ) :
    E * (E * (c • (A - B)) - (c • (A - B)) * E) - (E * (c • (A - B)) - (c • (A - B)) * E) * E =
      c • ((E * (E * A - A * E) - (E * A - A * E) * E) -
           (E * (E * B - B * E) - (E * B - B * E) * E)) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  refine congrArg (fun x : Matrix (Fin 56) (Fin 56) ℂ => c • x) ?_
  noncomm_ring

private theorem mat_neg_comm (A B : Matrix (Fin 56) (Fin 56) ℂ) :
    -(A * B - B * A) = B * A - A * B := by
  abel

private theorem mat_add_sub_comm (A B C D : Matrix (Fin 56) (Fin 56) ℂ) :
    (A - C) + (B - D) = (A + B) - (C + D) := by
  abel

/-! ## Section 1: Graded Weight Spaces and Explicit Integer Dimension Formulas -/

/-- Complex diagonal `8 × 8` matrix associated to a rational Cartan vector `h : Fin 8 → ℚ`. -/
def diagC (h : Fin 8 → ℚ) : Mat8 ℂ :=
  diagonal (fun a => (h a : ℂ))

theorem diagC_trace (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) :
    (diagC h).trace = 0 := by
  rw [diagC, Matrix.trace_diagonal]
  exact_mod_cast hh

/-- Weight-`k` subspace of `g_0 = sl_8(C)` under `ad(diagC h)`. -/
def g0Weight (h : Fin 8 → ℚ) (k : ℤ) : Submodule ℂ (Mat8 ℂ) where
  carrier := {X : Mat8 ℂ | X.trace = 0 ∧ ∀ a b : Fin 8, h a - h b ≠ (k : ℚ) → X a b = 0}
  zero_mem' := ⟨Matrix.trace_zero _ _, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨hXtr, hX⟩ ⟨hYtr, hY⟩
    exact ⟨by rw [Matrix.trace_add, hXtr, hYtr, add_zero],
      fun a b hab => by simp [hX a b hab, hY a b hab]⟩
  smul_mem' := by
    rintro c X ⟨hXtr, hX⟩
    exact ⟨by rw [Matrix.trace_smul, hXtr, smul_zero],
      fun a b hab => by simp [hX a b hab]⟩

/-- Weight-`k` subspace of `g_1 = Λ^4(C^8)` under `ad(diagC h)`. -/
def g1Weight (h : Fin 8 → ℚ) (k : ℤ) : Submodule ℂ Z412Alpha where
  carrier := {α : Z412Alpha | ∀ q : Fin 70, (∑ i : Fin 4, h (bridgeRowDigit q i)) ≠ (k : ℚ) → α q = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro α β hα hβ q hq
    simp [hα q hq, hβ q hq]
  smul_mem' := by
    intro c α hα q hq
    simp [hα q hq]

/-- Weight-`k` subspace of `e_7 ⊂ M_56(C)` under `ad(phi0 (diagC h))`. -/
def e7Weight (h : Fin 8 → ℚ) (k : ℤ) : Submodule ℂ (Matrix (Fin 56) (Fin 56) ℂ) where
  carrier := {U | U ∈ e7Subspace ∧ phi0 (diagC h) * U - U * phi0 (diagC h) = (k : ℂ) • U}
  zero_mem' := ⟨e7Subspace.zero_mem, by simp⟩
  add_mem' := by
    rintro U V ⟨hU, hUe⟩ ⟨hV, hVe⟩
    refine ⟨e7Subspace.add_mem hU hV, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, smul_add, ← hUe, ← hVe]
    abel
  smul_mem' := by
    rintro c U ⟨hU, hUe⟩
    refine ⟨e7Subspace.smul_mem c hU, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hUe, smul_comm]

theorem mem_g0Weight_iff_bracket (h : Fin 8 → ℚ) (k : ℤ) (X : Mat8 ℂ) :
    X ∈ g0Weight h k ↔ X.trace = 0 ∧ diagC h * X - X * diagC h = (k : ℂ) • X := by
  constructor
  · rintro ⟨hXtr, hX⟩
    refine ⟨hXtr, ?_⟩
    ext a b
    simp only [Matrix.sub_apply, diagC, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hab : h a - h b = (k : ℚ)
    · have habC : (h a : ℂ) - (h b : ℂ) = (k : ℂ) := by exact_mod_cast hab
      linear_combination X a b * habC
    · rw [hX a b hab]; ring
  · rintro ⟨hXtr, hbr⟩
    refine ⟨hXtr, fun a b hab => ?_⟩
    have he := congrFun (congrFun hbr a) b
    simp only [Matrix.sub_apply, diagC, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul] at he
    have hne : ((h a : ℂ) - (h b : ℂ)) - (k : ℂ) ≠ 0 := by
      intro hz
      apply hab
      have hC : ((h a - h b : ℚ) : ℂ) = ((k : ℚ) : ℂ) := by
        push_cast; linear_combination hz
      exact_mod_cast hC
    have hmul : (((h a : ℂ) - (h b : ℂ)) - (k : ℂ)) * X a b = 0 := by linear_combination he
    exact (mul_eq_zero.mp hmul).resolve_left hne

theorem mem_g1Weight_iff_infAct (h : Fin 8 → ℚ) (k : ℤ) (α : Z412Alpha) :
    α ∈ g1Weight h k ↔ sl8InfAct (diagC h) α = (k : ℂ) • α := by
  constructor
  · intro hα
    funext q
    rw [diagC, sl8InfAct_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hq : (∑ i : Fin 4, h (bridgeRowDigit q i)) = (k : ℚ)
    · have hqC : (∑ i : Fin 4, (h (bridgeRowDigit q i) : ℂ)) = (k : ℂ) := by exact_mod_cast hq
      rw [hqC]
    · rw [hα q hq, mul_zero, mul_zero]
  · intro hact q hq
    have he := congrFun hact q
    rw [diagC, sl8InfAct_diagonal, Pi.smul_apply, smul_eq_mul] at he
    have hne : (∑ i : Fin 4, (h (bridgeRowDigit q i) : ℂ)) - (k : ℂ) ≠ 0 := by
      intro hz
      apply hq
      have hC : ((∑ i : Fin 4, h (bridgeRowDigit q i) : ℚ) : ℂ) = ((k : ℚ) : ℂ) := by
        push_cast; linear_combination hz
      exact_mod_cast hC
    have hmul : ((∑ i : Fin 4, (h (bridgeRowDigit q i) : ℂ)) - (k : ℂ)) * α q = 0 := by
      linear_combination he
    exact (mul_eq_zero.mp hmul).resolve_left hne

theorem mem_e7Weight_iff (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) (k : ℤ)
    (U : Matrix (Fin 56) (Fin 56) ℂ) :
    U ∈ e7Weight h k ↔
      ∃ (X : Mat8 ℂ) (α : Z412Alpha), X ∈ g0Weight h k ∧ α ∈ g1Weight h k ∧ U = phi0 X + phi1 α := by
  have htr : (diagC h).trace = 0 := diagC_trace h hh
  constructor
  · rintro ⟨⟨X, α, hXtr, rfl⟩, hbr⟩
    have h1 : phi0 (diagC h * X - X * diagC h - (k : ℂ) • X) +
        phi1 (sl8InfAct (diagC h) α - (k : ℂ) • α) = 0 := by
      rw [phi0_sub, phi0_smul, phi1_sub, phi1_smul, ← bracket_phi0_phi0,
        ← bracket_phi0_phi1 (diagC h) htr α]
      have hl := mat_comm_add (phi0 (diagC h)) (phi0 X) (phi1 α)
      rw [hl] at hbr
      rw [smul_add] at hbr
      rw [mat_add_sub_comm]
      exact sub_eq_zero.mpr hbr
    have htr' : (diagC h * X - X * diagC h - (k : ℂ) • X).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self,
        Matrix.trace_smul, hXtr, smul_zero, sub_zero]
    obtain ⟨hXeq, hαeq⟩ := phi0_add_phi1_eq_zero htr' h1
    refine ⟨X, α, (mem_g0Weight_iff_bracket h k X).mpr ⟨hXtr, sub_eq_zero.mp hXeq⟩,
      (mem_g1Weight_iff_infAct h k α).mpr (sub_eq_zero.mp hαeq), rfl⟩
  · rintro ⟨X, α, hX, hα, rfl⟩
    obtain ⟨hXtr, hXbr⟩ := (mem_g0Weight_iff_bracket h k X).mp hX
    have hαbr := (mem_g1Weight_iff_infAct h k α).mp hα
    refine ⟨⟨X, α, hXtr, rfl⟩, ?_⟩
    rw [mat_comm_add, bracket_phi0_phi0, bracket_phi0_phi1 (diagC h) htr α, hXbr, hαbr,
      phi0_smul, phi1_smul, smul_add]

/-- Computable integer dimension of `g_0(h, k)`. -/
def g0WeightDim (h : Fin 8 → ℚ) (k : ℤ) : ℕ :=
  (if k = 0 then 7 else 0) +
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 ≠ p.2 ∧ h p.1 - h p.2 = (k : ℚ)).card

/-- Computable integer dimension of `g_1(h, k)`. -/
def g1WeightDim (h : Fin 8 → ℚ) (k : ℤ) : ℕ :=
  (Finset.univ.filter fun q : Fin 70 => (∑ i : Fin 4, h (bridgeRowDigit q i)) = (k : ℚ)).card

/-- Computable integer dimension of `e_7(h, k)`. -/
def e7WeightDim (h : Fin 8 → ℚ) (k : ℤ) : ℕ :=
  g0WeightDim h k + g1WeightDim h k

theorem finrank_g1Weight (h : Fin 8 → ℚ) (k : ℤ) :
    Module.finrank ℂ (g1Weight h k) = g1WeightDim h k := by
  let S := Finset.univ.filter fun q : Fin 70 => (∑ i : Fin 4, h (bridgeRowDigit q i)) = (k : ℚ)
  let e : g1Weight h k ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun α q => α.1 q.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨fun q => if hq : q ∈ S then v ⟨q, hq⟩ else 0, by
        intro q hne
        have hnot : q ∉ S := by simp [S, hne]
        simp [hnot]⟩
      left_inv := fun α => by
        apply Subtype.ext; funext q
        by_cases hq : q ∈ S
        · simp [hq]
        · simp only [hq, dite_false]
          have hne : (∑ i : Fin 4, h (bridgeRowDigit q i)) ≠ (k : ℚ) := by
            simpa [S] using hq
          exact (α.2 q hne).symm
      right_inv := fun v => by
        funext q
        simp [q.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rfl

theorem finrank_g0Weight (h : Fin 8 → ℚ) (k : ℤ) :
    Module.finrank ℂ (g0Weight h k) = g0WeightDim h k := by
  let P := Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 ≠ p.2 ∧ h p.1 - h p.2 = (k : ℚ)
  by_cases hk : k = 0
  · subst hk
    let e : g0Weight h 0 ≃ₗ[ℂ] ((Fin 7 → ℂ) × (P → ℂ)) :=
      { toFun := fun X => (fun i => X.1 i.castSucc i.castSucc, fun p => X.1 p.1.1 p.1.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun uv =>
          ⟨Matrix.of fun a b =>
            if hab : a = b then
              if ha : a.val < 7 then uv.1 ⟨a.val, ha⟩ else -(∑ i : Fin 7, uv.1 i)
            else
              if hp : (a, b) ∈ P then uv.2 ⟨(a, b), hp⟩ else 0, by
            refine ⟨?_, ?_⟩
            · rw [Matrix.trace]
              simp only [Matrix.diag, Matrix.of_apply, dite_true]
              rw [Fin.sum_univ_castSucc]
              simp
            · intro a b hne
              have hab : a ≠ b := by rintro rfl; simp at hne
              have hne' : h a - h b ≠ (0 : ℚ) := by simpa using hne
              have hnot : (a, b) ∉ P := by simp [P, hne']
              simp [hab, hnot]⟩
        left_inv := fun X => by
          apply Subtype.ext; ext a b
          by_cases hab : a = b
          · subst hab
            by_cases ha : a.val < 7
            · simp [ha]
            · have ha7 : a = Fin.last 7 := Fin.ext (by change a.val = 7; omega)
              subst ha7
              simp only [Matrix.of_apply, dite_true, ha, dite_false]
              have htr := X.2.1
              rw [Matrix.trace, Fin.sum_univ_castSucc] at htr
              simp only [Matrix.diag] at htr
              linear_combination -htr
          · by_cases hp : (a, b) ∈ P
            · simp [hab, hp]
            · simp only [Matrix.of_apply, hab, hp, dite_false]
              have hne : h a - h b ≠ (0 : ℚ) := by
                intro hz; exact hp (by simp [P, hab, hz])
              exact (X.2.2 a b (by simpa using hne)).symm
        right_inv := fun uv => by
          apply Prod.ext
          · funext i
            simp [i.isLt]
          · funext p
            have hne : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp p.2).2.1
            simp [hne, p.2] }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    simp [g0WeightDim, P]
  · let e : g0Weight h k ≃ₗ[ℂ] (P → ℂ) :=
      { toFun := fun X p => X.1 p.1.1 p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v =>
          ⟨Matrix.of fun a b => if hp : (a, b) ∈ P then v ⟨(a, b), hp⟩ else 0, by
            refine ⟨?_, ?_⟩
            · rw [Matrix.trace]
              refine Finset.sum_eq_zero fun a _ => ?_
              have hnot : (a, a) ∉ P := by simp [P]
              simp [Matrix.diag, hnot]
            · intro a b hne
              have hnot : (a, b) ∉ P := by simp [P, hne]
              simp [hnot]⟩
        left_inv := fun X => by
          apply Subtype.ext; ext a b
          by_cases hp : (a, b) ∈ P
          · simp [hp]
          · simp only [Matrix.of_apply, hp, dite_false]
            have hne : h a - h b ≠ (k : ℚ) := by
              intro hz
              by_cases hab : a = b
              · subst hab; simp at hz; exact hk (by exact_mod_cast hz.symm)
              · exact hp (by simp [P, hab, hz])
            exact (X.2.2 a b hne).symm
        right_inv := fun v => by
          funext p; simp [p.2] }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    simp [g0WeightDim, hk, P]

theorem finrank_e7Weight (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) (k : ℤ) :
    Module.finrank ℂ (e7Weight h k) = e7WeightDim h k := by
  let e : (g0Weight h k × g1Weight h k) ≃ₗ[ℂ] e7Weight h k :=
    { toFun := fun p => ⟨phi0 p.1.1 + phi1 p.2.1,
        (mem_e7Weight_iff h hh k _).mpr ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩⟩
      map_add' := fun p q => by
        apply Subtype.ext; dsimp; rw [phi0_add, phi1_add, add_add_add_comm]
      map_smul' := fun c p => by
        apply Subtype.ext; dsimp; rw [phi0_smul, phi1_smul, smul_add]
      invFun := fun U =>
        let hmem := (mem_e7Weight_iff h hh k U.1).mp U.2
        (⟨Classical.choose hmem, (Classical.choose_spec (Classical.choose_spec hmem)).1⟩,
         ⟨Classical.choose (Classical.choose_spec hmem),
          (Classical.choose_spec (Classical.choose_spec hmem)).2.1⟩)
      left_inv := fun p => by
        dsimp only
        set U : e7Weight h k := ⟨phi0 p.1.1 + phi1 p.2.1,
          (mem_e7Weight_iff h hh k _).mpr ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩⟩
        have hmem := (mem_e7Weight_iff h hh k U.1).mp U.2
        set X := Classical.choose hmem
        set α := Classical.choose (Classical.choose_spec hmem)
        obtain ⟨hX, hα, heq⟩ := Classical.choose_spec (Classical.choose_spec hmem)
        have hsub : phi0 (X - p.1.1) + phi1 (α - p.2.1) = 0 := by
          rw [phi0_sub, phi1_sub, mat_add_sub_comm]
          exact sub_eq_zero.mpr heq.symm
        have htr : (X - p.1.1).trace = 0 := by
          rw [Matrix.trace_sub, hX.1, p.1.2.1, sub_self]
        obtain ⟨hX0, hα0⟩ := phi0_add_phi1_eq_zero htr hsub
        apply Prod.ext
        · exact Subtype.ext (sub_eq_zero.mp hX0)
        · exact Subtype.ext (sub_eq_zero.mp hα0)
      right_inv := fun U => by
        apply Subtype.ext
        have hmem := (mem_e7Weight_iff h hh k U.1).mp U.2
        exact (Classical.choose_spec (Classical.choose_spec hmem)).2.2.symm }
  rw [← e.finrank_eq, Module.finrank_prod, finrank_g0Weight, finrank_g1Weight, e7WeightDim]

theorem e7WeightDim_eq_root_card (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) (k : ℤ) :
    e7WeightDim h k = (if k = 0 then 7 else 0) +
      (Finset.univ.filter fun r : E7RootIdx => innerQ (rootVec r) h = (k : ℚ)).card := by
  unfold e7WeightDim g0WeightDim g1WeightDim
  rw [add_assoc]
  refine congrArg ((if k = 0 then 7 else 0) + ·) ?_
  let S0 := Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 ≠ p.2 ∧ h p.1 - h p.2 = (k : ℚ)
  let S1 := Finset.univ.filter fun q : Fin 70 => (∑ i : Fin 4, h (bridgeRowDigit q i)) = (k : ℚ)
  let R := Finset.univ.filter fun r : E7RootIdx => innerQ (rootVec r) h = (k : ℚ)
  let isG0 : E7RootIdx → Bool := fun r => match r with | .g0 _ _ _ => true | .g1 _ => false
  let R0 := R.filter fun r => isG0 r = true
  let R1 := R.filter fun r => isG0 r = false
  have hpart : R.card = R0.card + R1.card := by
    rw [← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun r => ?_)
      cases r <;> simp [R0, R1, isG0]
    · rw [Finset.disjoint_left]; intro r h0 h1; cases r <;> simp [R0, R1, isG0] at h0 h1
  rw [hpart]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.card_bij (fun p hp => E7RootIdx.g0 p.1 p.2 (Finset.mem_filter.mp hp).2.1)
      ?_ ?_ ?_
    · intro p hp
      obtain ⟨hne, heq⟩ := (Finset.mem_filter.mp hp).2
      simp only [R0, R, isG0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [rootVec_g0_pairing]; exact heq, trivial⟩
    · intro p1 _ p2 _ heq
      cases p1; cases p2; simp only [E7RootIdx.g0.injEq] at heq; exact Prod.ext heq.1 heq.2
    · intro r hr
      cases r with
      | g0 a b hab =>
        have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        rw [rootVec_g0_pairing] at hr'
        exact ⟨(a, b), by simp [hab, hr'], rfl⟩
      | g1 q => simp [R0, isG0] at hr
  · refine Finset.card_bij (fun q _ => E7RootIdx.g1 q) ?_ ?_ ?_
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      simp only [R1, R, isG0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [rootVec_g1_pairing q h hh]; exact hq', trivial⟩
    · intro q1 _ q2 _ heq; cases heq; rfl
    · intro r hr
      cases r with
      | g0 a b hab => simp [R1, isG0] at hr
      | g1 q =>
        have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        rw [rootVec_g1_pairing q h hh] at hr'
        exact ⟨q, by simp [hr'], rfl⟩

/-- Ungraded `e_7` weight-space dimensions are `W(E_7)`-invariant. -/
theorem e7WeightDim_weylAct (w : List (Fin 7)) (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (k : ℤ) :
    e7WeightDim (weylAct w h) k = e7WeightDim h k := by
  rw [e7WeightDim_eq_root_card _ (weylAct_sum_zero w h hh), e7WeightDim_eq_root_card h hh]
  refine congrArg ((if k = 0 then 7 else 0) + ·) ?_
  refine Finset.card_bij (fun r _ => weylRootPerm w.reverse r) ?_ ?_ ?_
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rootVec_weylRootPerm, ← weylAct_innerQ_adj w (rootVec r) h]
    exact hr'
  · intro r1 _ r2 _ heq
    have h1 := congrArg rootVec heq
    rw [rootVec_weylRootPerm, rootVec_weylRootPerm] at h1
    have h2 := congrArg (weylAct w) h1
    rw [weylAct_reverse_right, weylAct_reverse_right] at h2
    exact rootVec_injective h2
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    refine ⟨weylRootPerm w r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [rootVec_weylRootPerm, weylAct_innerQ]
      exact hr'
    · apply rootVec_injective
      rw [rootVec_weylRootPerm, rootVec_weylRootPerm, weylAct_reverse_left]

/-! ## Section 2: Finite-Dimensional Nilpotency and Step-1 Flag-Trace Telescoping -/

/-- The trace of any nilpotent endomorphism of a finite-dimensional complex space is zero. -/
theorem trace_eq_zero_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (N : Module.End ℂ V) (hN : IsNilpotent N) :
    LinearMap.trace ℂ V N = 0 := by
  obtain ⟨m, hm⟩ := hN
  induction hdim : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases hd0 : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hdim.trans hd0)
      have hN0 : N = 0 := Subsingleton.elim N 0
      rw [hN0, map_zero]
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (M := V)
        (hdim ▸ Nat.pos_of_ne_zero hd0)
      have hker_ne : LinearMap.ker N ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective N := LinearMap.ker_eq_bot.mp hbot
        have hinj_pow : ∀ r : ℕ, Function.Injective (N ^ r) := by
          intro r
          induction r with
          | zero => exact Function.injective_id
          | succ k ihk =>
            intro x y h
            exact ihk (hinj (by simpa [pow_succ', mul_apply_eq_comp] using h))
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have h0 : (N ^ m) v = (N ^ m) 0 := by rw [hm]; simp
        exact hv (hinj_pow m h0)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let L : Submodule ℂ V := Submodule.span ℂ {v}
      obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
      have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      have hW_dim : Module.finrank ℂ W < d := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hLW
        rw [hL_dim, hdim] at hsum
        omega
      let eLW : (L × W) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl L W hLW
      let pL : V →ₗ[ℂ] L := (LinearMap.fst ℂ L W).comp eLW.symm.toLinearMap
      let pW : V →ₗ[ℂ] W := (LinearMap.snd ℂ L W).comp eLW.symm.toLinearMap
      have hdecomp_all : ∀ x : V, (pL x : V) + (pW x : V) = x := fun x => eLW.apply_symm_apply x
      have hpW_self : ∀ w : W, pW w.1 = w := fun w => by
        have h1 : eLW.symm w.1 = (0, w) := by
          apply eLW.injective
          rw [eLW.apply_symm_apply]
          change (w : V) = (0 : V) + (w : V)
          rw [zero_add]
        simp [pW, h1]
      let N_W : Module.End ℂ W := pW.comp (N.comp W.subtype)
      have hNW_pow : ∀ k : ℕ, ∀ w : W, (N_W ^ k) w = pW ((N ^ k) w.1) := by
        intro k
        induction k with
        | zero => intro w; simpa using (hpW_self w).symm
        | succ k ihk =>
          intro w
          rw [pow_succ', mul_apply_eq_comp, ihk, pow_succ', mul_apply_eq_comp]
          dsimp [N_W]
          have hdecomp := hdecomp_all ((N ^ k) w.1)
          have hNL : N (pL ((N ^ k) w.1) : V) = 0 := by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (pL ((N ^ k) w.1)).2
            rw [← hc, map_smul, LinearMap.mem_ker.mp hv_mem, smul_zero]
          have hN_eq : N (pW ((N ^ k) w.1) : V) = N ((N ^ k) w.1) := by
            have := congrArg N hdecomp
            rw [map_add, hNL, zero_add] at this
            exact this
          rw [hN_eq]
      have hNW_nilp : N_W ^ m = 0 := by
        ext w; rw [hNW_pow, hm]; simp
      have htr_NW : LinearMap.trace ℂ W N_W = 0 := ih _ hW_dim N_W hNW_nilp rfl
      have hsum_proj : L.subtype.comp pL + W.subtype.comp pW = LinearMap.id := by
        ext x; exact hdecomp_all x
      have hsplit : N = (L.subtype.comp (pL.comp N)) + (W.subtype.comp (pW.comp N)) := by
        calc
          N = LinearMap.id.comp N := rfl
          _ = (L.subtype.comp pL + W.subtype.comp pW).comp N := by rw [hsum_proj]
          _ = (L.subtype.comp (pL.comp N)) + (W.subtype.comp (pW.comp N)) := by
            simp [LinearMap.add_comp, LinearMap.comp_assoc]
      have htrL : LinearMap.trace ℂ L ((pL.comp N).comp L.subtype) = 0 := by
        have hz : (pL.comp N).comp L.subtype = 0 := by
          ext ⟨x, hx⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          simp [LinearMap.mem_ker.mp hv_mem]
        rw [hz, map_zero]
      calc
        LinearMap.trace ℂ V N
          = LinearMap.trace ℂ V (L.subtype.comp (pL.comp N)) +
            LinearMap.trace ℂ V (W.subtype.comp (pW.comp N)) := by
              conv_lhs => rw [hsplit]
              exact map_add _ _ _
        _ = LinearMap.trace ℂ L ((pL.comp N).comp L.subtype) +
            LinearMap.trace ℂ W ((pW.comp N).comp W.subtype) := by
              rw [LinearMap.trace_comp_comm' L.subtype (pL.comp N),
                LinearMap.trace_comp_comm' W.subtype (pW.comp N)]
        _ = 0 + 0 := by rw [htrL]; exact congrArg (0 + ·) htr_NW
        _ = 0 := add_zero 0

/-- If `tr(C^k) = 0` for all `k ≥ 1` on a finite-dim complex space, then `C` is nilpotent. -/
theorem isNilpotent_of_trace_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (C : Module.End ℂ V)
    (htr : ∀ k : ℕ, 1 ≤ k → LinearMap.trace ℂ V (C ^ k) = 0) :
    IsNilpotent C := by
  classical
  have htr_poly : ∀ P : Polynomial ℂ, P.coeff 0 = 0 →
      LinearMap.trace ℂ V (Polynomial.aeval C P) = 0 := by
    intro P hP0
    rw [Polynomial.as_sum_range_C_mul_X_pow P, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [hP0]
    · rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        htr k (Nat.pos_of_ne_zero hk), smul_zero]
  -- Every generalized eigenspace `maxGenEigenspace μ` with `μ ∉ C.charpoly.roots` is `⊥`.
  let S : Finset ℂ := C.charpoly.roots.toFinset
  have hbot_of_not_mem : ∀ μ : ℂ, μ ∉ S → C.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    -- Extract an eigenvector in `maxGenEigenspace μ`, which is a root of `C.charpoly`.
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Module.End.mem_maxGenEigenspace] at hv_mem
    obtain ⟨k, hk⟩ := hv_mem
    have hpos : ∃ j : ℕ, ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ j) v = 0 := ⟨k, hk⟩
    let m := Nat.find hpos
    have hm0 : ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ m) v = 0 := Nat.find_spec hpos
    have hm_pos : 0 < m := by
      by_contra h0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm_eq, pow_zero] at hm0
      exact hv_ne hm0
    let w : V := ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ (m - 1)) v
    have hw_ne : w ≠ 0 := Nat.find_min hpos (Nat.sub_lt hm_pos Nat.one_pos)
    have hw_eig : C w = μ • w := by
      have h1 : (C - algebraMap ℂ (Module.End ℂ V) μ) w = 0 := by
        have : (C - algebraMap ℂ (Module.End ℂ V) μ) w =
            ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ m) v := by
          change ((C - algebraMap ℂ (Module.End ℂ V) μ) *
            (C - algebraMap ℂ (Module.End ℂ V) μ) ^ (m - 1)) v = _
          rw [← pow_succ', Nat.sub_add_cancel hm_pos]
        rw [this, hm0]
      simpa [LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, sub_eq_zero] using h1
    have hhas : C.HasEigenvalue μ :=
      Module.End.hasEigenvalue_iff.mpr fun hbot => by
        have hmem : w ∈ C.eigenspace μ := Module.End.mem_eigenspace_iff.mpr hw_eig
        rw [hbot] at hmem
        exact hw_ne hmem
    have hroot : C.charpoly.IsRoot μ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly C μ).mp hhas
    have hne_poly : C.charpoly ≠ 0 := (LinearMap.charpoly_monic C).ne_zero
    exact hμ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_poly).mpr hroot))
  have htop_S : (⨆ μ ∈ S, C.maxGenEigenspace μ) = ⊤ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top C]
    apply le_antisymm
    · exact iSup₂_le fun μ _ => le_iSup C.maxGenEigenspace μ
    · refine iSup_le fun μ => ?_
      by_cases hμ : μ ∈ S
      · exact le_biSup C.maxGenEigenspace hμ
      · rw [hbot_of_not_mem μ hμ]; exact bot_le
  -- Uniform exponent `n` killing `C - μ • 1` on `C.maxGenEigenspace μ` for every `μ ∈ S` (no finrank-lemma name needed!).
  have hex_exp (μ : ℂ) : ∃ k : ℕ, ∀ y ∈ C.maxGenEigenspace μ, ((C - μ • (1 : Module.End ℂ V)) ^ k) y = 0 := by
    let d := Module.finrank ℂ (C.maxGenEigenspace μ)
    let b : Module.Basis (Fin d) ℂ (C.maxGenEigenspace μ) := Module.finBasis ℂ (C.maxGenEigenspace μ)
    have hbi : ∀ i : Fin d, ∃ k : ℕ, ((C - μ • (1 : Module.End ℂ V)) ^ k) (b i).1 = 0 := by
      intro i
      have h2 := (b i).2
      rw [Module.End.mem_maxGenEigenspace] at h2
      exact h2
    choose ki hki using hbi
    refine ⟨Finset.univ.sup ki, fun y hy => ?_⟩
    have hy_sum : y = ∑ i : Fin d, b.repr ⟨y, hy⟩ i • (b i).1 := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1.symm
    rw [hy_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have hle : ki i ≤ Finset.univ.sup ki := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, add_comm, pow_add, mul_apply_eq_comp, hki i, map_zero, smul_zero]
  choose kexp hkexp using hex_exp
  let n : ℕ := S.sup kexp
  have hkill_S (μ : ℂ) (hμ : μ ∈ S) (y : V) (hy : y ∈ C.maxGenEigenspace μ) :
      ((C - μ • (1 : Module.End ℂ V)) ^ n) y = 0 := by
    have hle : kexp μ ≤ n := Finset.le_sup hμ
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, add_comm, pow_add, mul_apply_eq_comp, hkexp μ y hy, map_zero]
  -- Now show every `μ₀ ∈ S` must be `0`.
  have hS_zero : ∀ μ₀ ∈ S, μ₀ = 0 := by
    intro μ₀ hμ₀
    by_contra hne0
    let Q : Polynomial ℂ := Polynomial.X * ∏ μ ∈ S.erase μ₀, (Polynomial.X - Polynomial.C μ) ^ n
    have hQ0 : Q.coeff 0 = 0 := by simp [Q]
    have htrQ : LinearMap.trace ℂ V (Polynomial.aeval C Q) = 0 := htr_poly Q hQ0
    let W : Submodule ℂ V := C.maxGenEigenspace μ₀
    let W' : Submodule ℂ V := ⨆ μ ∈ S.erase μ₀, C.maxGenEigenspace μ
    have hcompl : IsCompl W W' := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hx hx'
        have hind := C.independent_maxGenEigenspace
        have hdisj : Disjoint (C.maxGenEigenspace μ₀) (⨆ μ ∈ ({μ₀}ᶜ : Set ℂ), C.maxGenEigenspace μ) :=
          hind.disjoint_biSup (by simp)
        have hle : W' ≤ ⨆ μ ∈ ({μ₀}ᶜ : Set ℂ), C.maxGenEigenspace μ :=
          iSup₂_le fun μ hμ => le_biSup C.maxGenEigenspace (Finset.ne_of_mem_erase hμ)
        exact (Submodule.disjoint_def.mp hdisj) x hx (hle hx')
      · rw [codisjoint_iff]
        have hsup : W ⊔ W' = ⨆ μ ∈ S, C.maxGenEigenspace μ := by
          apply le_antisymm
          · exact sup_le (le_biSup C.maxGenEigenspace hμ₀)
              (iSup₂_le fun μ hμ => le_biSup C.maxGenEigenspace (Finset.mem_of_mem_erase hμ))
          · refine iSup₂_le fun μ hμ => ?_
            by_cases heq : μ = μ₀
            · subst heq; exact le_sup_left
            · exact le_trans (le_biSup C.maxGenEigenspace (Finset.mem_erase.mpr ⟨heq, hμ⟩)) le_sup_right
        rw [hsup, htop_S]
    -- `aeval C Q` annihilates `W'` and preserves `W`.
    have hQ_W' : ∀ x ∈ W', Polynomial.aeval C Q x = 0 := by
      have hkill_one (μ : ℂ) (hμ : μ ∈ S.erase μ₀) (y : V) (hy : y ∈ C.maxGenEigenspace μ) :
          Polynomial.aeval C Q y = 0 := by
        have hfactor : (Polynomial.X - Polynomial.C μ) ^ n ∣ Q :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hμ) _
        obtain ⟨R, hR⟩ := hfactor
        rw [hR, mul_comm, map_mul, mul_apply_eq_comp]
        have hpow : Polynomial.aeval C ((Polynomial.X - Polynomial.C μ) ^ n) y = 0 := by
          simpa [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one] using hkill_S μ (Finset.mem_of_mem_erase hμ) y hy
        rw [hpow, map_zero]
      intro x hx
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hx
      obtain ⟨f, hf_mem, rfl⟩ := hx
      rw [map_finsuppSum, Finsupp.sum]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hfm := hf_mem μ
      by_cases hμ : μ ∈ S.erase μ₀
      · have hle : (⨆ (_ : μ ∈ S.erase μ₀), C.maxGenEigenspace μ) ≤ C.maxGenEigenspace μ :=
          iSup_le fun _ => le_rfl
        exact hkill_one μ hμ (f μ) (hle hfm)
      · have hbot : (⨆ (_ : μ ∈ S.erase μ₀), C.maxGenEigenspace μ) = ⊥ := by
          simp [hμ]
        rw [hbot] at hfm
        have hz : f μ = 0 := hfm
        rw [hz, map_zero]
    have hQ_W_mem : ∀ x ∈ W, Polynomial.aeval C Q x ∈ W := by
      intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx ⊢
      obtain ⟨k, hk⟩ := hx
      refine ⟨k, ?_⟩
      have hcomm : Commute ((C - μ₀ • (1 : Module.End ℂ V)) ^ k) (Polynomial.aeval C Q) := by
        have h1 : (C - μ₀ • (1 : Module.End ℂ V)) ^ k =
            Polynomial.aeval C ((Polynomial.X - Polynomial.C μ₀) ^ k) := by
          simp [map_pow, map_sub, Algebra.algebraMap_eq_smul_one]
        rw [h1]
        exact Commute.map (Commute.all _ _) (Polynomial.aeval C)
      rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hk, map_zero]
    -- Compute `trace V (aeval C Q) = trace W (aeval C Q |_ W)`.
    let eWW' : (W × W') ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W W' hcompl
    let pW : V →ₗ[ℂ] W := (LinearMap.fst ℂ W W').comp eWW'.symm.toLinearMap
    let pW' : V →ₗ[ℂ] W' := (LinearMap.snd ℂ W W').comp eWW'.symm.toLinearMap
    have hsum_proj : W.subtype.comp pW + W'.subtype.comp pW' = LinearMap.id := by
      ext x; exact eWW'.apply_symm_apply x
    have hpW_self : ∀ w : W, pW w.1 = w := fun w => by
      have h1 : eWW'.symm w.1 = (w, 0) := by
        apply eWW'.injective
        rw [eWW'.apply_symm_apply]
        change (w : V) = (w : V) + (0 : V)
        rw [add_zero]
      simp [pW, h1]
    have htr_eq : LinearMap.trace ℂ V (Polynomial.aeval C Q) =
        LinearMap.trace ℂ W ((Polynomial.aeval C Q).restrict hQ_W_mem) := by
      have hsplit : Polynomial.aeval C Q =
          (Polynomial.aeval C Q).comp (W.subtype.comp pW) +
          (Polynomial.aeval C Q).comp (W'.subtype.comp pW') := by
        calc
          Polynomial.aeval C Q = (Polynomial.aeval C Q).comp LinearMap.id := rfl
          _ = (Polynomial.aeval C Q).comp (W.subtype.comp pW + W'.subtype.comp pW') := by
            rw [hsum_proj]
          _ = _ := by rw [LinearMap.comp_add]
      have hz2 : (Polynomial.aeval C Q).comp (W'.subtype.comp pW') = 0 := by
        ext x; exact hQ_W' (pW' x).1 (pW' x).2
      have hrest : (pW.comp ((Polynomial.aeval C Q).comp W.subtype)) =
          (Polynomial.aeval C Q).restrict hQ_W_mem := by
        ext ⟨x, hx⟩
        exact congrArg Subtype.val (hpW_self ⟨Polynomial.aeval C Q x, hQ_W_mem x hx⟩)
      calc
        LinearMap.trace ℂ V (Polynomial.aeval C Q)
          = LinearMap.trace ℂ V ((Polynomial.aeval C Q).comp (W.subtype.comp pW)) := by
              conv_lhs => rw [hsplit, hz2, add_zero]
        _ = LinearMap.trace ℂ V (((Polynomial.aeval C Q).comp W.subtype).comp pW) := by
              rw [LinearMap.comp_assoc]
        _ = LinearMap.trace ℂ W (pW.comp ((Polynomial.aeval C Q).comp W.subtype)) :=
              LinearMap.trace_comp_comm' _ _
        _ = LinearMap.trace ℂ W ((Polynomial.aeval C Q).restrict hQ_W_mem) := by rw [hrest]
    -- On `W`, `aeval C Q |_ W - Q(μ₀) • 1` is nilpotent!
    let QW : Module.End ℂ W := (Polynomial.aeval C Q).restrict hQ_W_mem
    have hnilp_W : IsNilpotent (QW - Q.eval μ₀ • (1 : Module.End ℂ W)) := by
      have hdvd : (Polynomial.X - Polynomial.C μ₀) ∣ (Q - Polynomial.C (Q.eval μ₀)) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp)
      obtain ⟨R, hR⟩ := hdvd
      refine ⟨n, ?_⟩
      have hpow_val : ∀ k : ℕ, ∀ x : W,
          (((QW - Q.eval μ₀ • (1 : Module.End ℂ W)) ^ k) x).1 =
            ((Polynomial.aeval C (Q - Polynomial.C (Q.eval μ₀))) ^ k) x.1 := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ihk =>
          intro x
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihk x]
          simp [QW, Algebra.algebraMap_eq_smul_one]
      ext x
      have hcomm : Commute (Polynomial.aeval C (Polynomial.X - Polynomial.C μ₀)) (Polynomial.aeval C R) :=
        Commute.map (Commute.all _ _) (Polynomial.aeval C)
      have hv0 : (((QW - Q.eval μ₀ • (1 : Module.End ℂ W)) ^ n) x).1 = 0 := by
        rw [hpow_val n x, hR, map_mul, hcomm.mul_pow, (hcomm.pow_pow n n).eq, mul_apply_eq_comp]
        have hpow1 : (Polynomial.aeval C (Polynomial.X - Polynomial.C μ₀) ^ n) x.1 = 0 := by
          simpa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using
            hkill_S μ₀ hμ₀ x.1 x.2
        rw [hpow1, map_zero]
      exact hv0
    have htr_W : LinearMap.trace ℂ W QW = (Module.finrank ℂ W : ℂ) * Q.eval μ₀ := by
      have h0 := trace_eq_zero_of_isNilpotent _ hnilp_W
      rw [map_sub, map_smul, show (1 : Module.End ℂ W) = LinearMap.id from rfl,
        LinearMap.trace_id, sub_eq_zero] at h0
      rw [h0, smul_eq_mul, mul_comm]
    -- `finrank W ≥ 1` since `μ₀ ∈ S = charpoly.roots` is an eigenvalue!
    have hW_pos : 0 < Module.finrank ℂ W := by
      have hroot : C.charpoly.IsRoot μ₀ :=
        (Polynomial.mem_roots (LinearMap.charpoly_monic C).ne_zero).mp (Multiset.mem_toFinset.mp hμ₀)
      have hhas : C.HasEigenvalue μ₀ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly C μ₀).mpr hroot
      have hne_bot : W ≠ ⊥ := fun hbot =>
        Module.End.hasEigenvalue_iff.mp hhas
          (le_antisymm (hbot ▸ Module.End.eigenspace_le_maxGenEigenspace (f := C)) bot_le)
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
      exact Module.finrank_pos
    have hQ_ne : Q.eval μ₀ ≠ 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_C]
      refine mul_ne_zero hne0 (Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_)
      exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm)
    have hprod_ne : (Module.finrank ℂ W : ℂ) * Q.eval μ₀ ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hW_pos.ne') hQ_ne
    exact hprod_ne (htr_W.symm.trans (htr_eq.symm.trans htrQ))
  -- Therefore `C.maxGenEigenspace 0 = ⊤`, so `C ^ kexp 0 = 0`!
  have htop0 : C.maxGenEigenspace 0 = ⊤ := by
    rw [← htop_S]
    apply le_antisymm
    · rw [htop_S]; exact le_top
    · refine iSup₂_le fun μ hμ => ?_
      rw [hS_zero μ hμ]
  refine ⟨kexp 0, ?_⟩
  ext x
  have hx : x ∈ C.maxGenEigenspace 0 := htop0 ▸ Submodule.mem_top
  simpa using hkexp 0 x hx

/-- **Step 1 (Non-Circular Flag-Trace Telescoping)**:
If `E^56 = 0` and `[E, [E, A]] = 0` in `M_56(C)`, then `tr(E * A) = 0`. -/
theorem trace_mul_eq_zero_of_comm_commutator (E A : Matrix (Fin 56) (Fin 56) ℂ)
    (hE : E ^ 56 = 0)
    (hcomm : E * (E * A - A * E) = (E * A - A * E) * E) :
    Matrix.trace (E * A) = 0 := by
  let C : Matrix (Fin 56) (Fin 56) ℂ := E * A - A * E
  have hEC : E * C = C * E := hcomm
  have hEC_pow : ∀ k : ℕ, E * C ^ k = C ^ k * E := fun k => Commute.pow_right hEC k
  have hEkC : ∀ k : ℕ, E ^ k * C = C * E ^ k := fun k => Commute.pow_left hEC k
  -- Every power `C^k` (`k ≥ 1`) has zero trace!
  have hpowC : ∀ r : ℕ, C.mulVecLin ^ r = (C ^ r).mulVecLin := by
    intro r
    induction r with
    | zero => ext; simp
    | succ j ih =>
      rw [pow_succ, pow_succ, ih, Matrix.mulVecLin_mul]
      rfl
  have htr_Ck : ∀ k : ℕ, 1 ≤ k → LinearMap.trace ℂ (Fin 56 → ℂ) (C.mulVecLin ^ k) = 0 := by
    intro k hk
    rw [hpowC k, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 56))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 56)) (Pi.basisFun ℂ (Fin 56)) (C ^ k).mulVecLin = C ^ k := by
      ext i j; simp [Matrix.mulVec_single]
    rw [hmat]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [pow_succ', show C * C ^ m = E * (A * C ^ m) - (A * E) * C ^ m by
      simp only [C, Matrix.sub_mul, Matrix.mul_assoc]]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm E (A * C ^ m), Matrix.mul_assoc,
      ← hEC_pow m, ← Matrix.mul_assoc, sub_self]
  have hC_nilp : IsNilpotent C.mulVecLin := isNilpotent_of_trace_pow_eq_zero C.mulVecLin htr_Ck
  -- Flag `K j = ker (E^j)` (`0 ≤ j ≤ 56`)
  let K : ℕ → Submodule ℂ (Fin 56 → ℂ) := fun j => LinearMap.ker (E ^ j).mulVecLin
  have hE_map : ∀ j : ℕ, ∀ v ∈ K (j + 1), E.mulVecLin v ∈ K j := by
    intro j v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (E ^ j) *ᵥ (E *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ]
    exact hv
  have hC_map : ∀ j : ℕ, ∀ v ∈ K j, C.mulVecLin v ∈ K j := by
    intro j v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (E ^ j) *ᵥ v = 0 at hv
    change (E ^ j) *ᵥ (C *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hEkC j, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hA_map : ∀ j : ℕ, ∀ v ∈ K j, A.mulVecLin v ∈ K (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa [K] using hv
      rw [hv0, map_zero]; exact (K 1).zero_mem
    | succ j ih =>
      intro v hv
      rw [LinearMap.mem_ker]
      change (E ^ (j + 2)) *ᵥ (A *ᵥ v) = 0
      have hstep : E ^ (j + 2) * A = E ^ (j + 1) * (A * E) + E ^ (j + 1) * C := by
        have hEA : E * A = A * E + C := by simp [C]
        calc
          E ^ (j + 2) * A = E ^ (j + 1) * (E * A) := by rw [pow_succ, Matrix.mul_assoc]
          _ = E ^ (j + 1) * (A * E + C) := by rw [hEA]
          _ = E ^ (j + 1) * (A * E) + E ^ (j + 1) * C := Matrix.mul_add _ _ _
      rw [Matrix.mulVec_mulVec, hstep, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 := ih (E *ᵥ v) (hE_map j v hv)
      have h2 := hC_map (j + 1) v hv
      simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 h2
      rw [h1, h2, add_zero]
  have hEA_map : ∀ j : ℕ, ∀ v ∈ K j, (E * A).mulVecLin v ∈ K j := by
    intro j v hv
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    exact hE_map j _ (hA_map j v hv)
  have hAE_map : ∀ j : ℕ, ∀ v ∈ K j, (A * E).mulVecLin v ∈ K j := by
    intro j
    cases j with
    | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa [K] using hv
      rw [hv0, map_zero]; exact (K 0).zero_mem
    | succ j =>
      intro v hv
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
      exact hA_map j _ (hE_map j v hv)
  -- Telescoping induction: `trace ((E * A)|_{K j}) = 0` for all `j : ℕ`!
  have htr_Kj : ∀ j : ℕ, LinearMap.trace ℂ (K j) ((E * A).mulVecLin.restrict (hEA_map j)) = 0 := by
    intro j
    induction j with
    | zero =>
      have hK0 : K 0 = ⊥ := by ext v; simp [K]
      have : Subsingleton (K 0) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 = 0 := by simpa [hK0] using a.2
        have hb : b.1 = 0 := by simpa [hK0] using b.2
        exact ha.trans hb.symm
      rw [Subsingleton.elim ((E * A).mulVecLin.restrict (hEA_map 0)) 0, map_zero]
    | succ j ih =>
      -- Step A: `trace ((E * A)|_{K(j+1)}) = trace ((A * E)|_{K(j+1)})` since `C|_{K(j+1)}` is nilpotent!
      have hC_rest_nilp : IsNilpotent (C.mulVecLin.restrict (hC_map (j + 1))) := by
        obtain ⟨m, hm⟩ := hC_nilp
        refine ⟨m, ?_⟩
        have hpow_val : ∀ r : ℕ, ∀ x : K (j + 1),
            (((C.mulVecLin.restrict (hC_map (j + 1))) ^ r) x).1 = (C.mulVecLin ^ r) x.1 := by
          intro r
          induction r with
          | zero => intro x; rfl
          | succ r ihr =>
            intro x
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change C.mulVecLin (((C.mulVecLin.restrict (hC_map (j + 1))) ^ r) x).1 = _
            rw [ihr x]
        refine LinearMap.ext fun x => Subtype.ext ?_
        rw [hpow_val m x, hm]
        rfl
      have htr_C_rest : LinearMap.trace ℂ (K (j + 1)) (C.mulVecLin.restrict (hC_map (j + 1))) = 0 :=
        trace_eq_zero_of_isNilpotent _ hC_rest_nilp
      have hC_sub : C.mulVecLin.restrict (hC_map (j + 1)) =
          (E * A).mulVecLin.restrict (hEA_map (j + 1)) -
          (A * E).mulVecLin.restrict (hAE_map (j + 1)) := by
        refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
        simp [C]
      rw [hC_sub, map_sub (LinearMap.trace ℂ (K (j + 1))), sub_eq_zero] at htr_C_rest
      -- Step B: `trace ((A * E)|_{K(j+1)}) = trace ((E * A)|_{K j})` via `trace_comp_comm`!
      let Ej : K (j + 1) →ₗ[ℂ] K j :=
        { toFun := fun v => ⟨E.mulVecLin v.1, hE_map j v.1 v.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      let Aj : K j →ₗ[ℂ] K (j + 1) :=
        { toFun := fun v => ⟨A.mulVecLin v.1, hA_map j v.1 v.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      have hcomp1 : Aj.comp Ej = (A * E).mulVecLin.restrict (hAE_map (j + 1)) := by
        ext ⟨v, hv⟩; simp [Aj, Ej, Matrix.mulVecLin_mul]
      have hcomp2 : Ej.comp Aj = (E * A).mulVecLin.restrict (hEA_map j) := by
        ext ⟨v, hv⟩; simp [Aj, Ej, Matrix.mulVecLin_mul]
      calc
        LinearMap.trace ℂ (K (j + 1)) ((E * A).mulVecLin.restrict (hEA_map (j + 1)))
          = LinearMap.trace ℂ (K (j + 1)) ((A * E).mulVecLin.restrict (hAE_map (j + 1))) := htr_C_rest
        _ = LinearMap.trace ℂ (K (j + 1)) (Aj.comp Ej) := by rw [hcomp1]
        _ = LinearMap.trace ℂ (K j) (Ej.comp Aj) := (LinearMap.trace_comp_comm' Aj Ej).symm
        _ = LinearMap.trace ℂ (K j) ((E * A).mulVecLin.restrict (hEA_map j)) := by rw [hcomp2]
        _ = 0 := ih
  -- Specialize to `j = 56`: `K 56 = ⊤` since `E^56 = 0`!
  have hK56 : K 56 = ⊤ := by ext v; simp [K, hE]
  let eTop : K 56 ≃ₗ[ℂ] (Fin 56 → ℂ) :=
    (LinearEquiv.ofEq (K 56) ⊤ hK56).trans Submodule.topEquiv
  have hconj : eTop.conj ((E * A).mulVecLin.restrict (hEA_map 56)) = (E * A).mulVecLin := by
    ext v; rfl
  have htr_lin : LinearMap.trace ℂ (Fin 56 → ℂ) (E * A).mulVecLin = 0 := by
    rw [← hconj, LinearMap.trace_conj', htr_Kj 56]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 56))] at htr_lin
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 56)) (Pi.basisFun ℂ (Fin 56)) (E * A).mulVecLin =
      E * A := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rwa [hmat] at htr_lin

/-! ## Section 3: Self-Contained Finite-Dimensional `sl_2`-Module Weight Theory -/

section SL2Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem sl2_H_pow_F (_E H F : Module.End ℂ V)
    (hHF : H * F - F * H = (-2 : ℂ) • F) (k : ℕ) :
    H * F ^ k = F ^ k * (H - (2 * k : ℂ) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hHF' : H * F = F * H - (2 : ℂ) • F := by
      have := eq_add_of_sub_eq' hHF
      rw [neg_smul] at this
      rw [this]; abel
    calc
      H * F ^ (k + 1) = (H * F ^ k) * F := by rw [pow_succ, mul_assoc]
      _ = F ^ k * (H - (2 * k : ℂ) • 1) * F := by rw [ih]
      _ = F ^ k * (H * F - (2 * k : ℂ) • F) := by
        simp only [mul_assoc, sub_mul, smul_mul_assoc, one_mul]
      _ = F ^ k * (F * H - (2 : ℂ) • F - (2 * k : ℂ) • F) := by rw [hHF']
      _ = F ^ (k + 1) * (H - (2 * ((k + 1 : ℕ) : ℂ)) • 1) := by
        rw [pow_succ, mul_assoc]
        congr 1
        push_cast
        rw [mul_sub, mul_smul_comm, mul_one, mul_add, mul_one, add_smul]
        abel

theorem sl2_H_pow_E (E H _F : Module.End ℂ V)
    (hHE : H * E - E * H = (2 : ℂ) • E) (k : ℕ) :
    H * E ^ k = E ^ k * (H + (2 * k : ℂ) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hHE' : H * E = E * H + (2 : ℂ) • E := eq_add_of_sub_eq' hHE
    calc
      H * E ^ (k + 1) = (H * E ^ k) * E := by rw [pow_succ, mul_assoc]
      _ = E ^ k * (H + (2 * k : ℂ) • 1) * E := by rw [ih]
      _ = E ^ k * (H * E + (2 * k : ℂ) • E) := by
        simp only [mul_assoc, add_mul, smul_mul_assoc, one_mul]
      _ = E ^ k * (E * H + (2 : ℂ) • E + (2 * k : ℂ) • E) := by rw [hHE']
      _ = E ^ (k + 1) * (H + (2 * ((k + 1 : ℕ) : ℂ)) • 1) := by
        rw [pow_succ, mul_assoc]
        congr 1
        push_cast
        rw [mul_add, mul_smul_comm, mul_one, mul_add, mul_one, add_smul]
        abel

theorem sl2_E_pow_F (E H F : Module.End ℂ V)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H) (k : ℕ) :
    E * F ^ (k + 1) - F ^ (k + 1) * E =
      ((k + 1 : ℕ) : ℂ) • (F ^ k * (H - (k : ℂ) • 1)) := by
  induction k with
  | zero => simp [hEF]
  | succ k ih =>
    have hHF' : H * F = F * (H - (2 : ℂ) • 1) := by
      simpa using sl2_H_pow_F E H F hHF 1
    calc
      E * F ^ (k + 2) - F ^ (k + 2) * E
        = (E * F ^ (k + 1) - F ^ (k + 1) * E) * F + F ^ (k + 1) * (E * F - F * E) := by
            rw [pow_succ, pow_succ]; noncomm_ring
      _ = ((k + 1 : ℕ) : ℂ) • (F ^ k * (H - (k : ℂ) • 1)) * F + F ^ (k + 1) * H := by
            rw [ih, hEF]
      _ = ((k + 1 : ℕ) : ℂ) • (F ^ (k + 1) * (H - ((k + 2 : ℕ) : ℂ) • 1)) + F ^ (k + 1) * H := by
            congr 1
            rw [smul_mul_assoc, mul_assoc, sub_mul, hHF', smul_mul_assoc, one_mul,
              show (k : ℂ) • F = F * ((k : ℂ) • (1 : Module.End ℂ V)) by rw [mul_smul_comm, mul_one],
              ← mul_sub, ← mul_assoc, ← pow_succ]
            congr 2
            push_cast
            rw [add_smul, sub_sub, add_comm ((2 : ℂ) • 1)]
      _ = ((k + 2 : ℕ) : ℂ) • (F ^ (k + 1) * (H - ((k + 1 : ℕ) : ℂ) • 1)) := by
            have h1 : ((k + 1 : ℕ) : ℂ) • (H - ((k + 2 : ℕ) : ℂ) • (1 : Module.End ℂ V)) + H =
                ((k + 2 : ℕ) : ℂ) • (H - ((k + 1 : ℕ) : ℂ) • (1 : Module.End ℂ V)) := by
              rw [smul_sub, smul_sub, smul_smul, smul_smul]
              push_cast
              have hc : ((k : ℂ) + 1) * ((k : ℂ) + 2) = ((k : ℂ) + 2) * ((k : ℂ) + 1) := mul_comm _ _
              rw [hc]
              module
            rw [← mul_smul_comm, ← mul_add, h1, mul_smul_comm]

theorem sl2_ker_eigenvalue_nat [Module.Finite ℂ V] (E H F : Module.End ℂ V)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H)
    {u : V} {μ : ℂ} (hu : u ≠ 0) (hEu : E u = 0) (hHu : H u = μ • u) :
    ∃ m : ℕ, μ = (m : ℂ) ∧ (F ^ (m + 1)) u = 0 ∧ ∀ k ≤ m, (F ^ k) u ≠ 0 := by
  classical
  have hH_Fk (k : ℕ) : H ((F ^ k) u) = (μ - (2 * k : ℂ)) • ((F ^ k) u) := by
    have h1 := congrArg (fun f : Module.End ℂ V => f u) (sl2_H_pow_F E H F hHF k)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      hHu] at h1
    rw [h1, ← sub_smul, map_smul]
  -- `k ↦ F^k u` must eventually vanish since distinct eigenvalues are linearly independent.
  have hex0 : ∃ k : ℕ, (F ^ k) u = 0 := by
    by_contra hall
    push Not at hall
    let n := Module.finrank ℂ V + 1
    have hli : LinearIndependent ℂ (fun j : Fin n => (F ^ j.val) u) := by
      have hinj : Function.Injective (fun j : Fin n => μ - (2 * (j.val : ℂ))) := by
        intro a b hab
        have h2 : (2 : ℂ) * (a.val : ℂ) = (2 : ℂ) * (b.val : ℂ) := by linear_combination -hab
        have h3 : (a.val : ℂ) = (b.val : ℂ) := mul_left_cancel₀ (by norm_num) h2
        exact Fin.ext (Nat.cast_injective h3)
      have hmem : ∀ j : Fin n, (F ^ j.val) u ∈ H.eigenspace (μ - (2 * (j.val : ℂ))) :=
        fun j => Module.End.mem_eigenspace_iff.mpr (hH_Fk j.val)
      exact (H.eigenspaces_iSupIndep.comp hinj).linearIndependent _ hmem (fun j => hall j.val)
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  let n0 := Nat.find hex0
  have hn0_eq : (F ^ n0) u = 0 := Nat.find_spec hex0
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have hze : n0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hze, pow_zero] at hn0_eq
    exact hu hn0_eq
  let m := n0 - 1
  have hm_succ : m + 1 = n0 := Nat.sub_add_cancel hn0_pos
  have hFm_ne : (F ^ m) u ≠ 0 := Nat.find_min hex0 (Nat.sub_lt hn0_pos Nat.one_pos)
  have hFm1 : (F ^ (m + 1)) u = 0 := hm_succ ▸ hn0_eq
  have hEFm := congrArg (fun f : Module.End ℂ V => f u) (sl2_E_pow_F E H F hHF hEF m)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
    hFm1, map_zero, hEu, sub_self, hHu] at hEFm
  rw [← sub_smul, map_smul, smul_smul] at hEFm
  have hcoeff : ((m + 1 : ℕ) : ℂ) * (μ - (m : ℂ)) = 0 := by
    by_contra hnz
    exact hFm_ne ((smul_eq_zero.mp hEFm.symm).resolve_left hnz)
  have hμ : μ = (m : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
  refine ⟨m, hμ, hFm1, fun k hk => Nat.find_min hex0 (by omega)⟩

theorem sl2_ker_diag [Module.Finite ℂ V] (E H F : Module.End ℂ V)
    (hHE : H * E - E * H = (2 : ℂ) • E)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H) :
    (∀ v ∈ LinearMap.ker E, H v ∈ LinearMap.ker E) ∧
    (∀ (lam : ℂ) (v : V), E v = 0 → ((H - lam • (1 : Module.End ℂ V)) ^ 2) v = 0 →
      (H - lam • (1 : Module.End ℂ V)) v = 0) := by
  have hH_ker : ∀ v ∈ LinearMap.ker E, H v ∈ LinearMap.ker E := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := congrArg (fun f : Module.End ℂ V => f v) hHE
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hv,
      smul_zero] at h1
    exact neg_eq_zero.mp (by simpa using h1)
  refine ⟨hH_ker, fun lam v hEv hsq => ?_⟩
  by_contra hne
  let u : V := (H - lam • 1) v
  have hu_ne : u ≠ 0 := hne
  have hEu : E u = 0 := by
    have : H v ∈ LinearMap.ker E := hH_ker v (LinearMap.mem_ker.mpr hEv)
    simpa [u, map_sub, map_smul, hEv] using LinearMap.mem_ker.mp this
  have hHu : H u = lam • u := by
    have h1 : (H - lam • 1) u = 0 := by
      simpa [u, sq, mul_apply_eq_comp] using hsq
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] using h1
  obtain ⟨m, rfl, hFm1_u, hFk_u⟩ := sl2_ker_eigenvalue_nat E H F hHF hEF hu_ne hEu hHu
  -- `(H - (m - 2j))^2 (F^j v) = 0`, so `F^j v` eventually vanishes!
  have hgen (j : ℕ) : (F ^ j) v ∈ H.maxGenEigenspace ((m : ℂ) - (2 * j : ℂ)) := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    have hcomm : (H - ((m : ℂ) - (2 * j : ℂ)) • (1 : Module.End ℂ V)) * F ^ j =
        F ^ j * (H - (m : ℂ) • (1 : Module.End ℂ V)) := by
      rw [sub_mul, sl2_H_pow_F E H F hHF j, mul_sub, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, mul_smul_comm, mul_one]
      rw [sub_smul]; abel
    have hcomm2 : (H - ((m : ℂ) - (2 * j : ℂ)) • (1 : Module.End ℂ V)) ^ 2 * F ^ j =
        F ^ j * (H - (m : ℂ) • (1 : Module.End ℂ V)) ^ 2 := by
      rw [sq, sq, mul_assoc, hcomm, ← mul_assoc, hcomm, mul_assoc]
    have h2 := congrArg (fun f : Module.End ℂ V => f v) hcomm2
    simp only [mul_apply_eq_comp] at h2
    rw [h2, hsq, map_zero]
  have hex0 : ∃ j : ℕ, (F ^ j) v = 0 := by
    by_contra hall
    push Not at hall
    let n := Module.finrank ℂ V + 1
    have hinj : Function.Injective (fun j : Fin n => (m : ℂ) - (2 * (j.val : ℂ))) := by
      intro a b hab
      have h2 : (2 : ℂ) * (a.val : ℂ) = (2 : ℂ) * (b.val : ℂ) := by linear_combination -hab
      have h3 : (a.val : ℂ) = (b.val : ℂ) := mul_left_cancel₀ (by norm_num) h2
      exact Fin.ext (Nat.cast_injective h3)
    have hli : LinearIndependent ℂ (fun j : Fin n => (F ^ j.val) v) :=
      (H.independent_maxGenEigenspace.comp hinj).linearIndependent _ (fun j => hgen j.val)
        (fun j => hall j.val)
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨N, hFN⟩ := hex0
  -- Key recursion: `E (F^(m + k + 1) v) = (m + k + 1) • F^(m + k) u - (k * (m + k + 1)) • F^(m + k) v`
  have hrec (k : ℕ) :
      E ((F ^ (m + k + 1)) v) =
        ((m + k + 1 : ℕ) : ℂ) • ((F ^ (m + k)) u) -
        (((k : ℂ) * ((m + k + 1 : ℕ) : ℂ)) • ((F ^ (m + k)) v)) := by
    have h1 := congrArg (fun f : Module.End ℂ V => f v) (sl2_E_pow_F E H F hHF hEF (m + k))
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      hEv, map_zero, sub_zero] at h1
    have hHv : H v - ((m + k : ℕ) : ℂ) • v = u - (k : ℂ) • v := by
      have : u = H v - (m : ℂ) • v := rfl
      rw [this]; push_cast; rw [add_smul]; abel
    rw [h1, hHv, map_sub, map_smul, smul_sub, smul_smul, mul_comm ((m + k + 1 : ℕ) : ℂ) (k : ℂ)]
  have hF_kill_u : ∀ k : ℕ, 1 ≤ k → (F ^ (m + k)) u = 0 := by
    intro k hk
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
    have heq : m + k = r + (m + 1) := by omega
    rw [heq, pow_add, mul_apply_eq_comp, hFm1_u, map_zero]
  -- Downward induction from `N` to `0`: `F^(m + 1 + j) v = 0` for all `j`!
  have hdown : ∀ j : ℕ, (F ^ (m + 1 + j)) v = 0 → ∀ k : ℕ, k ≤ j → (F ^ (m + 1 + k)) v = 0 := by
    intro j
    induction j with
    | zero => intro h0 k hk; rw [Nat.eq_zero_of_le_zero hk]; exact h0
    | succ j ih =>
      intro hj1 k hk
      by_cases hkj : k = j + 1
      · rw [hkj]; exact hj1
      · apply ih _ k (by omega)
        have hstep := hrec (j + 1)
        have heq1 : m + (j + 1) + 1 = m + 1 + (j + 1) := by omega
        have heq2 : m + (j + 1) = m + 1 + j := by omega
        rw [heq1, hj1, map_zero, hF_kill_u (j + 1) (Nat.succ_pos j), smul_zero, zero_sub,
          heq2] at hstep
        have h0 := neg_eq_zero.mp hstep.symm
        have hcoeff : ((j + 1 : ℕ) : ℂ) * ((m + (j + 1) + 1 : ℕ) : ℂ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
            (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
        exact (smul_eq_zero.mp (by simpa [heq1] using h0)).resolve_left hcoeff
  have hFm1_v : (F ^ (m + 1)) v = 0 := by
    have hN' : (F ^ (m + 1 + N)) v = 0 := by
      rw [pow_add, mul_apply_eq_comp, hFN, map_zero]
    simpa using hdown N hN' 0 (Nat.zero_le N)
  -- Plug `k = 0` into `hrec`!
  have hrec0 := hrec 0
  simp only [add_zero, Nat.cast_zero, zero_mul, zero_smul, sub_zero, hFm1_v, map_zero] at hrec0
  have hFm0 : (F ^ m) u = 0 :=
    (smul_eq_zero.mp hrec0.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  exact hFk_u m le_rfl hFm0

/-- **Complete Finite-Dimensional `sl_2`-Module Weight Theorem**:
Every finite-dimensional complex `sl_2`-module `(V, E, H, F)` satisfies:
1. `H` is diagonalizable with integer eigenvalues (`⨆ k : ℤ, H.eigenspace (k : ℂ) = ⊤`);
2. Every `H`-eigenvector in `ker E` has nonnegative integer weight;
3. For every `k : ℤ` with `0 ≤ k`, `E` maps `H.eigenspace (k : ℂ)` **surjectively** onto
   `H.eigenspace ((k + 2 : ℤ) : ℂ)`! -/
theorem sl2_module_weights [Module.Finite ℂ V] (E H F : Module.End ℂ V)
    (hHE : H * E - E * H = (2 : ℂ) • E)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H) :
    (⨆ k : ℤ, H.eigenspace (k : ℂ) = ⊤) ∧
    (∀ (k : ℤ) (v : V), E v = 0 → H v = (k : ℂ) • v → k < 0 → v = 0) ∧
    (∀ (k : ℤ), 0 ≤ k → ∀ w : V, H w = ((k + 2 : ℤ) : ℂ) • w →
      ∃ v : V, H v = (k : ℂ) • v ∧ E v = w) := by
  classical
  -- Define the highest-weight-generated submodule `V0`.
  let genSet : Set V :=
    {w | ∃ (m k : ℕ) (u : V), E u = 0 ∧ H u = (m : ℂ) • u ∧ w = (F ^ k) u}
  let V0 : Submodule ℂ V := Submodule.span ℂ genSet
  have hgen_H (m k : ℕ) (u : V) (hHu : H u = (m : ℂ) • u) :
      H ((F ^ k) u) = (((m : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) • ((F ^ k) u) := by
    have h1 := congrArg (fun f : Module.End ℂ V => f u) (sl2_H_pow_F E H F hHF k)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      hHu] at h1
    rw [h1, ← sub_smul, map_smul]; push_cast; rfl
  have hgen_E (m k : ℕ) (u : V) (hEu : E u = 0) (hHu : H u = (m : ℂ) • u) :
      E ((F ^ (k + 1)) u) = (((k + 1 : ℕ) : ℂ) * ((m : ℂ) - (k : ℂ))) • ((F ^ k) u) := by
    have h1 := congrArg (fun f : Module.End ℂ V => f u) (sl2_E_pow_F E H F hHF hEF k)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      hEu, map_zero, sub_zero, hHu] at h1
    rw [h1, ← sub_smul, map_smul, smul_smul]
  -- `V0` is invariant under `E, H, F`.
  have hV0_F : ∀ v ∈ V0, F v ∈ V0 := by
    intro v hv
    refine Submodule.span_induction (fun w hw => ?_) (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact V0.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact V0.smul_mem c hx) hv
    rcases hw with ⟨m, k, u, hEu, hHu, rfl⟩
    refine Submodule.subset_span ⟨m, k + 1, u, hEu, hHu, ?_⟩
    rw [pow_succ', mul_apply_eq_comp]
  have hV0_H : ∀ v ∈ V0, H v ∈ V0 := by
    intro v hv
    refine Submodule.span_induction (fun w hw => ?_) (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact V0.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact V0.smul_mem c hx) hv
    rcases hw with ⟨m, k, u, hEu, hHu, rfl⟩
    rw [hgen_H m k u hHu]
    exact V0.smul_mem _ (Submodule.subset_span ⟨m, k, u, hEu, hHu, rfl⟩)
  have hV0_E : ∀ v ∈ V0, E v ∈ V0 := by
    intro v hv
    refine Submodule.span_induction (fun w hw => ?_) (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact V0.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact V0.smul_mem c hx) hv
    rcases hw with ⟨m, k, u, hEu, hHu, rfl⟩
    cases k with
    | zero => simp [hEu]
    | succ k =>
      rw [hgen_E m k u hEu hHu]
      exact V0.smul_mem _ (Submodule.subset_span ⟨m, k, u, hEu, hHu, rfl⟩)
  -- `ker E ≤ V0` by `sl2_ker_diag` + `iSup_eigenspace_eq_top_of_ker_sq_eq_ker`!
  have hker_le_V0 : LinearMap.ker E ≤ V0 := by
    obtain ⟨hH_ker, hsq_ker⟩ := sl2_ker_diag E H F hHE hHF hEF
    let HK : Module.End ℂ (LinearMap.ker E) := H.restrict hH_ker
    have hdiagK : ⨆ μ : ℂ, HK.eigenspace μ = ⊤ := by
      apply iSup_eigenspace_eq_top_of_ker_sq_eq_ker
      intro μ ⟨v, hv⟩ hsq
      apply Subtype.ext
      have hsqV : ((H - μ • (1 : Module.End ℂ V)) ^ 2) v = 0 := by
        have : (((HK - μ • (1 : Module.End ℂ (LinearMap.ker E))) ^ 2) ⟨v, hv⟩).1 =
            ((H - μ • (1 : Module.End ℂ V)) ^ 2) v := by
          simp [sq, HK, LinearMap.sub_apply, mul_apply_eq_comp]
        rw [← this, hsq]; rfl
      exact hsq_ker μ v (LinearMap.mem_ker.mp hv) hsqV
    intro v hv
    have hv_mem : (⟨v, hv⟩ : LinearMap.ker E) ∈ ⨆ μ : ℂ, HK.eigenspace μ := by
      rw [hdiagK]; trivial
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hv_mem
    obtain ⟨g, hg_mem, hg_sum⟩ := hv_mem
    have hv_eq : v = ∑ μ ∈ g.support, (g μ).1 := by
      have := congrArg Subtype.val hg_sum
      simpa [Finsupp.sum] using this.symm
    rw [hv_eq]
    refine V0.sum_mem fun μ _ => ?_
    set u : V := (g μ).1
    have hu_ker : E u = 0 := LinearMap.mem_ker.mp (g μ).2
    by_cases hy0 : u = 0
    · rw [hy0]; exact V0.zero_mem
    · have hHy : H u = μ • u := by
        have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hg_mem μ))
        simpa [HK, u] using this
      obtain ⟨m, hm, _, _⟩ := sl2_ker_eigenvalue_nat E H F hHF hEF hy0 hu_ker hHy
      rw [hm] at hHy
      exact Submodule.subset_span ⟨m, 0, u, hu_ker, hHy, by simp⟩
  -- Every element of `V0` is a finite sum of integer-weight `H`-eigenvectors in `V0`.
  have hV0_span_int : ∀ v ∈ V0, v ∈ ⨆ r : ℤ, (V0 ⊓ H.eigenspace (r : ℂ)) := by
    intro v hv
    refine Submodule.span_induction (fun w hw => ?_) (Submodule.zero_mem _)
      (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun c x _ hx => Submodule.smul_mem _ c hx) hv
    rcases hw with ⟨m, k, u, hEu, hHu, rfl⟩
    refine Submodule.mem_iSup_of_mem ((m : ℤ) - 2 * (k : ℤ)) ?_
    exact ⟨Submodule.subset_span ⟨m, k, u, hEu, hHu, rfl⟩,
      Module.End.mem_eigenspace_iff.mpr (hgen_H m k u hHu)⟩
  -- Surjectivity of `E` on `V0`: for every `k ≥ 0` and `w ∈ V0 ⊓ H.eigenspace (k + 2)`,
  -- `∃ v ∈ V0 ⊓ H.eigenspace k, E v = w`!
  have hV0_surj : ∀ (r : ℤ), 0 ≤ r → ∀ w ∈ V0, H w = ((r + 2 : ℤ) : ℂ) • w →
      ∃ v ∈ V0, H v = (r : ℂ) • v ∧ E v = w := by
    intro r hr w hw hHw
    -- Show `V0` is spanned by generators, and project onto weight `r + 2`!
    -- Even cleaner: every `w ∈ V0` decomposes as `w = ∑_{j ∈ S} w_j` where `w_j` is a linear
    -- combination of generators of weight `j`, and since `H w = (r+2) • w`, `w = w_{r+2}`!
    let P_set : Set V := {x | ∃ (m k : ℕ) (u : V), E u = 0 ∧ H u = (m : ℂ) • u ∧
      x = (F ^ k) u ∧ (m : ℤ) - 2 * (k : ℤ) = r + 2}
    have hmem_span : w ∈ Submodule.span ℂ P_set := by
      -- Induct on `hw` to write `w = ∑_{s ∈ S} w_s` with `w_s ∈ span {gen of weight s}`.
      let W (s : ℤ) : Submodule ℂ V := Submodule.span ℂ
        {x | ∃ (m k : ℕ) (u : V), E u = 0 ∧ H u = (m : ℂ) • u ∧
          x = (F ^ k) u ∧ (m : ℤ) - 2 * (k : ℤ) = s}
      have hW_le (s : ℤ) : W s ≤ H.eigenspace (s : ℂ) := by
        rw [Submodule.span_le]
        rintro x ⟨m, k, u, _, hHu, rfl, hs⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hgen_H m k u hHu, hs]
      have hw_iSup : w ∈ ⨆ s : ℤ, W s := by
        refine Submodule.span_induction (fun x hx => ?_) (Submodule.zero_mem _)
          (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c a _ ha => Submodule.smul_mem _ c ha) hw
        rcases hx with ⟨m, k, u, hEu, hHu, rfl⟩
        exact Submodule.mem_iSup_of_mem ((m : ℤ) - 2 * (k : ℤ))
          (Submodule.subset_span ⟨m, k, u, hEu, hHu, rfl, rfl⟩)
      -- By `iSupIndep` of `H.eigenspace (s : ℂ)`, `w ∈ W (r + 2)`!
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hw_iSup
      obtain ⟨f, hf_mem, hf_sum⟩ := hw_iSup
      have hdiff : (f (r + 2) - w) + ∑ s ∈ f.support.erase (r + 2), f s = 0 := by
        have hsum' : f (r + 2) + ∑ s ∈ f.support.erase (r + 2), f s = w := by
          by_cases h : r + 2 ∈ f.support
          · rw [← hf_sum, Finsupp.sum]
            exact Finset.add_sum_erase f.support (fun s => (f s : V)) h
          · rw [Finsupp.notMem_support_iff.mp h, zero_add, Finset.erase_eq_of_notMem h,
              ← hf_sum, Finsupp.sum]
        rw [sub_add_eq_add_sub, hsum', sub_self]
      have hmem1 : f (r + 2) - w ∈ H.eigenspace (((r + 2 : ℤ) : ℂ)) :=
        Submodule.sub_mem _ (hW_le (r + 2) (hf_mem (r + 2))) (Module.End.mem_eigenspace_iff.mpr hHw)
      have hmem2 : ∑ s ∈ f.support.erase (r + 2), f s ∈
          ⨆ s ∈ ({r + 2}ᶜ : Set ℤ), H.eigenspace (s : ℂ) := by
        refine Submodule.sum_mem _ fun s hs => ?_
        have hne : s ≠ r + 2 := Finset.ne_of_mem_erase hs
        exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hne (hW_le s (hf_mem s)))
      have hind : iSupIndep (fun s : ℤ => H.eigenspace (s : ℂ)) :=
        H.eigenspaces_iSupIndep.comp Int.cast_injective
      have hdisj : Disjoint (H.eigenspace (((r + 2 : ℤ) : ℂ)))
          (⨆ s ∈ ({r + 2}ᶜ : Set ℤ), H.eigenspace (s : ℂ)) :=
        hind.disjoint_biSup (show r + 2 ∉ ({r + 2}ᶜ : Set ℤ) by simp)
      have hneg : f (r + 2) - w = -(∑ s ∈ f.support.erase (r + 2), f s) :=
        eq_neg_of_add_eq_zero_left hdiff
      have hboth : f (r + 2) - w ∈ H.eigenspace (((r + 2 : ℤ) : ℂ)) ⊓
          ⨆ s ∈ ({r + 2}ᶜ : Set ℤ), H.eigenspace (s : ℂ) :=
        ⟨hmem1, hneg ▸ Submodule.neg_mem _ hmem2⟩
      rw [hdisj.eq_bot] at hboth
      have hw_eq : w = f (r + 2) := (sub_eq_zero.mp hboth).symm
      rw [hw_eq]; exact hf_mem (r + 2)
    -- Induct on `w ∈ Submodule.span ℂ P_set`!
    refine Submodule.span_induction (fun x hx => ?_)
      ⟨0, V0.zero_mem, by simp, by simp⟩
      (fun a b _ _ ⟨va, hva0, hvaH, hvaE⟩ ⟨vb, hvb0, hvbH, hvbE⟩ =>
        ⟨va + vb, V0.add_mem hva0 hvb0, by rw [map_add, hvaH, hvbH, smul_add],
          by rw [map_add, hvaE, hvbE]⟩)
      (fun c a _ ⟨va, hva0, hvaH, hvaE⟩ =>
        ⟨c • va, V0.smul_mem c hva0, by rw [map_smul, hvaH, smul_comm],
          by rw [map_smul, hvaE]⟩) hmem_span
    rcases hx with ⟨m, k, u, hEu, hHu, rfl, hwt⟩
    have hcoeff_ne : (((k + 1 : ℕ) : ℂ) * ((m : ℂ) - (k : ℂ))) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) ?_
      have hgt : (k : ℤ) < (m : ℤ) := by omega
      intro hz
      have hZ : (m : ℤ) = (k : ℤ) := by
        have : ((m : ℤ) : ℂ) = ((k : ℤ) : ℂ) := by push_cast; exact sub_eq_zero.mp hz
        exact_mod_cast this
      omega
    refine ⟨(((k + 1 : ℕ) : ℂ) * ((m : ℂ) - (k : ℂ)))⁻¹ • ((F ^ (k + 1)) u),
      V0.smul_mem _ (Submodule.subset_span ⟨m, k + 1, u, hEu, hHu, rfl⟩), ?_, ?_⟩
    · rw [map_smul, hgen_H m (k + 1) u hHu, smul_comm]
      congr 2
      have hwt' : (m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) = r := by push_cast; omega
      rw [hwt']
    · rw [map_smul, hgen_E m k u hEu hHu, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
  -- NOW prove `V0 = ⊤`!
  have hV0_top : V0 = ⊤ := by
    by_contra hne_top
    let Q := V ⧸ V0
    have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne_top
    let EQ : Module.End ℂ Q := Submodule.mapQ V0 V0 E (fun v hv => hV0_E v hv)
    let HQ : Module.End ℂ Q := Submodule.mapQ V0 V0 H (fun v hv => hV0_H v hv)
    let FQ : Module.End ℂ Q := Submodule.mapQ V0 V0 F (fun v hv => hV0_F v hv)
    have hHEQ : HQ * EQ - EQ * HQ = (2 : ℂ) • EQ := by
      ext v
      change Submodule.Quotient.mk ((H * E - E * H) v) = Submodule.Quotient.mk (((2 : ℂ) • E) v)
      rw [hHE]
    have hHFQ : HQ * FQ - FQ * HQ = (-2 : ℂ) • FQ := by
      ext v
      change Submodule.Quotient.mk ((H * F - F * H) v) = Submodule.Quotient.mk (((-2 : ℂ) • F) v)
      rw [hHF]
    have hEFQ : EQ * FQ - FQ * EQ = HQ := by
      ext v
      change Submodule.Quotient.mk ((E * F - F * E) v) = Submodule.Quotient.mk (H v)
      rw [hEF]
    -- `ker EQ ≠ ⊥` (since `HQ` has an eigenvalue `μ` and `EQ^k q` has eigenvalue `μ + 2k`)!
    have hkerQ_ne : LinearMap.ker EQ ≠ ⊥ := by
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue HQ
      obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (Module.End.hasEigenvalue_iff.mp hμ)
      have hHq : HQ q = μ • q := Module.End.mem_eigenspace_iff.mp hq_mem
      have hH_Ek (k : ℕ) : HQ ((EQ ^ k) q) = (μ + (2 * k : ℂ)) • ((EQ ^ k) q) := by
        have h1 := congrArg (fun f : Module.End ℂ Q => f q) (sl2_H_pow_E EQ HQ FQ hHEQ k)
        simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, hHq] at h1
        rw [h1, ← add_smul, map_smul]
      have hex0 : ∃ k : ℕ, (EQ ^ k) q = 0 := by
        by_contra hall
        push Not at hall
        let n := Module.finrank ℂ Q + 1
        have hinj : Function.Injective (fun j : Fin n => μ + (2 * (j.val : ℂ))) := by
          intro a b hab
          have h2 : (2 : ℂ) * (a.val : ℂ) = (2 : ℂ) * (b.val : ℂ) := by linear_combination hab
          have h3 : (a.val : ℂ) = (b.val : ℂ) := mul_left_cancel₀ (by norm_num) h2
          exact Fin.ext (Nat.cast_injective h3)
        have hli : LinearIndependent ℂ (fun j : Fin n => (EQ ^ j.val) q) :=
          (HQ.eigenspaces_iSupIndep.comp hinj).linearIndependent _
            (fun j => Module.End.mem_eigenspace_iff.mpr (hH_Ek j.val)) (fun j => hall j.val)
        have hcard := hli.fintype_card_le_finrank
        rw [Fintype.card_fin] at hcard
        omega
      let k0 := Nat.find hex0
      have hk0_pos : 0 < k0 := by
        by_contra h0
        have hk0 : k0 = 0 := Nat.eq_zero_of_not_pos h0
        have hspec : (EQ ^ k0) q = 0 := Nat.find_spec hex0
        rw [hk0, pow_zero] at hspec
        exact hq_ne hspec
      have hne0 : (EQ ^ (k0 - 1)) q ≠ 0 := Nat.find_min hex0 (Nat.sub_lt hk0_pos Nat.one_pos)
      have hmem0 : (EQ ^ (k0 - 1)) q ∈ LinearMap.ker EQ := by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hk0_pos]
        exact Nat.find_spec hex0
      exact fun hbot => hne0 (by rw [hbot] at hmem0; exact hmem0)
    -- Pick an `HQ`-eigenvector in `ker EQ`; by `sl2_ker_eigenvalue_nat`, its weight is `m : ℕ`!
    have hHQ_ker : ∀ q ∈ LinearMap.ker EQ, HQ q ∈ LinearMap.ker EQ :=
      (sl2_ker_diag EQ HQ FQ hHEQ hHFQ hEFQ).1
    have : Nontrivial (LinearMap.ker EQ) := Submodule.nontrivial_iff_ne_bot.mpr hkerQ_ne
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (HQ.restrict hHQ_ker)
    obtain ⟨⟨qbar, hqbar_ker⟩, hqbar_eig, hqbar_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp hμ)
    have hqbar_ne' : qbar ≠ 0 := fun h => hqbar_ne (Subtype.ext h)
    have hHqbar : HQ qbar = μ • qbar := by
      have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hqbar_eig)
      simpa using this
    obtain ⟨m, rfl, _, _⟩ :=
      sl2_ker_eigenvalue_nat EQ HQ FQ hHFQ hEFQ hqbar_ne' (LinearMap.mem_ker.mp hqbar_ker) hHqbar
    -- Lift `qbar` to `w ∈ V`.
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective V0 qbar
    have hw_not : w ∉ V0 := fun hmem => hqbar_ne' ((Submodule.Quotient.mk_eq_zero V0).mpr hmem)
    have hEw_mem : E w ∈ V0 :=
      (Submodule.Quotient.mk_eq_zero V0).mp (LinearMap.mem_ker.mp hqbar_ker)
    have hHw_mem : H w - (m : ℂ) • w ∈ V0 := by
      apply (Submodule.Quotient.mk_eq_zero V0).mp
      change HQ (Submodule.Quotient.mk w) - (m : ℂ) • Submodule.Quotient.mk w = 0
      rw [hHqbar, sub_self]
    -- Decompose `H w - m • w ∈ V0` into `V0 ⊓ H.eigenspace r` and shift `w` by the `r ≠ m` parts!
    have hdec := hV0_span_int _ hHw_mem
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hdec
    obtain ⟨f, hf_mem, hf_sum⟩ := hdec
    let shift : V := ∑ r ∈ f.support.erase (m : ℤ), (((r : ℂ) - (m : ℂ))⁻¹ • f r)
    have hshift_V0 : shift ∈ V0 :=
      V0.sum_mem fun r _ => V0.smul_mem _ (hf_mem r).1
    let w' : V := w - shift
    have hw'_not : w' ∉ V0 := fun hmem =>
      hw_not (by simpa [w'] using V0.add_mem hmem hshift_V0)
    have hEw'_V0 : E w' ∈ V0 := by
      rw [map_sub]; exact V0.sub_mem hEw_mem (hV0_E shift hshift_V0)
    have hHw'_eq : H w' - (m : ℂ) • w' = f (m : ℤ) := by
      have hHshift : H shift - (m : ℂ) • shift = ∑ r ∈ f.support.erase (m : ℤ), f r := by
        simp only [shift, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hHr : H (f r) = (r : ℂ) • f r := Module.End.mem_eigenspace_iff.mp (hf_mem r).2
        have hne : (r : ℂ) - (m : ℂ) ≠ 0 := by
          intro hz
          have hZ : r = (m : ℤ) := by exact_mod_cast sub_eq_zero.mp hz
          exact Finset.ne_of_mem_erase hr hZ
        rw [hHr, smul_smul, smul_smul, ← sub_smul]
        have hc : ((r : ℂ) - (m : ℂ))⁻¹ * (r : ℂ) - (m : ℂ) * ((r : ℂ) - (m : ℂ))⁻¹ = 1 := by
          field_simp [hne]
        rw [hc, one_smul]
      have hsum_all : f (m : ℤ) + ∑ r ∈ f.support.erase (m : ℤ), f r = H w - (m : ℂ) • w := by
        by_cases hm : (m : ℤ) ∈ f.support
        · rw [← hf_sum, Finsupp.sum]
          exact Finset.add_sum_erase f.support (fun r => (f r : V)) hm
        · rw [Finsupp.notMem_support_iff.mp hm, zero_add, Finset.erase_eq_of_notMem hm,
            ← hf_sum, Finsupp.sum]
      calc
        H w' - (m : ℂ) • w' = (H w - (m : ℂ) • w) - (H shift - (m : ℂ) • shift) := by
          simp only [w', map_sub, smul_sub]; abel
        _ = (f (m : ℤ) + ∑ r ∈ f.support.erase (m : ℤ), f r) - ∑ r ∈ f.support.erase (m : ℤ), f r := by
          rw [hsum_all, hHshift]
        _ = f (m : ℤ) := add_sub_cancel_right _ _
    -- Thus `(H - m)^2 w' = 0`, so `(H - (m + 2))^2 (E w') = 0`!
    have hsq_w' : ((H - (m : ℂ) • (1 : Module.End ℂ V)) ^ 2) w' = 0 := by
      have h1 : (H - (m : ℂ) • (1 : Module.End ℂ V)) w' = f (m : ℤ) := hHw'_eq
      rw [sq, mul_apply_eq_comp, h1]
      have hHfm : H (f (m : ℤ)) = (m : ℂ) • f (m : ℤ) := by
        simpa using Module.End.mem_eigenspace_iff.mp (hf_mem (m : ℤ)).2
      simp [LinearMap.sub_apply, hHfm]
    have hsq_Ew' : ((H - (((m : ℤ) + 2 : ℤ) : ℂ) • (1 : Module.End ℂ V)) ^ 2) (E w') = 0 := by
      have hcomm : (H - (((m : ℤ) + 2 : ℤ) : ℂ) • (1 : Module.End ℂ V)) * E =
          E * (H - (m : ℂ) • (1 : Module.End ℂ V)) := by
        have hHE' : H * E = E * H + (2 : ℂ) • E := eq_add_of_sub_eq' hHE
        rw [sub_mul, hHE', mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
        push_cast; rw [add_smul]; abel
      have hcomm2 : (H - (((m : ℤ) + 2 : ℤ) : ℂ) • (1 : Module.End ℂ V)) ^ 2 * E =
          E * (H - (m : ℂ) • (1 : Module.End ℂ V)) ^ 2 := by
        rw [sq, sq, mul_assoc, hcomm, ← mul_assoc, hcomm, mul_assoc]
      have h2 := congrArg (fun g : Module.End ℂ V => g w') hcomm2
      simp only [mul_apply_eq_comp, hsq_w', map_zero] at h2
      exact h2
    -- Since `E w' ∈ V0` and `H` is diagonalizable on `V0`, `(H - (m+2))^2 (E w') = 0` gives `H (E w') = (m+2) • (E w')`!
    have hHEw' : H (E w') = (((m : ℤ) + 2 : ℤ) : ℂ) • (E w') := by
      have hdiagV0 : ⨆ μ : ℂ, Module.End.eigenspace (H.restrict hV0_H) μ = ⊤ := by
        rw [eq_top_iff]
        intro ⟨x, hx⟩ _
        have hx' := hV0_span_int x hx
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hx'
        obtain ⟨g, hg_mem, hg_sum⟩ := hx'
        have hx_eq : (⟨x, hx⟩ : V0) = ∑ r ∈ g.support, ⟨g r, (hg_mem r).1⟩ := by
          apply Subtype.ext; simpa [Finsupp.sum] using hg_sum.symm
        rw [hx_eq]
        refine Submodule.sum_mem _ fun r _ => ?_
        refine Submodule.mem_iSup_of_mem (r : ℂ) ?_
        rw [Module.End.mem_eigenspace_iff]
        apply Subtype.ext
        exact Module.End.mem_eigenspace_iff.mp (hg_mem r).2
      have hker2 := ker_sq_eq_ker_of_iSup_eigenspace_eq_top (H.restrict hV0_H) hdiagV0 (((m : ℤ) + 2 : ℤ) : ℂ)
        ⟨E w', hEw'_V0⟩ (by
          apply Subtype.ext
          simpa [sq, mul_apply_eq_comp, LinearMap.sub_apply] using hsq_Ew')
      have h1 := congrArg Subtype.val hker2
      simpa [LinearMap.sub_apply, sub_eq_zero] using h1
    -- Since `(m : ℤ) ≥ 0`, `hV0_surj` lifts `E w'` to `v0 ∈ V0` with `E v0 = E w'`!
    obtain ⟨v0, hv0_V0, _, hv0_E⟩ := hV0_surj (m : ℤ) (Int.natCast_nonneg m) (E w') hEw'_V0 hHEw'
    have hker_diff : w' - v0 ∈ LinearMap.ker E := by
      rw [LinearMap.mem_ker, map_sub, hv0_E, sub_self]
    have hdiff_V0 : w' - v0 ∈ V0 := hker_le_V0 hker_diff
    exact hw'_not (by simpa using V0.add_mem hdiff_V0 hv0_V0)
  -- Conclude all 3 statements from `V0 = ⊤`!
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro v _
    have hv := hV0_span_int v (hV0_top ▸ Submodule.mem_top)
    have hle : (⨆ r : ℤ, V0 ⊓ H.eigenspace (r : ℂ)) ≤ ⨆ r : ℤ, H.eigenspace (r : ℂ) :=
      iSup_mono fun r => inf_le_right
    exact hle hv
  · intro k v hEv hHv hk
    by_contra hv0
    obtain ⟨m, hm, _, _⟩ := sl2_ker_eigenvalue_nat E H F hHF hEF hv0 hEv hHv
    have hZ : k = (m : ℤ) := by exact_mod_cast hm
    omega
  · intro k hk w hHw
    obtain ⟨v, _, hvH, hvE⟩ := hV0_surj k hk w (hV0_top ▸ Submodule.mem_top) hHw
    exact ⟨v, hvH, hvE⟩

end SL2Module

/-! ## Section 4: Non-Circular 4-Step Graded Jacobson-Morozov on `e_7 ⊂ M_56(C)` -/

/-- Adjoint action `ad(A)` restricted to `e_7 ⊂ M_56(C)`. -/
def adE7 (A : Matrix (Fin 56) (Fin 56) ℂ) (hA : A ∈ e7Subspace) : Module.End ℂ e7Subspace where
  toFun U := ⟨A * U.1 - U.1 * A, e7_bracket_mem hA U.2⟩
  map_add' U V := by apply Subtype.ext; dsimp; noncomm_ring
  map_smul' c U := by apply Subtype.ext; dsimp; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Linear algebra helper: if `B : W →ₗ Dual W` is injective and `T` is `B`-self-adjoint,
then every `w` orthogonal to `ker T` lies in `range T`. -/
private theorem mem_range_of_orth_ker_selfAdj {W : Type*} [AddCommGroup W] [Module ℂ W]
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
private theorem ad_pow_comm_step {W : Type*} [AddCommGroup W] [Module ℂ W]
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
private lemma submodule_surj_of_inj {V : Type*} [AddCommGroup V] [Module ℂ V]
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

set_option maxHeartbeats 800000 in
/-- **Non-Circular 4-Step Finite-Dimensional Graded Jacobson-Morozov Theorem on `e_7`**:
Given any nonzero `α : Z412Alpha` whose `56 × 56` operator `e = phi1 α` satisfies `e^56 = 0`:
1. There exist `H ∈ sl_8(C)` (`H.trace = 0`) and `γ : Z412Alpha` such that
   `(phi1 α, phi0 H, phi1 γ)` is a graded `sl_2`-triple in `e_7`;
2. `H` is `SL_8(C)`-conjugate via some `g` (`g.det = 1`) to a descending rational diagonal matrix
   `diagC h` (`∑ a, h a = 0`, `∀ a ≤ b, h b ≤ h a`), sending `α` to `α' := sl8Wedge4Action g α ∈ g1Weight h 2`;
3. `h` and `α'` satisfy:
   - ungraded monotonicity: `e7WeightDim h (k + 2) ≤ e7WeightDim h k` for all `k ≥ 0`;
   - graded monotonicity: `g1WeightDim h (k + 2) ≤ g0WeightDim h k` and
     `g0WeightDim h (k + 2) ≤ g1WeightDim h k` for all `k ≥ 0`;
   - surjectivity of `ad(α') : g0Weight h 0 → g1Weight h 2`;
   - `ker(ad e')` has only nonnegative weights (`∀ U ∈ e7Weight h k, [phi1 α', U] = 0 → k < 0 → U = 0`);
   - trace orthogonality `h ⊥ ker(ad α' |_{g_0(h, 0)})` and `h ⊥ ker(ad α' |_{t})`. -/
theorem e7_graded_jacobson_morozov (α : Z412Alpha) (hα : α ≠ 0) (hnilp : phi1 α ^ 56 = 0) :
    ∃ (H : Mat8 ℂ) (γ : Z412Alpha),
      H.trace = 0 ∧
      phi0 H * phi1 α - phi1 α * phi0 H = (2 : ℂ) • phi1 α ∧
      phi0 H * phi1 γ - phi1 γ * phi0 H = (-2 : ℂ) • phi1 γ ∧
      phi1 α * phi1 γ - phi1 γ * phi1 α = phi0 H ∧
      ∃ (g : Mat8 ℂ) (h : Fin 8 → ℚ),
        g.det = 1 ∧ (∑ a, h a = 0) ∧ (∀ a b : Fin 8, a ≤ b → h b ≤ h a) ∧
        g * H * g⁻¹ = diagC h ∧
        let α' := sl8Wedge4Action g α
        α' ≠ 0 ∧ α' ∈ g1Weight h 2 ∧
        (∀ r : E7RootIdx, ∃ m : ℤ, innerQ (rootVec r) h = (m : ℚ)) ∧
        (∀ k : ℤ, 0 ≤ k → e7WeightDim h (k + 2) ≤ e7WeightDim h k) ∧
        (∀ k : ℤ, 0 ≤ k → g1WeightDim h (k + 2) ≤ g0WeightDim h k) ∧
        (∀ k : ℤ, 0 ≤ k → g0WeightDim h (k + 2) ≤ g1WeightDim h k) ∧
        (∀ β ∈ g1Weight h 2, ∃ X ∈ g0Weight h 0, sl8InfAct X α' = β) ∧
        (∀ (U : Matrix (Fin 56) (Fin 56) ℂ) (k : ℤ),
          U ∈ e7Weight h k → phi1 α' * U - U * phi1 α' = 0 → k < 0 → U = 0) ∧
        (∀ X ∈ g0Weight h 0, sl8InfAct X α' = 0 → Matrix.trace (diagC h * X) = 0) ∧
        (∀ v : Fin 8 → ℚ, (∑ a, v a = 0) →
          (∀ q : Fin 70, α' q ≠ 0 → ∑ i : Fin 4, v (bridgeRowDigit q i) = 0) →
          innerQ v h = 0) := by
  let e : Matrix (Fin 56) (Fin 56) ℂ := phi1 α
  have he_mem : e ∈ e7Subspace := phi1_mem_e7 α
  let D : Module.End ℂ e7Subspace := adE7 e he_mem
  -- Step 1: `e ⊥ ker(D^2)` under `tr_56`!
  have hstep1 : ∀ X ∈ LinearMap.ker (D ^ 2), Matrix.trace (e * X.1) = 0 := by
    intro X hX
    have hD2 : e * (e * X.1 - X.1 * e) - (e * X.1 - X.1 * e) * e = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hX)
      simpa [D, adE7, sq, mul_apply_eq_comp] using this
    exact trace_mul_eq_zero_of_comm_commutator e X.1 hnilp (sub_eq_zero.mp hD2)
  -- Step 2: Construct `y1 ∈ g_1` with `D^2 y1 = -2 • e` and `h_mat = D y1 ∈ g_0`!
  let B : e7Subspace →ₗ[ℂ] Module.Dual ℂ e7Subspace :=
    { toFun := fun U =>
        { toFun := fun V => Matrix.trace (U.1 * V.1)
          map_add' := fun V1 V2 => by simp [Matrix.mul_add]
          map_smul' := fun c V => by simp }
      map_add' := fun U1 U2 => by ext V; simp [Matrix.add_mul]
      map_smul' := fun c U => by ext V; simp }
  have hB_inj : Function.Injective B := by
    intro U1 U2 h
    apply Subtype.ext
    have h0 : U1.1 - U2.1 = 0 := e7_trace_nondegenerate (e7Subspace.sub_mem U1.2 U2.2) (fun V hV => by
      have hv := congrArg (fun f : Module.Dual ℂ e7Subspace => f ⟨V, hV⟩) h
      simpa [B, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] using hv)
    exact sub_eq_zero.mp h0
  have hD_skew : ∀ U V : e7Subspace, B (D U) V = -B U (D V) := by
    intro U V
    change Matrix.trace ((e * U.1 - U.1 * e) * V.1) = -Matrix.trace (U.1 * (e * V.1 - V.1 * e))
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm e (U.1 * V.1), Matrix.mul_assoc]
    ring
  have hD2_adj : ∀ U V : e7Subspace, B ((D ^ 2) U) V = B U ((D ^ 2) V) := by
    intro U V
    rw [sq, mul_apply_eq_comp, mul_apply_eq_comp, hD_skew, hD_skew, neg_neg]
  have hneg2_orth : ∀ X ∈ LinearMap.ker (D ^ 2), B ⟨(-2 : ℂ) • e, e7Subspace.smul_mem _ he_mem⟩ X = 0 := by
    intro X hX
    change Matrix.trace (((-2 : ℂ) • e) * X.1) = 0
    rw [Matrix.smul_mul, Matrix.trace_smul, hstep1 X hX, smul_zero]
  obtain ⟨y, hy_eq⟩ := mem_range_of_orth_ker_selfAdj B hB_inj (D ^ 2) hD2_adj
    ⟨(-2 : ℂ) • e, e7Subspace.smul_mem _ he_mem⟩ hneg2_orth
  -- Project `y` onto its `theta`-odd part `y1 ∈ g_1`!
  let y1_mat : Matrix (Fin 56) (Fin 56) ℂ := (1 / 2 : ℂ) • (y.1 - theta y.1)
  have hy1_mem : y1_mat ∈ e7Subspace :=
    e7Subspace.smul_mem _ (e7Subspace.sub_mem y.2 (e7_theta_mem y.2))
  have hy1_odd : theta y1_mat = -y1_mat := by
    have hth_sub (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M - N) = theta M - theta N := by
      simp [theta, Matrix.mul_sub, Matrix.sub_mul]
    have hth_smul (c : ℂ) (M : Matrix (Fin 56) (Fin 56) ℂ) : theta (c • M) = c • theta M := by
      simp [theta]
    change theta ((1 / 2 : ℂ) • (y.1 - theta y.1)) = -((1 / 2 : ℂ) • (y.1 - theta y.1))
    rw [hth_smul, hth_sub, theta_involutive, ← smul_neg, neg_sub]
  have hy1_g1 : ∃ β : Z412Alpha, y1_mat = phi1 β := by
    rcases hy1_mem with ⟨X, β, hXtr, hxy⟩
    have hth_add (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M + N) = theta M + theta N := by
      simp [theta, Matrix.mul_add, Matrix.add_mul]
    have h1 : theta (phi0 X + phi1 β) = phi0 X - phi1 β := by
      rw [hth_add, theta_phi0, theta_phi1, sub_eq_add_neg]
    rw [hxy, h1] at hy1_odd
    have h2 : phi0 ((2 : ℂ) • X) = 0 := by
      rw [phi0_smul]
      have : phi0 X + phi0 X = 0 := by
        have := congrArg (fun M => M + (phi0 X + phi1 β)) hy1_odd
        simpa [add_assoc, sub_add_add_cancel] using this
      rw [two_smul]; exact this
    have hX0 : X = 0 := by
      have h2X := phi0_injective_of_traceless (by rw [Matrix.trace_smul, hXtr, smul_zero])
        (Matrix.trace_zero _ _) (h2.trans phi0_zero.symm)
      exact (smul_eq_zero.mp h2X).resolve_left (by norm_num)
    exact ⟨β, by rw [hxy, hX0, phi0_zero, zero_add]⟩
  obtain ⟨β, hy1_eq_β⟩ := hy1_g1
  have htheta_D (U : Matrix (Fin 56) (Fin 56) ℂ) :
      theta (e * U - U * e) = -(e * theta U - theta U * e) := by
    have hth_sub (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M - N) = theta M - theta N := by
      simp [theta, Matrix.mul_sub, Matrix.sub_mul]
    rw [hth_sub, theta_mul, theta_mul, show theta e = -e from theta_phi1 α,
      Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, mat_neg_comm]
  have hy_D2 : e * (e * y.1 - y.1 * e) - (e * y.1 - y.1 * e) * e = (-2 : ℂ) • e := by
    have := congrArg Subtype.val hy_eq
    simpa [D, adE7, sq, mul_apply_eq_comp] using this
  have hy1_D2 : e * (e * y1_mat - y1_mat * e) - (e * y1_mat - y1_mat * e) * e = (-2 : ℂ) • e := by
    have hth2 : e * (e * theta y.1 - theta y.1 * e) - (e * theta y.1 - theta y.1 * e) * e =
        (2 : ℂ) • e := by
      have h1 := congrArg theta hy_D2
      rw [htheta_D, show theta (e * y.1 - y.1 * e) = -(e * theta y.1 - theta y.1 * e) from htheta_D y.1] at h1
      have hth_smul (c : ℂ) (M : Matrix (Fin 56) (Fin 56) ℂ) : theta (c • M) = c • theta M := by
        simp [theta]
      rw [hth_smul, show theta e = -e from theta_phi1 α] at h1
      simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_rev, neg_neg, smul_neg,
        neg_smul] at h1
      rw [add_comm, ← sub_eq_add_neg] at h1
      exact h1
    have hlin : e * (e * y.1 - y.1 * e) - (e * y.1 - y.1 * e) * e -
        (e * (e * theta y.1 - theta y.1 * e) - (e * theta y.1 - theta y.1 * e) * e) =
        (-4 : ℂ) • e := by
      rw [hy_D2, hth2, neg_smul, sub_eq_add_neg, ← neg_add, ← add_smul, ← neg_smul]
      norm_num
    change e * (e * ((1 / 2 : ℂ) • (y.1 - theta y.1)) - ((1 / 2 : ℂ) • (y.1 - theta y.1)) * e) -
      (e * ((1 / 2 : ℂ) • (y.1 - theta y.1)) - ((1 / 2 : ℂ) • (y.1 - theta y.1)) * e) * e = (-2 : ℂ) • e
    rw [mat_double_comm_smul_sub, hlin, smul_smul]; norm_num
  -- Set `H := bracket11 α β`, `h_mat := phi0 H = [e, y1]`!
  let H : Mat8 ℂ := bracket11 α β
  have hHtr : H.trace = 0 := bracket11_trace α β
  let h_mat : Matrix (Fin 56) (Fin 56) ℂ := phi0 H
  have hh_mem : h_mat ∈ e7Subspace := phi0_mem_e7 H hHtr
  have h_eq_ey1 : h_mat = e * y1_mat - y1_mat * e := by
    rw [hy1_eq_β]; exact (bracket_phi1_phi1 α β).symm
  have h_he : h_mat * e - e * h_mat = (2 : ℂ) • e := by
    rw [← mat_neg_comm, h_eq_ey1, hy1_D2, neg_smul, neg_neg]
  -- Step 3: Solve `(ad h + 2) z = [h, y1] + 2 y1` inside `ker D ∩ g_1` via `K_m = ker D ∩ im D^m`!
  let Had : Module.End ℂ e7Subspace := adE7 h_mat hh_mem
  let Yad : Module.End ℂ e7Subspace := adE7 y1_mat hy1_mem
  have hD_nilp : D ^ 112 = 0 := by
    -- Left and right multiplication by `e` commute and both vanish at power 56!
    let L : Module.End ℂ (Matrix (Fin 56) (Fin 56) ℂ) := LinearMap.mulLeft ℂ e
    let R : Module.End ℂ (Matrix (Fin 56) (Fin 56) ℂ) := LinearMap.mulRight ℂ e
    have hcomm : Commute L R := by
      ext M; simp [L, R, Matrix.mul_assoc]
    have hL56 : L ^ 56 = 0 := by
      have hpow : ∀ k : ℕ, ∀ M, (L ^ k) M = e ^ k * M := by
        intro k; induction k with
        | zero => intro M; simp
        | succ k ih => intro M; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', Matrix.mul_assoc]; rfl
      ext M; rw [hpow 56, hnilp, Matrix.zero_mul]; rfl
    have hR56 : R ^ 56 = 0 := by
      have hpow : ∀ k : ℕ, ∀ M, (R ^ k) M = M * e ^ k := by
        intro k; induction k with
        | zero => intro M; simp
        | succ k ih =>
          intro M
          rw [pow_succ, mul_apply_eq_comp, ih, pow_succ']
          change (M * e) * e ^ k = M * (e * e ^ k)
          rw [Matrix.mul_assoc]
      ext M; rw [hpow 56, hnilp, Matrix.mul_zero]; rfl
    have hLR112 : (L - R) ^ 112 = 0 := by
      rw [sub_eq_add_neg, (Commute.neg_right hcomm).add_pow]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ 112 := Finset.mem_range_succ_iff.mp hk
      by_cases h56 : 56 ≤ k
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h56
        rw [hr, pow_add, hL56, zero_mul, zero_mul, zero_mul]
      · have h56' : 56 ≤ 112 - k := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h56'
        rw [hr, pow_add, neg_pow, hR56, mul_zero, zero_mul, mul_zero, zero_mul]
    have hD_val : ∀ k : ℕ, ∀ U : e7Subspace, ((D ^ k) U).1 = ((L - R) ^ k) U.1 := by
      intro k
      induction k with
      | zero => intro U; rfl
      | succ k ih =>
        intro U
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change e * ((D ^ k) U).1 - ((D ^ k) U).1 * e = _
        rw [ih U]; rfl
    refine LinearMap.ext fun U => Subtype.ext ?_
    rw [hD_val 112 U, hLR112]; rfl
  have hHD : Had * D - D * Had = (2 : ℂ) • D := by
    refine LinearMap.ext fun U => Subtype.ext ?_
    change h_mat * (e * U.1 - U.1 * e) - (e * U.1 - U.1 * e) * h_mat -
      (e * (h_mat * U.1 - U.1 * h_mat) - (h_mat * U.1 - U.1 * h_mat) * e) =
      (2 : ℂ) • (e * U.1 - U.1 * e)
    rw [mat_jacobi_sub, h_he, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have hDY : D * Yad - Yad * D = Had := by
    refine LinearMap.ext fun U => Subtype.ext ?_
    change e * (y1_mat * U.1 - U.1 * y1_mat) - (y1_mat * U.1 - U.1 * y1_mat) * e -
      (y1_mat * (e * U.1 - U.1 * e) - (e * U.1 - U.1 * e) * y1_mat) =
      h_mat * U.1 - U.1 * h_mat
    rw [mat_jacobi_sub, h_eq_ey1]
  have hDmY : ∀ m : ℕ, D ^ (m + 1) * Yad - Yad * D ^ (m + 1) =
      ((m + 1 : ℕ) : ℂ) • ((Had - (m : ℂ) • (1 : Module.End ℂ e7Subspace)) * D ^ m) :=
    ad_pow_comm_step D Had Yad hHD hDY
  -- `Had + 2 • 1` is injective on `ker D`!
  have hHad2_inj : ∀ v ∈ LinearMap.ker D, (Had + (2 : ℂ) • 1) v = 0 → v = 0 := by
    intro v hv h2v
    have hHv : Had v = (-2 : ℂ) • v := by
      have : Had v + (2 : ℂ) • v = 0 := by simpa using h2v
      have hneg := eq_neg_of_add_eq_zero_left this
      exact hneg.trans (neg_smul (2 : ℂ) v).symm
    have hin_Km : ∀ m : ℕ, v ∈ LinearMap.range (D ^ m) := by
      intro m
      induction m with
      | zero => exact ⟨v, by simp⟩
      | succ m ih =>
        obtain ⟨u, hu⟩ := ih
        have hDm1u : (D ^ (m + 1)) u = 0 := by
          rw [pow_succ', mul_apply_eq_comp, hu]
          exact LinearMap.mem_ker.mp hv
        have heval := congrArg (fun g : Module.End ℂ e7Subspace => g u) (hDmY m)
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          one_apply_eq_self, hDm1u, map_zero, sub_zero, hu, hHv] at heval
        have hneg : (-((m + 2 : ℕ) : ℂ)) • v = (-2 : ℂ) • v - (m : ℂ) • v := by
          push_cast; rw [neg_add, add_smul, neg_smul, neg_smul]; abel
        rw [← hneg, smul_smul] at heval
        have hnz : ((m + 1 : ℕ) : ℂ) * (-((m + 2 : ℕ) : ℂ)) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
            (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
        refine ⟨(((m + 1 : ℕ) : ℂ) * (-((m + 2 : ℕ) : ℂ)))⁻¹ • Yad u, ?_⟩
        rw [map_smul, heval, smul_smul, inv_mul_cancel₀ hnz, one_smul]
    obtain ⟨u, hu⟩ := hin_Km 112
    rw [hD_nilp] at hu
    exact hu.symm
  -- Restrict `Had + 2 • 1` to `S1 := {u ∈ e7Subspace | D u = 0 ∧ theta u.1 = -u.1}`!
  let S1 : Submodule ℂ e7Subspace :=
    { carrier := {u | D u = 0 ∧ theta u.1 = -u.1}
      zero_mem' := ⟨map_zero D, by simp [theta]⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by
        have hth : theta (a.1 + b.1) = theta a.1 + theta b.1 := by
          simp [theta, Matrix.mul_add, Matrix.add_mul]
        change theta (a.1 + b.1) = -(a.1 + b.1)
        rw [hth, ha.2, hb.2]; abel⟩
      smul_mem' := fun c {a} ha => ⟨by rw [map_smul, ha.1, smul_zero], by
        have hth : theta (c • a.1) = c • theta a.1 := by simp [theta]
        change theta (c • a.1) = -(c • a.1)
        rw [hth, ha.2, smul_neg]⟩ }
  have hS1_inv : ∀ u ∈ S1, (Had + (2 : ℂ) • 1) u ∈ S1 := by
    intro u hu
    constructor
    · have h1 := congrArg (fun g : Module.End ℂ e7Subspace => g u) hHD
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hu.1,
        map_zero, smul_zero, zero_sub, neg_eq_zero] at h1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
        map_smul, h1, hu.1, smul_zero, add_zero]
    · have hth_h : theta h_mat = h_mat := theta_phi0 H
      have hth_add (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M + N) = theta M + theta N := by
        simp [theta, Matrix.mul_add, Matrix.add_mul]
      have hth_sub (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M - N) = theta M - theta N := by
        simp [theta, Matrix.mul_sub, Matrix.sub_mul]
      have hth_smul (c : ℂ) (M : Matrix (Fin 56) (Fin 56) ℂ) : theta (c • M) = c • theta M := by
        simp [theta]
      change theta ((h_mat * u.1 - u.1 * h_mat) + (2 : ℂ) • u.1) =
        -((h_mat * u.1 - u.1 * h_mat) + (2 : ℂ) • u.1)
      rw [hth_add, hth_sub, theta_mul, theta_mul, hth_h, hu.2, hth_smul, hu.2,
        Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg, smul_neg, ← mat_neg_comm, ← neg_add]
  -- Check `r := (Had + 2 • 1) ⟨y1_mat, hy1_mem⟩ ∈ S1`!
  let y1_sub : e7Subspace := ⟨y1_mat, hy1_mem⟩
  let r_sub : e7Subspace := (Had + (2 : ℂ) • 1) y1_sub
  have hr_mem : r_sub ∈ S1 := by
    constructor
    · have h1 := congrArg (fun g : Module.End ℂ e7Subspace => g y1_sub) hHD
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
      have hDy1 : D y1_sub = ⟨h_mat, hh_mem⟩ := Subtype.ext h_eq_ey1.symm
      have hHh : Had ⟨h_mat, hh_mem⟩ = 0 := Subtype.ext (sub_self (h_mat * h_mat))
      rw [hDy1, hHh, zero_sub] at h1
      have hDH : D (Had y1_sub) = -((2 : ℂ) • ⟨h_mat, hh_mem⟩) := neg_eq_iff_eq_neg.mp h1
      simp only [r_sub, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
        map_smul, hDH, hDy1, neg_add_cancel]
    · have hth_h : theta h_mat = h_mat := theta_phi0 H
      have hth_add (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M + N) = theta M + theta N := by
        simp [theta, Matrix.mul_add, Matrix.add_mul]
      have hth_sub (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M - N) = theta M - theta N := by
        simp [theta, Matrix.mul_sub, Matrix.sub_mul]
      have hth_smul (c : ℂ) (M : Matrix (Fin 56) (Fin 56) ℂ) : theta (c • M) = c • theta M := by
        simp [theta]
      change theta ((h_mat * y1_mat - y1_mat * h_mat) + (2 : ℂ) • y1_mat) =
        -((h_mat * y1_mat - y1_mat * h_mat) + (2 : ℂ) • y1_mat)
      rw [hth_add, hth_sub, theta_mul, theta_mul, hth_h, hy1_odd, hth_smul, hy1_odd,
        Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg, smul_neg, ← mat_neg_comm, ← neg_add]
  -- Solve `(Had + 2 • 1) z = r_sub` in `S1`:
  obtain ⟨z, hz_S1, hz_val⟩ := submodule_surj_of_inj S1 (Had + (2 : ℂ) • 1) hS1_inv
    (fun u hu h0 => hHad2_inj u (LinearMap.mem_ker.mpr hu.1) h0) r_sub hr_mem
  let f_sub : e7Subspace := y1_sub - z
  have hf_odd : theta f_sub.1 = -f_sub.1 := by
    have hth_sub (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M - N) = theta M - theta N := by
      simp [theta, Matrix.mul_sub, Matrix.sub_mul]
    change theta (y1_mat - z.1) = -(y1_mat - z.1)
    rw [hth_sub, hy1_odd, hz_S1.2]
    ext a b; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
  have hf_g1 : ∃ γ : Z412Alpha, f_sub.1 = phi1 γ := by
    rcases f_sub.2 with ⟨X, γ, hXtr, hxf⟩
    have hth_add (M N : Matrix (Fin 56) (Fin 56) ℂ) : theta (M + N) = theta M + theta N := by
      simp [theta, Matrix.mul_add, Matrix.add_mul]
    have h1 : theta (phi0 X + phi1 γ) = phi0 X - phi1 γ := by
      rw [hth_add, theta_phi0, theta_phi1, sub_eq_add_neg]
    rw [hxf, h1] at hf_odd
    have h2 : phi0 ((2 : ℂ) • X) = 0 := by
      rw [phi0_smul, two_smul]
      have := congrArg (fun M => M + (phi0 X + phi1 γ)) hf_odd
      simpa [add_assoc, sub_add_add_cancel] using this
    have hX0 : X = 0 := by
      have h2X := phi0_injective_of_traceless (by rw [Matrix.trace_smul, hXtr, smul_zero])
        (Matrix.trace_zero _ _) (h2.trans phi0_zero.symm)
      exact (smul_eq_zero.mp h2X).resolve_left (by norm_num)
    exact ⟨γ, by rw [hxf, hX0, phi0_zero, zero_add]⟩
  obtain ⟨γ, hf_eq_γ⟩ := hf_g1
  have h_ef : e * phi1 γ - phi1 γ * e = h_mat := by
    have hDf : D f_sub = ⟨h_mat, hh_mem⟩ := by
      simp only [f_sub, map_sub, hz_S1.1, sub_zero]
      exact Subtype.ext h_eq_ey1.symm
    have := congrArg Subtype.val hDf
    simpa [D, adE7, hf_eq_γ] using this
  have h_hf : h_mat * phi1 γ - phi1 γ * h_mat = (-2 : ℂ) • phi1 γ := by
    have h0 : (Had + (2 : ℂ) • 1) f_sub = 0 := by
      simp only [f_sub, map_sub]
      rw [hz_val, sub_self]
    have hval := congrArg Subtype.val h0
    change (h_mat * f_sub.1 - f_sub.1 * h_mat) + (2 : ℂ) • f_sub.1 = 0 at hval
    rw [hf_eq_γ] at hval
    rw [show (-2 : ℂ) • phi1 γ = -((2 : ℂ) • phi1 γ) from neg_smul (2 : ℂ) (phi1 γ)]
    exact eq_neg_of_add_eq_zero_left hval
  -- Step 4a: Apply `sl2_module_weights` to `ℂ^56` to diagonalize `dWedge2 H` with integer eigenvalues,
  -- hence diagonalize `H` in `SL_8(C)` to descending rational diagonal `diagC h`!
  have h56_sl2 := sl2_module_weights e.mulVecLin h_mat.mulVecLin (phi1 γ).mulVecLin
    (LinearMap.ext fun v => by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, h_he, Matrix.smul_mulVec])
    (LinearMap.ext fun v => by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, h_hf, Matrix.smul_mulVec])
    (LinearMap.ext fun v => by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, h_ef])
  -- Restrict `h_mat = block56 (dWedge2 H) 0 0 (-(dWedge2 H)ᵀ)` to the first 28 coordinates!
  let incl28 : (Fin 28 → ℂ) →ₗ[ℂ] (Fin 56 → ℂ) :=
    { toFun := fun v i => match (finSumFinEquiv (m := 28) (n := 28)).symm i with
        | Sum.inl p => v p
        | Sum.inr _ => 0
      map_add' := fun u v => by
        funext i; cases h : (finSumFinEquiv (m := 28) (n := 28)).symm i <;> simp [h]
      map_smul' := fun c v => by
        funext i; cases h : (finSumFinEquiv (m := 28) (n := 28)).symm i <;> simp [h] }
  let proj28 : (Fin 56 → ℂ) →ₗ[ℂ] (Fin 28 → ℂ) :=
    { toFun := fun w p => w ((finSumFinEquiv (m := 28) (n := 28)) (Sum.inl p))
      map_add' := fun _ _ => by funext p; rfl
      map_smul' := fun _ _ => by funext p; rfl }
  have hproj_incl : ∀ v : Fin 28 → ℂ, proj28 (incl28 v) = v := by
    intro v; funext p; simp [proj28, incl28]
  have hproj_hmat : ∀ w : Fin 56 → ℂ, proj28 (h_mat *ᵥ w) = dWedge2 H *ᵥ proj28 w := by
    intro w; funext p
    simp only [proj28, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, h_mat, phi0,
      block56, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := 28) (n := 28)), Fintype.sum_sum_type]
    simp
  have hincl_hmat : ∀ v : Fin 28 → ℂ, h_mat *ᵥ incl28 v = incl28 (dWedge2 H *ᵥ v) := by
    intro v; funext i
    simp only [incl28, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, h_mat, phi0,
      block56, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := 28) (n := 28)), Fintype.sum_sum_type]
    cases (finSumFinEquiv (m := 28) (n := 28)).symm i with
    | inl p => simp
    | inr p => simp
  have hdW_diag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv56 : incl28 v ∈ ⨆ k : ℤ, Module.End.eigenspace h_mat.mulVecLin (k : ℂ) := by
      rw [h56_sl2.1]; trivial
    have hmap_le : (⨆ k : ℤ, Module.End.eigenspace h_mat.mulVecLin (k : ℂ)).map proj28 ≤
        ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ := by
      rw [Submodule.map_iSup]
      refine iSup_le fun k => ?_
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.mem_iSup_of_mem (k : ℂ) ?_
      rw [Module.End.mem_eigenspace_iff]
      have h1 := congrArg proj28 (Module.End.mem_eigenspace_iff.mp hw)
      rw [map_smul] at h1
      simpa [hproj_hmat] using h1
    exact hmap_le ⟨incl28 v, hv56, hproj_incl v⟩
  have hdW_int : ∀ μ : ℂ, Module.End.HasEigenvalue (dWedge2 H).mulVecLin μ → ∃ k : ℤ, μ = (k : ℂ) := by
    intro μ hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp hμ)
    have hv_eig := Module.End.mem_eigenspace_iff.mp hv_mem
    rw [Matrix.mulVecLin_apply] at hv_eig
    have hv56_ne : incl28 v ≠ 0 := fun h => hv_ne (by rw [← hproj_incl v, h, map_zero])
    have hv56_eig : h_mat.mulVecLin (incl28 v) = μ • incl28 v := by
      change h_mat *ᵥ incl28 v = μ • incl28 v
      rw [hincl_hmat, hv_eig, map_smul]
    by_contra hnot
    push Not at hnot
    have hind := Module.End.eigenspaces_iSupIndep (f := (h_mat.mulVecLin : Module.End ℂ (Fin 56 → ℂ)))
    have hdisj : Disjoint (Module.End.eigenspace h_mat.mulVecLin μ)
        (⨆ ν ∈ Set.range (Int.cast : ℤ → ℂ), Module.End.eigenspace h_mat.mulVecLin ν) :=
      hind.disjoint_biSup (fun ⟨k, hk⟩ => hnot k hk.symm)
    have hmem2 : incl28 v ∈ ⨆ ν ∈ Set.range (Int.cast : ℤ → ℂ), Module.End.eigenspace h_mat.mulVecLin ν := by
      rw [iSup_range, h56_sl2.1]; trivial
    have hboth : incl28 v ∈ Module.End.eigenspace h_mat.mulVecLin μ ⊓
        ⨆ ν ∈ Set.range (Int.cast : ℤ → ℂ), Module.End.eigenspace h_mat.mulVecLin ν :=
      ⟨Module.End.mem_eigenspace_iff.mpr hv56_eig, hmem2⟩
    rw [hdisj.eq_bot] at hboth
    exact hv56_ne hboth
  obtain ⟨g, h, hg_det, hh_sum, hh_anti, hg_conj⟩ :=
    sl8_diag_descending_rat H hHtr hdW_diag hdW_int
  -- Conjugate the graded `sl_2`-triple `(e, h_mat, f)` by `groupEmb56 g`!
  let α' : Z412Alpha := sl8Wedge4Action g α
  let γ' : Z412Alpha := sl8Wedge4Action g γ
  let e' : Matrix (Fin 56) (Fin 56) ℂ := phi1 α'
  let h' : Matrix (Fin 56) (Fin 56) ℂ := phi0 (diagC h)
  let f' : Matrix (Fin 56) (Fin 56) ℂ := phi1 γ'
  have hG1 := groupEmb56_mul_inv g hg_det
  have hG2 := groupEmb56_inv_mul g hg_det
  have he'_eq : e' = groupEmb56 g * e * groupEmb56 g⁻¹ := (groupEmb56_conj_phi1 g hg_det α).symm
  have hh'_eq : h' = groupEmb56 g * h_mat * groupEmb56 g⁻¹ := by
    rw [groupEmb56_conj_phi0 g hg_det H, hg_conj]; rfl
  have hf'_eq : f' = groupEmb56 g * phi1 γ * groupEmb56 g⁻¹ := (groupEmb56_conj_phi1 g hg_det γ).symm
  have hconj_br (A B : Matrix (Fin 56) (Fin 56) ℂ) :
      (groupEmb56 g * A * groupEmb56 g⁻¹) * (groupEmb56 g * B * groupEmb56 g⁻¹) -
      (groupEmb56 g * B * groupEmb56 g⁻¹) * (groupEmb56 g * A * groupEmb56 g⁻¹) =
      groupEmb56 g * (A * B - B * A) * groupEmb56 g⁻¹ := by
    calc
      (groupEmb56 g * A * groupEmb56 g⁻¹) * (groupEmb56 g * B * groupEmb56 g⁻¹) -
      (groupEmb56 g * B * groupEmb56 g⁻¹) * (groupEmb56 g * A * groupEmb56 g⁻¹)
        = groupEmb56 g * A * (groupEmb56 g⁻¹ * groupEmb56 g) * B * groupEmb56 g⁻¹ -
          groupEmb56 g * B * (groupEmb56 g⁻¹ * groupEmb56 g) * A * groupEmb56 g⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = groupEmb56 g * (A * B - B * A) * groupEmb56 g⁻¹ := by
            rw [hG2]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hh'_e' : h' * e' - e' * h' = (2 : ℂ) • e' := by
    rw [hh'_eq, he'_eq, hconj_br, h_he, Matrix.mul_smul, Matrix.smul_mul]
  have hh'_f' : h' * f' - f' * h' = (-2 : ℂ) • f' := by
    rw [hh'_eq, hf'_eq, hconj_br, h_hf, Matrix.mul_smul, Matrix.smul_mul]
  have he'_f' : e' * f' - f' * e' = h' := by
    rw [he'_eq, hf'_eq, hh'_eq, hconj_br, h_ef]
  have hα'_ne : α' ≠ 0 := by
    intro hz
    have he'0 : e' = 0 := by rw [show e' = phi1 α' from rfl, hz, phi1_zero]
    have he0 : e = 0 := by
      calc
        e = (groupEmb56 g⁻¹ * groupEmb56 g) * e * (groupEmb56 g⁻¹ * groupEmb56 g) := by
            rw [hG2, Matrix.one_mul, Matrix.mul_one]
        _ = groupEmb56 g⁻¹ * e' * groupEmb56 g := by
            rw [he'_eq]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [he'0, Matrix.mul_zero, Matrix.zero_mul]
    exact hα (phi1_injective (he0.trans phi1_zero.symm))
  have hα'_wt2 : α' ∈ g1Weight h 2 := by
    rw [mem_g1Weight_iff_infAct]
    apply phi1_injective
    rw [← bracket_phi0_phi1 (diagC h) (diagC_trace h hh_sum) α', phi1_smul]
    exact hh'_e'
  -- Step 4b: Apply `sl2_module_weights` to `e7Subspace` with `(ad e', ad h', ad f')`!
  let Ead' : Module.End ℂ e7Subspace := adE7 e' (phi1_mem_e7 α')
  let Had' : Module.End ℂ e7Subspace := adE7 h' (phi0_mem_e7 _ (diagC_trace h hh_sum))
  let Fad' : Module.End ℂ e7Subspace := adE7 f' (phi1_mem_e7 γ')
  have hjac_ad (A B C : Matrix (Fin 56) (Fin 56) ℂ) (hA : A ∈ e7Subspace) (hB : B ∈ e7Subspace)
      (hC : C ∈ e7Subspace) (hbr : A * B - B * A = C) :
      adE7 A hA * adE7 B hB - adE7 B hB * adE7 A hA = adE7 C hC := by
    refine LinearMap.ext fun U => Subtype.ext ?_
    change A * (B * U.1 - U.1 * B) - (B * U.1 - U.1 * B) * A -
      (B * (A * U.1 - U.1 * A) - (A * U.1 - U.1 * A) * B) = C * U.1 - U.1 * C
    rw [← hbr]; noncomm_ring
  have he7_sl2 := sl2_module_weights Ead' Had' Fad'
    (by
      have h1 := hjac_ad h' e' ((2 : ℂ) • e') (phi0_mem_e7 _ (diagC_trace h hh_sum))
        (phi1_mem_e7 α') (e7Subspace.smul_mem _ (phi1_mem_e7 α')) hh'_e'
      rw [h1]; refine LinearMap.ext fun U => Subtype.ext ?_
      change ((2 : ℂ) • e') * U.1 - U.1 * ((2 : ℂ) • e') = (2 : ℂ) • (e' * U.1 - U.1 * e')
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (by
      have h1 := hjac_ad h' f' ((-2 : ℂ) • f') (phi0_mem_e7 _ (diagC_trace h hh_sum))
        (phi1_mem_e7 γ') (e7Subspace.smul_mem _ (phi1_mem_e7 γ')) hh'_f'
      rw [h1]; refine LinearMap.ext fun U => Subtype.ext ?_
      change ((-2 : ℂ) • f') * U.1 - U.1 * ((-2 : ℂ) • f') = (-2 : ℂ) • (f' * U.1 - U.1 * f')
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (hjac_ad e' f' h' (phi1_mem_e7 α') (phi1_mem_e7 γ')
      (phi0_mem_e7 _ (diagC_trace h hh_sum)) he'_f')
  -- Every E7 root pairing `⟨r, h⟩` is an integer!
  have hroot_int : ∀ r : E7RootIdx, ∃ m : ℤ, innerQ (rootVec r) h = (m : ℚ) := by
    intro r
    have hroot_vec : ∃ U : e7Subspace, U ≠ 0 ∧ Had' U = (innerQ (rootVec r) h : ℂ) • U := by
      cases r with
      | g0 a b hab =>
        have htr_s : (Matrix.single a b (1 : ℂ)).trace = 0 := by simp [hab]
        refine ⟨⟨phi0 (Matrix.single a b 1), phi0_mem_e7 _ htr_s⟩, ?_, ?_⟩
        · intro hz
          have h0 : Matrix.single a b (1 : ℂ) = 0 :=
            phi0_injective_of_traceless htr_s (Matrix.trace_zero _ _)
              ((congrArg Subtype.val hz).trans phi0_zero.symm)
          have := congrFun (congrFun h0 a) b
          simp at this
        · apply Subtype.ext
          change h' * phi0 (Matrix.single a b 1) - phi0 (Matrix.single a b 1) * h' =
            (innerQ (rootVec (.g0 a b hab)) h : ℂ) • phi0 (Matrix.single a b 1)
          rw [bracket_phi0_phi0, ← phi0_smul]
          refine congrArg phi0 ?_; ext i j
          rw [rootVec_g0_pairing]
          simp only [diagC, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hia : a = i
          · by_cases hjb : b = j
            · subst hia; subst hjb; push_cast; ring
            · simp [hjb]
          · simp [hia]
      | g1 q =>
        refine ⟨⟨phi1 (Pi.single q 1), phi1_mem_e7 _⟩, ?_, ?_⟩
        · intro hz
          have h0 : (Pi.single q (1 : ℂ) : Z412Alpha) = 0 :=
            phi1_injective ((congrArg Subtype.val hz).trans phi1_zero.symm)
          have := congrFun h0 q
          simp at this
        · apply Subtype.ext
          change h' * phi1 (Pi.single q 1) - phi1 (Pi.single q 1) * h' =
            (innerQ (rootVec (.g1 q)) h : ℂ) • phi1 (Pi.single q 1)
          rw [bracket_phi0_phi1 (diagC h) (diagC_trace h hh_sum), ← phi1_smul]
          refine congrArg phi1 ?_; funext r
          rw [rootVec_g1_pairing q h hh_sum, diagC, sl8InfAct_diagonal, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul]
          by_cases hrq : r = q
          · subst hrq; push_cast; simp
          · simp [hrq]
    obtain ⟨U, hU_ne, hU_eig⟩ := hroot_vec
    by_contra hnot
    push Not at hnot
    have hnotC : ∀ m : ℤ, (innerQ (rootVec r) h : ℂ) ≠ (m : ℂ) := fun m hm =>
      hnot m (by exact_mod_cast hm)
    have hind := Had'.eigenspaces_iSupIndep
    have hdisj : Disjoint (Had'.eigenspace (innerQ (rootVec r) h : ℂ))
        (⨆ ν ∈ Set.range (Int.cast : ℤ → ℂ), Had'.eigenspace ν) :=
      hind.disjoint_biSup (fun ⟨m, hm⟩ => hnotC m hm.symm)
    have hmem2 : U ∈ ⨆ ν ∈ Set.range (Int.cast : ℤ → ℂ), Had'.eigenspace ν := by
      rw [iSup_range, he7_sl2.1]; trivial
    have hboth : U ∈ Had'.eigenspace (innerQ (rootVec r) h : ℂ) ⊓
        ⨆ ν ∈ Set.range (Int.cast : ℤ → ℂ), Had'.eigenspace ν :=
      ⟨Module.End.mem_eigenspace_iff.mpr hU_eig, hmem2⟩
    rw [hdisj.eq_bot] at hboth
    exact hU_ne hboth
  -- Ungraded monotonicity `e7WeightDim h (k + 2) ≤ e7WeightDim h k` (`k ≥ 0`)!
  have hung_mono : ∀ k : ℤ, 0 ≤ k → e7WeightDim h (k + 2) ≤ e7WeightDim h k := by
    intro k hk
    rw [← finrank_e7Weight h hh_sum k, ← finrank_e7Weight h hh_sum (k + 2)]
    let φ : e7Weight h k →ₗ[ℂ] e7Weight h (k + 2) :=
      { toFun := fun U => ⟨e' * U.1 - U.1 * e', ⟨e7_bracket_mem (phi1_mem_e7 α') U.2.1, by
          rw [mat_jacobi, hh'_e', U.2.2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← add_smul]
          refine congrArg₂ (fun (c : ℂ) (A : Matrix (Fin 56) (Fin 56) ℂ) => c • A) ?_ rfl
          push_cast; ring⟩⟩
        map_add' := fun U V => by apply Subtype.ext; dsimp; exact mat_comm_add e' U.1 V.1
        map_smul' := fun c U => by apply Subtype.ext; dsimp; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
    have hφ_surj : Function.Surjective φ := by
      intro ⟨W, hW_mem, hW_eig⟩
      obtain ⟨V, hV_eig, hV_E⟩ := he7_sl2.2.2 k hk ⟨W, hW_mem⟩ (Subtype.ext hW_eig)
      refine ⟨⟨V.1, V.2, congrArg Subtype.val hV_eig⟩, ?_⟩
      apply Subtype.ext
      have hval : (Ead' V).1 = W := congrArg Subtype.val hV_E
      exact hval
    exact LinearMap.finrank_le_finrank_of_surjective hφ_surj
  -- Graded surjectivity `ad(e') : g0Weight h k → g1Weight h (k + 2)` and `g1Weight h k → g0Weight h (k + 2)`!
  have hgr_surj01 : ∀ k : ℤ, 0 ≤ k → ∀ β ∈ g1Weight h (k + 2),
      ∃ X ∈ g0Weight h k, sl8InfAct X α' = β := by
    intro k hk β hβ
    have hW_mem : phi1 β ∈ e7Weight h (k + 2) :=
      (mem_e7Weight_iff h hh_sum (k + 2) _).mpr ⟨0, β, (g0Weight h (k + 2)).zero_mem, hβ, by simp [phi0_zero]⟩
    obtain ⟨V, hV_eig, hV_E⟩ := he7_sl2.2.2 k hk ⟨phi1 β, hW_mem.1⟩ (Subtype.ext hW_mem.2)
    have hV_wt : V.1 ∈ e7Weight h k := ⟨V.2, congrArg Subtype.val hV_eig⟩
    obtain ⟨X, η, hX, hη, hV_eq⟩ := (mem_e7Weight_iff h hh_sum k V.1).mp hV_wt
    have hE_eq : e' * (phi0 X + phi1 η) - (phi0 X + phi1 η) * e' = phi1 β := by
      have := congrArg Subtype.val hV_E
      simpa [Ead', adE7, hV_eq] using this
    have hsplit : phi0 (bracket11 α' η) + phi1 (-sl8InfAct X α' - β) = 0 := by
      have h1 : e' * (phi0 X + phi1 η) - (phi0 X + phi1 η) * e' =
          phi0 (bracket11 α' η) + phi1 (-sl8InfAct X α') := by
        rw [mat_comm_add_swap, bracket_phi1_phi1, bracket_phi0_phi1 X hX.1 α',
          show -sl8InfAct X α' = (-1 : ℂ) • sl8InfAct X α' from (neg_one_smul ℂ _).symm,
          phi1_smul, neg_one_smul, sub_eq_add_neg]
      rw [h1] at hE_eq
      rw [phi1_sub, ← add_sub_assoc]
      exact sub_eq_zero.mpr hE_eq
    obtain ⟨_, hβeq⟩ := phi0_add_phi1_eq_zero (bracket11_trace α' η) hsplit
    refine ⟨-X, (g0Weight h k).neg_mem hX, ?_⟩
    rw [show -X = (-1 : ℂ) • X from (neg_one_smul ℂ X).symm, sl8InfAct_smul_left, neg_one_smul]
    exact sub_eq_zero.mp hβeq
  have hgr_mono01 : ∀ k : ℤ, 0 ≤ k → g1WeightDim h (k + 2) ≤ g0WeightDim h k := by
    intro k hk
    rw [← finrank_g0Weight h k, ← finrank_g1Weight h (k + 2)]
    let φ : g0Weight h k →ₗ[ℂ] g1Weight h (k + 2) :=
      { toFun := fun X => ⟨sl8InfAct X.1 α', by
          rw [mem_g1Weight_iff_infAct]
          apply phi1_injective
          rw [← bracket_phi0_phi1 (diagC h) (diagC_trace h hh_sum), phi1_smul,
            ← bracket_phi0_phi1 X.1 X.2.1 α']
          have hXbr : h' * phi0 X.1 - phi0 X.1 * h' = (k : ℂ) • phi0 X.1 := by
            rw [bracket_phi0_phi0, ((mem_g0Weight_iff_bracket h k X.1).mp X.2).2, phi0_smul]
          rw [mat_jacobi, hXbr, hh'_e']
          simp only [e', Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← add_smul]
          refine congrArg₂ (fun (c : ℂ) (A : Matrix (Fin 56) (Fin 56) ℂ) => c • A) ?_ rfl
          push_cast; ring⟩
        map_add' := fun X Y => Subtype.ext (sl8InfAct_add_left X.1 Y.1 α')
        map_smul' := fun c X => Subtype.ext (sl8InfAct_smul_left c X.1 α') }
    exact LinearMap.finrank_le_finrank_of_surjective (f := φ) (fun ⟨β, hβ⟩ => by
      obtain ⟨X, hX, hact⟩ := hgr_surj01 k hk β hβ
      exact ⟨⟨X, hX⟩, Subtype.ext hact⟩)
  have hgr_mono10 : ∀ k : ℤ, 0 ≤ k → g0WeightDim h (k + 2) ≤ g1WeightDim h k := by
    intro k hk
    rw [← finrank_g1Weight h k, ← finrank_g0Weight h (k + 2)]
    let φ : g1Weight h k →ₗ[ℂ] g0Weight h (k + 2) :=
      { toFun := fun η => ⟨bracket11 α' η.1, by
          rw [mem_g0Weight_iff_bracket]
          refine ⟨bracket11_trace α' η.1, ?_⟩
          apply phi0_injective_of_traceless
            (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
            (by rw [Matrix.trace_smul, bracket11_trace, smul_zero])
          rw [← bracket_phi0_phi0, phi0_smul, ← bracket_phi1_phi1 α' η.1]
          have hηbr : h' * phi1 η.1 - phi1 η.1 * h' = (k : ℂ) • phi1 η.1 := by
            rw [bracket_phi0_phi1 (diagC h) (diagC_trace h hh_sum),
              (mem_g1Weight_iff_infAct h k η.1).mp η.2, phi1_smul]
          rw [mat_jacobi, hh'_e', hηbr]
          simp only [e', Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← add_smul]
          refine congrArg₂ (fun (c : ℂ) (A : Matrix (Fin 56) (Fin 56) ℂ) => c • A) ?_ rfl
          push_cast; ring⟩
        map_add' := fun η1 η2 => Subtype.ext (by
          change bracket11 α' (η1.1 + η2.1) = bracket11 α' η1.1 + bracket11 α' η2.1
          apply phi0_injective_of_traceless (bracket11_trace _ _)
            (by rw [Matrix.trace_add, bracket11_trace, bracket11_trace, add_zero])
          rw [phi0_add, ← bracket_phi1_phi1, ← bracket_phi1_phi1, ← bracket_phi1_phi1, phi1_add]
          exact mat_comm_add _ _ _)
        map_smul' := fun c η => Subtype.ext (by
          change bracket11 α' (c • η.1) = c • bracket11 α' η.1
          apply phi0_injective_of_traceless (bracket11_trace _ _)
            (by rw [Matrix.trace_smul, bracket11_trace, smul_zero])
          rw [phi0_smul, ← bracket_phi1_phi1, ← bracket_phi1_phi1, phi1_smul,
            Matrix.mul_smul, Matrix.smul_mul, smul_sub]) }
    have hφ_surj : Function.Surjective φ := by
      intro ⟨Y, hY⟩
      have hW_mem : phi0 Y ∈ e7Weight h (k + 2) :=
        (mem_e7Weight_iff h hh_sum (k + 2) _).mpr ⟨Y, 0, hY, (g1Weight h (k + 2)).zero_mem, by simp [phi1_zero]⟩
      obtain ⟨V, hV_eig, hV_E⟩ := he7_sl2.2.2 k hk ⟨phi0 Y, hW_mem.1⟩ (Subtype.ext hW_mem.2)
      obtain ⟨X, η, hX, hη, hV_eq⟩ := (mem_e7Weight_iff h hh_sum k V.1).mp ⟨V.2, congrArg Subtype.val hV_eig⟩
      have hE_eq : e' * (phi0 X + phi1 η) - (phi0 X + phi1 η) * e' = phi0 Y := by
        have := congrArg Subtype.val hV_E
        simpa [Ead', adE7, hV_eq] using this
      have hsplit : phi0 (bracket11 α' η - Y) + phi1 (-sl8InfAct X α') = 0 := by
        have h1 : e' * (phi0 X + phi1 η) - (phi0 X + phi1 η) * e' =
            phi0 (bracket11 α' η) + phi1 (-sl8InfAct X α') := by
          rw [mat_comm_add_swap, bracket_phi1_phi1, bracket_phi0_phi1 X hX.1 α',
            show -sl8InfAct X α' = (-1 : ℂ) • sl8InfAct X α' from (neg_one_smul ℂ _).symm,
            phi1_smul, neg_one_smul, sub_eq_add_neg]
        rw [h1] at hE_eq
        rw [phi0_sub, sub_add_eq_add_sub]
        exact sub_eq_zero.mpr hE_eq
      obtain ⟨hYeq, _⟩ := phi0_add_phi1_eq_zero (by rw [Matrix.trace_sub, bracket11_trace, hY.1, sub_self]) hsplit
      exact ⟨⟨η, hη⟩, Subtype.ext (sub_eq_zero.mp hYeq)⟩
    exact LinearMap.finrank_le_finrank_of_surjective hφ_surj
  -- Trace orthogonality: `h' = [e', f']` implies `tr_56(h' * U) = 0` whenever `[e', U] = 0`!
  have htr_orth_g0 : ∀ X ∈ g0Weight h 0, sl8InfAct X α' = 0 → Matrix.trace (diagC h * X) = 0 := by
    intro X hX hact
    have hcomm : e' * phi0 X - phi0 X * e' = 0 := by
      have h1 := bracket_phi0_phi1 X hX.1 α'
      rw [hact, phi1_zero] at h1
      rw [← mat_neg_comm, h1, neg_zero]
    have htr56 : Matrix.trace (h' * phi0 X) = 0 := by
      calc
        Matrix.trace (h' * phi0 X)
          = Matrix.trace ((e' * f' - f' * e') * phi0 X) := by rw [he'_f']
        _ = Matrix.trace (e' * (f' * phi0 X)) - Matrix.trace (f' * (e' * phi0 X)) := by
            rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Matrix.trace (f' * (phi0 X * e' - e' * phi0 X)) := by
            rw [Matrix.trace_mul_comm e' (f' * phi0 X), Matrix.mul_assoc, Matrix.mul_sub,
              Matrix.trace_sub]
        _ = 0 := by
            have hcomm' : phi0 X * e' - e' * phi0 X = 0 := by
              rw [← mat_neg_comm, hcomm, neg_zero]
            rw [hcomm', Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_phi0_phi0 (diagC h) X (diagC_trace h hh_sum) hX.1] at htr56
    exact (mul_eq_zero.mp htr56).resolve_left (by norm_num)
  have htr_orth_t : ∀ v : Fin 8 → ℚ, (∑ a, v a = 0) →
      (∀ q : Fin 70, α' q ≠ 0 → ∑ i : Fin 4, v (bridgeRowDigit q i) = 0) →
      innerQ v h = 0 := by
    intro v hv_sum hv_orth
    have hv_mem : diagC v ∈ g0Weight h 0 := by
      refine ⟨diagC_trace v hv_sum, fun a b hab => ?_⟩
      have hne : a ≠ b := by rintro rfl; simp at hab
      simp [diagC, hne]
    have hv_act : sl8InfAct (diagC v) α' = 0 := by
      funext q
      rw [diagC, sl8InfAct_diagonal]
      by_cases hq : α' q = 0
      · rw [hq, mul_zero]; rfl
      · have hs : (∑ i : Fin 4, (v (bridgeRowDigit q i) : ℂ)) = 0 := by exact_mod_cast hv_orth q hq
        rw [hs, zero_mul]; rfl
    have htr := htr_orth_g0 (diagC v) hv_mem hv_act
    have htrC : ((innerQ v h : ℚ) : ℂ) = 0 := by
      rw [diagC, diagC, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at htr
      unfold innerQ; push_cast
      simpa [mul_comm] using htr
    exact_mod_cast htrC
  refine ⟨H, γ, hHtr, h_he, h_hf, h_ef, g, h, hg_det, hh_sum, hh_anti, hg_conj,
    hα'_ne, hα'_wt2, hroot_int, hung_mono, hgr_mono01, hgr_mono10, hgr_surj01 0 le_rfl,
    fun U k hU hUcomm hk => ?_, htr_orth_g0, htr_orth_t⟩
  exact congrArg Subtype.val (he7_sl2.2.1 k ⟨U, hU.1⟩ (Subtype.ext hUcomm) (Subtype.ext hU.2) hk)

/-! ## Section 5: Dynkin-Kostant Simple-Root Bound Without Lifting `W(E_7)` to `Aut(e_7)` -/

/-- Root vector `E_r ∈ e_7` attached to an explicit `E_7` root index `r : E7RootIdx`. -/
def e7RootVec (r : E7RootIdx) : Matrix (Fin 56) (Fin 56) ℂ :=
  match r with
  | .g0 a b _ => phi0 (Matrix.single a b 1)
  | .g1 q => phi1 (Pi.single q 1)

theorem e7RootVec_mem (r : E7RootIdx) : e7RootVec r ∈ e7Subspace := by
  cases r with
  | g0 a b hab => exact phi0_mem_e7 _ (by simp [hab])
  | g1 q => exact phi1_mem_e7 _

theorem e7RootVec_ne_zero (r : E7RootIdx) : e7RootVec r ≠ 0 := by
  cases r with
  | g0 a b hab =>
    intro hz
    have h0 : Matrix.single a b (1 : ℂ) = 0 :=
      phi0_injective_of_traceless (by simp [hab]) (Matrix.trace_zero _ _) (hz.trans phi0_zero.symm)
    have := congrFun (congrFun h0 a) b
    simp at this
  | g1 q =>
    intro hz
    have h0 : (Pi.single q (1 : ℂ) : Z412Alpha) = 0 :=
      phi1_injective (hz.trans phi1_zero.symm)
    have := congrFun h0 q
    simp at this

theorem bracket_diagC_e7RootVec (u : Fin 8 → ℚ) (hu : ∑ a : Fin 8, u a = 0) (r : E7RootIdx) :
    phi0 (diagC u) * e7RootVec r - e7RootVec r * phi0 (diagC u) =
      (innerQ (rootVec r) u : ℂ) • e7RootVec r := by
  cases r with
  | g0 a b hab =>
    dsimp [e7RootVec]
    rw [bracket_phi0_phi0, ← phi0_smul]
    refine congrArg phi0 ?_; ext i j
    rw [rootVec_g0_pairing]
    simp only [diagC, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hia : a = i
    · by_cases hjb : b = j
      · subst hia; subst hjb; push_cast; ring
      · simp [hjb]
    · simp [hia]
  | g1 q =>
    dsimp [e7RootVec]
    rw [bracket_phi0_phi1 (diagC u) (diagC_trace u hu), ← phi1_smul]
    refine congrArg phi1 ?_; funext s
    rw [rootVec_g1_pairing q u hu, diagC, sl8InfAct_diagonal, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases hsq : s = q
    · subst hsq; push_cast; simp
    · simp [hsq]

/-- If the sum of two roots `rootVec r1 + rootVec r2` is neither `0` nor a root in `Φ(E_7)`,
then their root vectors commute: `[E_{r1}, E_{r2}] = 0`! -/
theorem bracket_e7RootVec_eq_zero_of_not_root (r1 r2 : E7RootIdx)
    (hne0 : rootVec r1 + rootVec r2 ≠ 0)
    (hnot : ∀ δ : E7RootIdx, rootVec r1 + rootVec r2 ≠ rootVec δ) :
    e7RootVec r1 * e7RootVec r2 - e7RootVec r2 * e7RootVec r1 = 0 := by
  let M := e7RootVec r1 * e7RootVec r2 - e7RootVec r2 * e7RootVec r1
  have hM_mem : M ∈ e7Subspace := e7_bracket_mem (e7RootVec_mem r1) (e7RootVec_mem r2)
  rcases hM_mem with ⟨X, η, hXtr, hM_eq⟩
  let w : Fin 8 → ℚ := rootVec r1 + rootVec r2
  have hw_sum : ∑ a : Fin 8, w a = 0 := by
    simp only [w, Pi.add_apply, Finset.sum_add_distrib, rootVec_sum_zero, add_zero]
  have hweight (u : Fin 8 → ℚ) (hu : ∑ a : Fin 8, u a = 0) :
      phi0 (diagC u) * M - M * phi0 (diagC u) = (innerQ w u : ℂ) • M := by
    rw [show M = e7RootVec r1 * e7RootVec r2 - e7RootVec r2 * e7RootVec r1 from rfl, mat_jacobi,
      bracket_diagC_e7RootVec u hu r1, bracket_diagC_e7RootVec u hu r2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← add_smul, w, innerQ_add_left]
    push_cast; rfl
  have hcomp (u : Fin 8 → ℚ) (hu : ∑ a : Fin 8, u a = 0) :
      diagC u * X - X * diagC u = (innerQ w u : ℂ) • X ∧
      sl8InfAct (diagC u) η = (innerQ w u : ℂ) • η := by
    have h1 := hweight u hu
    rw [hM_eq] at h1
    have h2 : phi0 (diagC u * X - X * diagC u - (innerQ w u : ℂ) • X) +
        phi1 (sl8InfAct (diagC u) η - (innerQ w u : ℂ) • η) = 0 := by
      rw [phi0_sub, phi0_smul, phi1_sub, phi1_smul, ← bracket_phi0_phi0,
        ← bracket_phi0_phi1 (diagC u) (diagC_trace u hu) η, mat_add_sub_comm]
      rw [mat_comm_add, smul_add] at h1
      exact sub_eq_zero.mpr h1
    have htr' : (diagC u * X - X * diagC u - (innerQ w u : ℂ) • X).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self,
        Matrix.trace_smul, hXtr, smul_zero, sub_zero]
    obtain ⟨hX0, hη0⟩ := phi0_add_phi1_eq_zero htr' h2
    exact ⟨sub_eq_zero.mp hX0, sub_eq_zero.mp hη0⟩
  have hinner_pos (v : Fin 8 → ℚ) (hv : v ≠ 0) : innerQ v v ≠ 0 := by
    intro hz
    apply hv; funext a
    have hsq : ∀ b : Fin 8, (0 : ℚ) ≤ v b * v b := fun b => mul_self_nonneg (v b)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hsq b)).mp hz a (Finset.mem_univ a)
    exact mul_self_eq_zero.mp h0
  have hX0 : X = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      have he := congrFun (congrFun (hcomp w hw_sum).1 a) a
      simp only [diagC, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.smul_apply, smul_eq_mul] at he
      rw [mul_comm (X a a), sub_self] at he
      have hne : (innerQ w w : ℂ) ≠ 0 := by exact_mod_cast hinner_pos w hne0
      exact (mul_eq_zero.mp he.symm).resolve_left hne
    · let u : Fin 8 → ℚ := w - rootVec (.g0 a b hab)
      have hu_sum : ∑ i, u i = 0 := by
        simp only [u, Pi.sub_apply, Finset.sum_sub_distrib, hw_sum, rootVec_sum_zero, sub_self]
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hnot (.g0 a b hab))
      have he := congrFun (congrFun (hcomp u hu_sum).1 a) b
      simp only [diagC, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.smul_apply, smul_eq_mul] at he
      have hdiff : ((u a : ℂ) - (u b : ℂ)) - (innerQ w u : ℂ) = -(innerQ u u : ℂ) := by
        have hQ : (u a - u b) - innerQ w u = -innerQ u u := by
          rw [← rootVec_g0_pairing a b hab u]
          change innerQ (rootVec (.g0 a b hab)) u - innerQ w u = -innerQ (w - rootVec (.g0 a b hab)) u
          rw [innerQ_sub_left]; ring
        exact_mod_cast hQ
      have hmul : (-(innerQ u u : ℂ)) * X a b = 0 := by
        rw [← hdiff]; linear_combination he
      have hne : -(innerQ u u : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hinner_pos u hu_ne)
      exact (mul_eq_zero.mp hmul).resolve_left hne
  have hη0 : η = 0 := by
    funext q
    let u : Fin 8 → ℚ := w - rootVec (.g1 q)
    have hu_sum : ∑ i, u i = 0 := by
      simp only [u, Pi.sub_apply, Finset.sum_sub_distrib, hw_sum, rootVec_sum_zero, sub_self]
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hnot (.g1 q))
    have he := congrFun (hcomp u hu_sum).2 q
    rw [diagC, sl8InfAct_diagonal, Pi.smul_apply, smul_eq_mul] at he
    have hdiff : (∑ i : Fin 4, (u (bridgeRowDigit q i) : ℂ)) - (innerQ w u : ℂ) = -(innerQ u u : ℂ) := by
      have hQ : (∑ i : Fin 4, u (bridgeRowDigit q i)) - innerQ w u = -innerQ u u := by
        rw [← rootVec_g1_pairing q u hu_sum]
        unfold u; rw [innerQ_sub_left]; ring
      exact_mod_cast hQ
    have hmul : (-(innerQ u u : ℂ)) * η q = 0 := by
      rw [← hdiff]; linear_combination he
    have hne : -(innerQ u u : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hinner_pos u hu_ne)
    exact (mul_eq_zero.mp hmul).resolve_left hne
  change M = 0
  rw [hM_eq, hX0, hη0, phi0_zero, phi1_zero, add_zero]

/-- **Dynkin-Kostant Simple-Root Bound (`e7_characteristic_in_012`)**:
For any rational diagonal Cartan vector `h` arising from a graded `sl_2`-triple with `α ∈ g1Weight h 2`,
its `E_7`-dominant Weyl conjugate `h' = weylAct w h` has simple-root pairings in `{0, 1, 2}`,
and both `4 * h'` and `4 * h` are integer vectors (`4 h', 4 h ∈ Z^8`)! -/
theorem e7_characteristic_in_012 (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (α : Z412Alpha) (hα2 : α ∈ g1Weight h 2)
    (hroot_int : ∀ r : E7RootIdx, ∃ m : ℤ, innerQ (rootVec r) h = (m : ℚ))
    (hker : ∀ (U : Matrix (Fin 56) (Fin 56) ℂ) (k : ℤ),
      U ∈ e7Weight h k → phi1 α * U - U * phi1 α = 0 → k < 0 → U = 0) :
    ∃ w : List (Fin 7),
      let h' := weylAct w h
      (∑ a : Fin 8, h' a = 0) ∧
      (∀ i : Fin 7, innerQ (simpleRoot i) h' = 0 ∨ innerQ (simpleRoot i) h' = 1 ∨
        innerQ (simpleRoot i) h' = 2) ∧
      (∀ a : Fin 8, ∃ z : ℤ, 4 * h' a = (z : ℚ)) ∧
      (∀ a : Fin 8, ∃ z : ℤ, 4 * h a = (z : ℚ)) := by
  obtain ⟨w, hh'_dom⟩ := exists_weyl_dominant h hh
  have hh'_sum : ∑ a : Fin 8, weylAct w h a = 0 := weylAct_sum_zero w h hh
  set h' := weylAct w h
  have hinner_sum (c : Fin 7 → ℚ) (v : Fin 8 → ℚ) :
      innerQ (∑ j : Fin 7, c j • simpleRoot j) v = ∑ j : Fin 7, c j * innerQ (simpleRoot j) v := by
    simp only [innerQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  -- Every root pairing with `h'` is an integer!
  have hroot_int' : ∀ r : E7RootIdx, ∃ m : ℤ, innerQ (rootVec r) h' = (m : ℚ) := by
    intro r
    have h1 : innerQ (rootVec r) h' = innerQ (rootVec (weylRootPerm w.reverse r)) h := by
      rw [rootVec_weylRootPerm, weylAct_innerQ_adj w (rootVec r) h]
    rw [h1]; exact hroot_int _
  -- Show `innerQ (simpleRoot i) h' ≤ 2` for every `i : Fin 7`!
  have hle2 : ∀ i : Fin 7, innerQ (simpleRoot i) h' = 0 ∨ innerQ (simpleRoot i) h' = 1 ∨
      innerQ (simpleRoot i) h' = 2 := by
    intro i
    obtain ⟨mi, hmi⟩ := hroot_int' (simpleRootIdx i)
    have hmi_nn : 0 ≤ mi := by
      have := hh'_dom i; rw [simpleRoot, hmi] at this; exact_mod_cast this
    by_cases hle : mi ≤ 2
    · have : mi = 0 ∨ mi = 1 ∨ mi = 2 := by omega
      rcases this with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;>
        simpa [simpleRoot] using hmi
    · -- Contradiction if `mi ≥ 3`: pull back `γ = w⁻¹(-α_i)` directly to `h`!
      exfalso
      have hmi_ge3 : 3 ≤ mi := by omega
      obtain ⟨r_neg, hr_neg⟩ := neg_rootVec_mem (simpleRootIdx i)
      let γ : E7RootIdx := weylRootPerm w.reverse r_neg
      have hγ_h : innerQ (rootVec γ) h = (-mi : ℤ) := by
        calc
          innerQ (rootVec γ) h = innerQ (weylAct w.reverse (rootVec r_neg)) h := by
            rw [rootVec_weylRootPerm]
          _ = innerQ (rootVec r_neg) h' := (weylAct_innerQ_adj w (rootVec r_neg) h).symm
          _ = -innerQ (simpleRoot i) h' := by
            rw [hr_neg, simpleRoot, innerQ_neg_left]
          _ = (-mi : ℤ) := by rw [simpleRoot, hmi]; push_cast; rfl
      have hEγ_wt : e7RootVec γ ∈ e7Weight h (-mi) := by
        refine ⟨e7RootVec_mem γ, ?_⟩
        rw [bracket_diagC_e7RootVec h hh γ, hγ_h]
        push_cast; rfl
      -- Prove `[phi1 α, e7RootVec γ] = 0` by expanding `α = ∑_{q, wt=2} α q • Pi.single q 1`!
      have hcomm_γ : phi1 α * e7RootVec γ - e7RootVec γ * phi1 α = 0 := by
        have hα_decomp : α = ∑ q : Fin 70, α q • Pi.single q 1 := by
          funext r
          rw [Finset.sum_apply, Finset.sum_eq_single r]
          · simp
          · intro q _ hqr; simp [hqr.symm]
          · simp
        have hphi1_decomp : phi1 α = ∑ q : Fin 70, α q • phi1 (Pi.single q 1) := by
          conv_lhs => rw [hα_decomp]
          have hsum (s : Finset (Fin 70)) (f : Fin 70 → Z412Alpha) :
              phi1 (∑ q ∈ s, f q) = ∑ q ∈ s, phi1 (f q) := by
            induction s using Finset.cons_induction with
            | empty => exact phi1_zero
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, phi1_add, ih]
          rw [hsum]
          refine Finset.sum_congr rfl fun q _ => phi1_smul _ _
        rw [hphi1_decomp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hαq : α q = 0
        · simp [hαq]
        · rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
          have hq_wt2 : innerQ (rootVec (.g1 q)) h = 2 := by
            rw [rootVec_g1_pairing q h hh]
            by_contra hne
            exact hαq (hα2 q hne)
          -- Show `rootVec (.g1 q) + rootVec γ ∉ Φ ∪ {0}` via its image under `w`!
          let β' : E7RootIdx := weylRootPerm w (.g1 q)
          have hβ'_h' : innerQ (rootVec β') h' = 2 := by
            rw [rootVec_weylRootPerm, weylAct_innerQ]; exact hq_wt2
          have hβ'_nonneg : ∀ j : Fin 7, 0 ≤ rootSimpleCoeff β' j := by
            rcases rootSimpleCoeff_same_sign β' with hnn | hnp
            · exact hnn
            · exfalso
              have hle0 : innerQ (rootVec β') h' ≤ 0 := by
                rw [root_eq_sum_simpleRoots β', hinner_sum]
                refine Finset.sum_nonpos fun j _ =>
                  mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hnp j)) (hh'_dom j)
              linarith
          have hci_zero : rootSimpleCoeff β' i = 0 := by
            have hsum_eq : (2 : ℚ) = ∑ j : Fin 7, (rootSimpleCoeff β' j : ℚ) * innerQ (simpleRoot j) h' := by
              rw [← hβ'_h', root_eq_sum_simpleRoots β', hinner_sum]
            have hle_sum : (rootSimpleCoeff β' i : ℚ) * innerQ (simpleRoot i) h' ≤ 2 := by
              rw [hsum_eq]
              exact Finset.single_le_sum (fun j _ =>
                mul_nonneg (Int.cast_nonneg (hβ'_nonneg j)) (hh'_dom j)) (Finset.mem_univ i)
            have hci_nn : (0 : ℚ) ≤ (rootSimpleCoeff β' i : ℚ) := Int.cast_nonneg (hβ'_nonneg i)
            have hmi_q : (3 : ℚ) ≤ innerQ (simpleRoot i) h' := by
              rw [simpleRoot, hmi]; exact_mod_cast hmi_ge3
            have h3 : (3 : ℚ) * (rootSimpleCoeff β' i : ℚ) ≤ 2 := by nlinarith
            have hZ : 3 * rootSimpleCoeff β' i ≤ 2 := by exact_mod_cast h3
            have hci_nnZ := hβ'_nonneg i
            omega
          have hex_pos : ∃ j : Fin 7, 0 < rootSimpleCoeff β' j := by
            by_contra hall
            push Not at hall
            have hall0 : ∀ j : Fin 7, rootSimpleCoeff β' j = 0 := fun j =>
              le_antisymm (hall j) (hβ'_nonneg j)
            have h0 : rootVec β' = 0 := by
              rw [root_eq_sum_simpleRoots β']
              simp [hall0]
            exact rootVec_ne_zero β' h0
          obtain ⟨j0, hj0_pos⟩ := hex_pos
          have hw_img : weylAct w (rootVec (.g1 q) + rootVec γ) = rootVec β' - simpleRoot i := by
            rw [weylAct_add, ← rootVec_weylRootPerm w (.g1 q), rootVec_weylRootPerm w.reverse r_neg,
              weylAct_reverse_right, hr_neg, simpleRoot, sub_eq_add_neg]
          have hpair_cw (k : Fin 7) :
              innerQ (rootVec β' - simpleRoot i) (coweight k) =
                (rootSimpleCoeff β' k : ℚ) - (if i = k then 1 else 0) := by
            rw [innerQ_sub_left, innerQ_simpleRoot_coweight, root_eq_sum_simpleRoots β', hinner_sum]
            congr 1
            rw [Finset.sum_eq_single k]
            · simp [innerQ_simpleRoot_coweight]
            · intro r _ hrk; simp [innerQ_simpleRoot_coweight, hrk]
            · simp
          have hne0 : rootVec (.g1 q) + rootVec γ ≠ 0 := by
            intro hz
            have h1 := congrArg (fun v => innerQ (weylAct w v) (coweight i)) hz
            rw [hw_img, hpair_cw i, hci_zero] at h1
            have h0 : weylAct w 0 = 0 := by
              have hadd := weylAct_add w 0 0
              rw [add_zero] at hadd
              funext a
              have ha := congrFun hadd a
              simp only [Pi.add_apply, Pi.zero_apply] at ha ⊢
              linarith
            rw [h0] at h1
            simp [innerQ] at h1
          have hnot_root : ∀ δ : E7RootIdx, rootVec (.g1 q) + rootVec γ ≠ rootVec δ := by
            intro δ hδ
            let δ' := weylRootPerm w δ
            have hδ'_eq : rootVec δ' = rootVec β' - simpleRoot i := by
              rw [rootVec_weylRootPerm, ← hδ, hw_img]
            have hcoeff_δ' (k : Fin 7) :
                (rootSimpleCoeff δ' k : ℚ) = (rootSimpleCoeff β' k : ℚ) - (if i = k then 1 else 0) := by
              rw [← hpair_cw k, ← hδ'_eq, root_eq_sum_simpleRoots δ', hinner_sum,
                Finset.sum_eq_single k]
              · simp [innerQ_simpleRoot_coweight]
              · intro r _ hrk; simp [innerQ_simpleRoot_coweight, hrk]
              · simp
            have hci_neg : rootSimpleCoeff δ' i = -1 := by
              have h1 := hcoeff_δ' i
              simp only [hci_zero, ite_true, Int.cast_zero, zero_sub] at h1
              exact_mod_cast h1
            have hj0_ne : i ≠ j0 := by rintro rfl; omega
            have hcj0_pos : 0 < rootSimpleCoeff δ' j0 := by
              have h1 := hcoeff_δ' j0
              simp only [hj0_ne, ite_false, sub_zero] at h1
              have hZ : rootSimpleCoeff δ' j0 = rootSimpleCoeff β' j0 := by exact_mod_cast h1
              omega
            rcases rootSimpleCoeff_same_sign δ' with hnn | hnp
            · have := hnn i; omega
            · have := hnp j0; omega
          have hbr0 := bracket_e7RootVec_eq_zero_of_not_root (.g1 q) γ hne0 hnot_root
          change α q • (e7RootVec (.g1 q) * e7RootVec γ - e7RootVec γ * e7RootVec (.g1 q)) = 0
          rw [hbr0, smul_zero]
      have hzero := hker (e7RootVec γ) (-mi) hEγ_wt hcomm_γ (by omega)
      exact e7RootVec_ne_zero γ hzero
  -- Integrality `4 * h' a ∈ ℤ` from `cartan_eq_sum_coweights`!
  have h4h' : ∀ a : Fin 8, ∃ z : ℤ, 4 * h' a = (z : ℚ) := by
    intro a
    have hdecomp := congrFun (cartan_eq_sum_coweights h' hh'_sum) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hdecomp
    have hcoeff_int : ∀ i : Fin 7, ∃ m : ℤ, innerQ (simpleRoot i) h' = (m : ℚ) :=
      fun i => hroot_int' (simpleRootIdx i)
    choose m hm using hcoeff_int
    refine ⟨∑ i : Fin 7, m i * coweight4Z i a, ?_⟩
    rw [hdecomp, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i, coweight]; ring
  -- Integrality `4 * h a ∈ ℤ` by pulling back along `w.reverse` (each `simpleReflect` shifts by `m * (2 * rootVec2Z)`)!
  have h4_weyl : ∀ (u : List (Fin 7)) (v : Fin 8 → ℚ),
      (∀ r : E7RootIdx, ∃ m : ℤ, innerQ (rootVec r) v = (m : ℚ)) →
      (∀ a : Fin 8, ∃ z : ℤ, 4 * v a = (z : ℚ)) →
      ∀ a : Fin 8, ∃ z : ℤ, 4 * weylAct u v a = (z : ℚ) := by
    intro u
    induction u with
    | nil => intro v _ h4 a; exact h4 a
    | cons i u ih =>
      intro v hint h4 a
      rw [weylAct_cons]
      obtain ⟨za, hza⟩ := ih v hint h4 a
      have hmi_ex : ∃ m : ℤ, innerQ (simpleRoot i) (weylAct u v) = (m : ℚ) := by
        have h1 : innerQ (simpleRoot i) (weylAct u v) =
            innerQ (rootVec (weylRootPerm u.reverse (simpleRootIdx i))) v := by
          rw [rootVec_weylRootPerm, ← weylAct_innerQ_adj, simpleRoot]
        rw [h1]; exact hint _
      obtain ⟨mi, hmi⟩ := hmi_ex
      refine ⟨za - mi * (2 * rootVec2Z (simpleRootIdx i) a), ?_⟩
      simp only [simpleReflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [innerQ_comm (weylAct u v) (simpleRoot i), hmi, simpleRoot, rootVec]
      push_cast; linear_combination hza
  have h4h : ∀ a : Fin 8, ∃ z : ℤ, 4 * h a = (z : ℚ) := by
    have hback : weylAct w.reverse h' = h := weylAct_reverse_left w h
    intro a
    rw [← hback]
    exact h4_weyl w.reverse h' hroot_int' h4h' a
  exact ⟨w, hh'_sum, hle2, h4h', h4h⟩

/-- **Ungraded `E_7` Trace Orthogonality at the `E_7`-Dominant Diagram `h' = weylAct w h`**:
If `v ∈ t` is orthogonal to every weight-2 root of `E_7` at `h'`, then `⟨v, h'⟩ = 0`!
(Used directly by `CCZ412NullconeCore` to eliminate the 142 ungraded trace-orthogonality obstructions.) -/
theorem e7_ungraded_trace_orth_dominant (w : List (Fin 7)) (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (α : Z412Alpha) (hα2 : α ∈ g1Weight h 2)
    (htr_t : ∀ u : Fin 8 → ℚ, (∑ a, u a = 0) →
      (∀ q : Fin 70, α q ≠ 0 → ∑ i : Fin 4, u (bridgeRowDigit q i) = 0) → innerQ u h = 0)
    (v : Fin 8 → ℚ) (hv_sum : ∑ a : Fin 8, v a = 0)
    (hv_orth : ∀ r : E7RootIdx, innerQ (rootVec r) (weylAct w h) = 2 → innerQ (rootVec r) v = 0) :
    innerQ v (weylAct w h) = 0 := by
  let u : Fin 8 → ℚ := weylAct w.reverse v
  have hu_sum : ∑ a, u a = 0 := weylAct_sum_zero w.reverse v hv_sum
  have hu_orth : ∀ q : Fin 70, α q ≠ 0 → ∑ i : Fin 4, u (bridgeRowDigit q i) = 0 := by
    intro q hαq
    rw [← rootVec_g1_pairing q u hu_sum]
    have hq2 : innerQ (rootVec (.g1 q)) h = 2 := by
      rw [rootVec_g1_pairing q h hh]
      by_contra hne; exact hαq (hα2 q hne)
    let r' : E7RootIdx := weylRootPerm w (.g1 q)
    have hr'2 : innerQ (rootVec r') (weylAct w h) = 2 := by
      rw [rootVec_weylRootPerm, weylAct_innerQ]; exact hq2
    calc
      innerQ (rootVec (.g1 q)) u = innerQ (weylAct w (rootVec (.g1 q))) v := by
        dsimp only [u]
        rw [weylAct_innerQ_adj w.reverse (rootVec (.g1 q)) v, List.reverse_reverse]
      _ = innerQ (rootVec r') v := by rw [rootVec_weylRootPerm]
      _ = 0 := hv_orth r' hr'2
  have hu_h : innerQ u h = 0 := htr_t u hu_sum hu_orth
  rw [weylAct_innerQ_adj w v h]
  exact hu_h

/-! ## Section 6: Euclidean Open-Orbit Uniqueness (`graded_open_orbit_unique`) -/

/-- The centralizer subgroup `Z_{SL_8}(h) = {g ∈ SL_8(C) | g * diagC h = diagC h * g}`. -/
def zSL8 (h : Fin 8 → ℚ) : Set (Mat8 ℂ) :=
  {g : Mat8 ℂ | g.det = 1 ∧ g * diagC h = diagC h * g}

theorem sl8Wedge4Action_mem_g1Weight {h : Fin 8 → ℚ} (hh : ∑ a : Fin 8, h a = 0)
    {g : Mat8 ℂ} (hg : g ∈ zSL8 h) {α : Z412Alpha} (hα : α ∈ g1Weight h 2) :
    sl8Wedge4Action g α ∈ g1Weight h 2 := by
  rw [mem_g1Weight_iff_infAct] at hα ⊢
  apply phi1_injective
  rw [← bracket_phi0_phi1 (diagC h) (diagC_trace h hh), phi1_smul]
  have hG1 := groupEmb56_mul_inv g hg.1
  have hG2 := groupEmb56_inv_mul g hg.1
  have hdh_conj : g * diagC h * g⁻¹ = diagC h := by
    rw [hg.2, Matrix.mul_assoc, Matrix.mul_nonsing_inv g (hg.1 ▸ isUnit_one), Matrix.mul_one]
  have hphi0_conj : groupEmb56 g * phi0 (diagC h) * groupEmb56 g⁻¹ = phi0 (diagC h) := by
    rw [groupEmb56_conj_phi0 g hg.1, hdh_conj]
  have hphi1_conj : groupEmb56 g * phi1 α * groupEmb56 g⁻¹ = phi1 (sl8Wedge4Action g α) :=
    groupEmb56_conj_phi1 g hg.1 α
  have hbr0 : phi0 (diagC h) * phi1 α - phi1 α * phi0 (diagC h) = ((2 : ℤ) : ℂ) • phi1 α := by
    rw [bracket_phi0_phi1 (diagC h) (diagC_trace h hh) α, hα, phi1_smul]
  calc
    phi0 (diagC h) * phi1 (sl8Wedge4Action g α) - phi1 (sl8Wedge4Action g α) * phi0 (diagC h)
      = (groupEmb56 g * phi0 (diagC h) * groupEmb56 g⁻¹) * (groupEmb56 g * phi1 α * groupEmb56 g⁻¹) -
        (groupEmb56 g * phi1 α * groupEmb56 g⁻¹) * (groupEmb56 g * phi0 (diagC h) * groupEmb56 g⁻¹) := by
          rw [hphi0_conj, hphi1_conj]
    _ = groupEmb56 g * phi0 (diagC h) * (groupEmb56 g⁻¹ * groupEmb56 g) * phi1 α * groupEmb56 g⁻¹ -
        groupEmb56 g * phi1 α * (groupEmb56 g⁻¹ * groupEmb56 g) * phi0 (diagC h) * groupEmb56 g⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = groupEmb56 g * (phi0 (diagC h) * phi1 α - phi1 α * phi0 (diagC h)) * groupEmb56 g⁻¹ := by
          rw [hG2]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = ((2 : ℤ) : ℂ) • phi1 (sl8Wedge4Action g α) := by
          rw [hbr0, Matrix.mul_smul, Matrix.smul_mul, hphi1_conj]

/-- Infinitesimal action `ad(x) : g0Weight h 0 →ₗ[ℂ] g1Weight h 2` for `x ∈ g1Weight h 2`. -/
def ad01 (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) (x : g1Weight h 2) :
    g0Weight h 0 →ₗ[ℂ] g1Weight h 2 where
  toFun X := ⟨sl8InfAct X.1 x.1, by
    rw [mem_g1Weight_iff_infAct]
    apply phi1_injective
    rw [← bracket_phi0_phi1 (diagC h) (diagC_trace h hh), phi1_smul,
      ← bracket_phi0_phi1 X.1 X.2.1 x.1]
    have hXbr : phi0 (diagC h) * phi0 X.1 - phi0 X.1 * phi0 (diagC h) = 0 := by
      rw [bracket_phi0_phi0, ((mem_g0Weight_iff_bracket h 0 X.1).mp X.2).2, Int.cast_zero,
        zero_smul, phi0_zero]
    have hxbr : phi0 (diagC h) * phi1 x.1 - phi1 x.1 * phi0 (diagC h) = ((2 : ℤ) : ℂ) • phi1 x.1 := by
      rw [bracket_phi0_phi1 (diagC h) (diagC_trace h hh), (mem_g1Weight_iff_infAct h 2 x.1).mp x.2,
        phi1_smul]
    rw [mat_jacobi, hXbr, hxbr]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_sub]⟩
  map_add' X Y := Subtype.ext (sl8InfAct_add_left X.1 Y.1 x.1)
  map_smul' c X := Subtype.ext (sl8InfAct_smul_left c X.1 x.1)

/-- Coordinate type of `g1Weight h 2` (equipped with the standard Euclidean/product topology). -/
abbrev Weight2Idx (h : Fin 8 → ℚ) :=
  {q : Fin 70 // (∑ i : Fin 4, h (bridgeRowDigit q i)) = 2}

def embedWeight2 (h : Fin 8 → ℚ) (v : Weight2Idx h → ℂ) : g1Weight h 2 :=
  ⟨fun q => if hq : (∑ i : Fin 4, h (bridgeRowDigit q i)) = 2 then v ⟨q, hq⟩ else 0, by
    intro q hne
    have hne' : (∑ i : Fin 4, h (bridgeRowDigit q i)) ≠ 2 := by simpa using hne
    simp only [hne', dite_false]⟩

def coordWeight2 (h : Fin 8 → ℚ) (x : g1Weight h 2) : Weight2Idx h → ℂ :=
  fun q => x.1 q.1

theorem embed_coordWeight2 (h : Fin 8 → ℚ) (x : g1Weight h 2) :
    embedWeight2 h (coordWeight2 h x) = x := by
  apply Subtype.ext; funext q
  by_cases hq : (∑ i : Fin 4, h (bridgeRowDigit q i)) = 2
  · simp [embedWeight2, coordWeight2, hq]
  · simp only [embedWeight2, hq, dite_false]
    exact (x.2 q (by simpa using hq)).symm

theorem coord_embedWeight2 (h : Fin 8 → ℚ) (v : Weight2Idx h → ℂ) :
    coordWeight2 h (embedWeight2 h v) = v := by
  funext q; simp [embedWeight2, coordWeight2, q.2]

/-- Elementary `HasStrictFDerivAt` for finite sums. -/
private theorem hasStrictFDerivAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (f' : ι → E →L[ℂ] ℂ) (a : E)
    (hf : ∀ i ∈ s, HasStrictFDerivAt (f i) (f' i) a) :
    HasStrictFDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasStrictFDerivAt_const (0 : ℂ) a
  | insert i s his ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert his
    rw [h1, Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Elementary `HasStrictFDerivAt` for finite products with product-rule derivative. -/
private theorem hasStrictFDerivAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → E → ℂ) (f' : ι → E →L[ℂ] ℂ) (a : E)
    (hf : ∀ i ∈ s, HasStrictFDerivAt (f i) (f' i) a) :
    HasStrictFDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j a) • f' i) a := by
  induction s using Finset.induction_on with
  | empty => simpa using hasStrictFDerivAt_const (1 : ℂ) a
  | insert i s his ih =>
    have h1 : (fun x => ∏ j ∈ insert i s, f j x) = fun x => f i x * ∏ j ∈ s, f j x := by
      funext x; exact Finset.prod_insert his
    rw [h1]
    have hmul := (hf i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    convert hmul using 1
    rw [Finset.sum_insert his, Finset.erase_insert his, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => his (h ▸ hj)
    rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (by simp [his]), smul_smul]

set_option maxHeartbeats 800000 in
/-- **Openness of Every `Z_{SL_8}(h)`-Orbit in `U_h`**:
For every `y ∈ g1Weight h 2` with `ad01 h hh y` surjective, its `Z_{SL_8}(h)`-orbit contains
a Euclidean neighborhood of `coordWeight2 h y` in `Weight2Idx h → ℂ`. -/
theorem orbit_mem_nhds_of_surj (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (y : g1Weight h 2) (hsurj : Function.Surjective (ad01 h hh y)) :
    {z : Weight2Idx h → ℂ | ∃ g ∈ zSL8 h, sl8Wedge4Action g y.1 = (embedWeight2 h z).1} ∈
      𝓝 (coordWeight2 h y) := by
  let d0 := Module.finrank ℂ (g0Weight h 0)
  let b0 : Module.Basis (Fin d0) ℂ (g0Weight h 0) := Module.finBasis ℂ (g0Weight h 0)
  -- Linear map `L : (Fin d0 → ℂ) → Mat8 ℂ` parametrizing `g0Weight h 0`.
  let L : (Fin d0 → ℂ) →ₗ[ℂ] Mat8 ℂ :=
    { toFun := fun v => ∑ j : Fin d0, v j • (b0 j).1
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
  have hL_mem (v : Fin d0 → ℂ) : L v ∈ g0Weight h 0 :=
    (g0Weight h 0).sum_mem fun j _ => (g0Weight h 0).smul_mem (v j) (b0 j).2
  have hL_tr (v : Fin d0 → ℂ) : (L v).trace = 0 := (hL_mem v).1
  have hL_comm (v : Fin d0 → ℂ) : L v * diagC h = diagC h * L v := by
    have hbr := ((mem_g0Weight_iff_bracket h 0 (L v)).mp (hL_mem v)).2
    rw [Int.cast_zero, zero_smul, sub_eq_zero] at hbr
    exact hbr.symm
  let L_entry (a b : Fin 8) : (Fin d0 → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => L v a b
        map_add' := fun u v => by simp [map_add]
        map_smul' := fun c v => by simp [map_smul] }
  -- Step 1: `v ↦ (1 - L v).det` has strict FDeriv `0` at `v = 0` (since `(L v).trace = 0`!).
  let detF : (Fin d0 → ℂ) → ℂ := fun v => (1 - L v).det
  have hdetF_0 : detF 0 = 1 := by simp [detF]
  have hdetF_deriv : HasStrictFDerivAt detF (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) 0 := by
    have hdet_eq : detF = fun v => ∑ σ : Equiv.Perm (Fin 8),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 8, (1 - L v) (σ i) i := by
      funext v
      dsimp only [detF]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    have hterm (σ : Equiv.Perm (Fin 8)) :
        HasStrictFDerivAt (fun v => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 8, (1 - L v) (σ i) i)
          (if σ = 1 then -∑ i : Fin 8, L_entry i i else 0) 0 := by
      have hfac (i : Fin 8) :
          HasStrictFDerivAt (fun v => (1 - L v) (σ i) i) (-L_entry (σ i) i) 0 := by
        have h1 : (fun v => (1 - L v) (σ i) i) = fun v => (1 : Mat8 ℂ) (σ i) i - L_entry (σ i) i v := by
          funext v; simp [L_entry]
        rw [h1]
        have hs := (hasStrictFDerivAt_const ((1 : Mat8 ℂ) (σ i) i) (0 : Fin d0 → ℂ)).sub
          (L_entry (σ i) i).hasStrictFDerivAt
        have hzd : (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) - L_entry (σ i) i = -L_entry (σ i) i := zero_sub _
        rwa [hzd] at hs
      have hprod := hasStrictFDerivAt_finset_prod Finset.univ
        (fun i v => (1 - L v) (σ i) i) (fun i => -L_entry (σ i) i) 0 (fun i _ => hfac i)
      have hmul := hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
      have hf_eq : (((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ∑ i : Fin 8, (∏ j ∈ Finset.univ.erase i, (1 - L 0) (σ j) j) • (-L_entry (σ i) i)) =
          (if σ = 1 then -∑ i : Fin 8, L_entry i i else 0) := by
        by_cases hσ : σ = 1
        · subst hσ
          simp only [ite_true, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul,
            Equiv.Perm.coe_one, id_eq, map_zero, sub_zero, Matrix.one_apply_eq, Finset.prod_const_one,
            Finset.sum_neg_distrib]
        · simp only [hσ, ite_false]
          have hex1 : ∃ i1 : Fin 8, σ i1 ≠ i1 := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          obtain ⟨i1, hi1⟩ := hex1
          have hi2 : σ (σ i1) ≠ σ i1 := fun h => hi1 (σ.injective h)
          have hsum0 : (∑ i : Fin 8, (∏ j ∈ Finset.univ.erase i, (1 - L 0) (σ j) j) • (-L_entry (σ i) i)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hprod0 : (∏ j ∈ Finset.univ.erase i, (1 - L 0) (σ j) j) = 0 := by
              by_cases h1 : i = i1
              · apply Finset.prod_eq_zero (i := σ i1)
                · exact Finset.mem_erase.mpr ⟨h1 ▸ hi1, Finset.mem_univ _⟩
                · simp [hi2]
              · apply Finset.prod_eq_zero (i := i1)
                · exact Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ _⟩
                · simp [hi1]
            rw [hprod0]; ext v; simp
          rw [hsum0]; ext v; simp
      rwa [hf_eq] at hmul
    have hsum := hasStrictFDerivAt_finset_sum Finset.univ _ _ 0 (fun σ _ => hterm σ)
    have hsum_eq : (∑ σ : Equiv.Perm (Fin 8), if σ = 1 then -∑ i : Fin 8, L_entry i i else 0) = 0 := by
      rw [Finset.sum_ite_eq' Finset.univ 1]
      simp only [Finset.mem_univ, ite_true]
      ext v
      have htr := hL_tr v
      simp only [_root_.zero_apply, _root_.neg_apply, FunLike.coe_sum, Finset.sum_apply,
        L_entry, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.trace] at htr
      simp only [Matrix.diag] at htr
      rw [htr, neg_zero]
    rwa [hsum_eq] at hsum
  -- Step 2: `gInv v := scaleLast (detF v)⁻¹ * (1 - L v)` has strict FDeriv `-L` at `0`!
  let scaleLast (c : ℂ) : Mat8 ℂ := diagonal (fun i => if i = 7 then c else 1)
  let gInv (v : Fin d0 → ℂ) : Mat8 ℂ := scaleLast (detF v)⁻¹ * (1 - L v)
  have hdetF_inv_deriv : HasStrictFDerivAt (fun v => (detF v)⁻¹) (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) 0 := by
    have h1 := (hasStrictDerivAt_inv (by rw [hdetF_0]; exact one_ne_zero)).hasStrictFDerivAt.comp 0 hdetF_deriv
    simpa [ContinuousLinearMap.comp_zero] using h1
  have hgInv_0 : gInv 0 = 1 := by
    simp [gInv, hdetF_0, scaleLast]
  have hgInv_entry_deriv (a b : Fin 8) :
      HasStrictFDerivAt (fun v => gInv v a b) (-L_entry a b) 0 := by
    have heq : (fun v => gInv v a b) =
        fun v => (if a = 7 then (detF v)⁻¹ else 1) * (1 - L v) a b := by
      funext v; simp [gInv, scaleLast, Matrix.diagonal_mul]
    rw [heq]
    have h1 : HasStrictFDerivAt (fun v => if a = 7 then (detF v)⁻¹ else 1) (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) 0 := by
      by_cases ha : a = 7
      · simpa [ha] using hdetF_inv_deriv
      · simpa [ha] using hasStrictFDerivAt_const (1 : ℂ) (0 : Fin d0 → ℂ)
    have h2 : HasStrictFDerivAt (fun v => (1 - L v) a b) (-L_entry a b) 0 := by
      have : (fun v => (1 - L v) a b) = fun v => (1 : Mat8 ℂ) a b - L_entry a b v := by
        funext v; simp [L_entry]
      rw [this]
      have hs := (hasStrictFDerivAt_const ((1 : Mat8 ℂ) a b) (0 : Fin d0 → ℂ)).sub
        (L_entry a b).hasStrictFDerivAt
      have hzd : (0 : (Fin d0 → ℂ) →L[ℂ] ℂ) - L_entry a b = -L_entry a b := zero_sub _
      rwa [hzd] at hs
    have hmul := h1.mul h2
    have hval1 : (if a = 7 then (detF 0)⁻¹ else (1 : ℂ)) = 1 := by
      rw [hdetF_0, inv_one]; split_ifs <;> rfl
    have hf_eq : ((if a = 7 then (detF 0)⁻¹ else (1 : ℂ)) • (-L_entry a b) +
        (1 - L 0) a b • (0 : (Fin d0 → ℂ) →L[ℂ] ℂ)) = -L_entry a b := by
      ext v
      simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, hval1, one_smul,
        smul_zero, add_zero]
    rwa [hf_eq] at hmul
  -- Step 3: `wedge2 (gInv v) p r` has strict FDeriv `-dWedge2 (L v) p r` at `0`!
  let dW2_entry (p r : Fin 28) : (Fin d0 → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => dWedge2 (L v) p r
        map_add' := fun u v => by simp [map_add, dWedge2_add]
        map_smul' := fun c v => by simp [map_smul, dWedge2_smul] }
  have hwedge2_deriv (p r : Fin 28) :
      HasStrictFDerivAt (fun v => wedge2 (gInv v) p r) (-dW2_entry p r) 0 := by
    have heq : (fun v => wedge2 (gInv v) p r) = fun v =>
        gInv v (lo p) (lo r) * gInv v (hi p) (hi r) -
        gInv v (lo p) (hi r) * gInv v (hi p) (lo r) := by
      funext v; exact wedge2_entry (gInv v) p r
    rw [heq]
    have h1 := (hgInv_entry_deriv (lo p) (lo r)).mul (hgInv_entry_deriv (hi p) (hi r))
    have h2 := (hgInv_entry_deriv (lo p) (hi r)).mul (hgInv_entry_deriv (hi p) (lo r))
    have hsub := h1.sub h2
    have hf_eq : (gInv 0 (lo p) (lo r) • (-L_entry (hi p) (hi r)) +
          gInv 0 (hi p) (hi r) • (-L_entry (lo p) (lo r)) -
          (gInv 0 (lo p) (hi r) • (-L_entry (hi p) (lo r)) +
           gInv 0 (hi p) (lo r) • (-L_entry (lo p) (hi r)))) = -dW2_entry p r := by
      ext v
      simp only [hgInv_0, _root_.neg_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, dW2_entry, L_entry, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, dWedge2, Matrix.of_apply]
      ring
    rwa [hf_eq] at hsub
  -- Step 4: `F v q := pull4 (gInv v) y.1 q.1` has strict FDeriv `v ↦ (q ↦ sl8InfAct (L v) y.1 q.1)` at `0`!
  let F : (Fin d0 → ℂ) → (Weight2Idx h → ℂ) := fun v q => pull4 (gInv v) y.1 q.1
  let f' : (Fin d0 → ℂ) →L[ℂ] (Weight2Idx h → ℂ) :=
    ContinuousLinearMap.pi fun q =>
      LinearMap.toContinuousLinearMap
        { toFun := fun v => sl8InfAct (L v) y.1 q.1
          map_add' := fun u v => by simp [map_add, sl8InfAct_add_left]
          map_smul' := fun c v => by simp [map_smul, sl8InfAct_smul_left] }
  have hF_0 : F 0 = coordWeight2 h y := by
    funext q
    change pull4 (gInv 0) y.1 q.1 = y.1 q.1
    rw [hgInv_0]
    have h1 := congrFun (sl8Wedge4Action_one y.1) q.1
    simpa [sl8Wedge4Action] using h1
  have hF_deriv : HasStrictFDerivAt F f' 0 := by
    refine hasStrictFDerivAt_pi'.mpr fun q => ?_
    let p0 := bridgeSlot q.1.rev 0
    let p5 := bridgeSlot q.1.rev 5
    have hpull_eq : (fun v => F v q) = fun v =>
        epsilon ℂ q.1.rev *
          ∑ r : Fin 28, ∑ s : Fin 28,
            wedge2 (gInv v) r p0 * wedgeMatrix48 y.1 r s * wedge2 (gInv v) s p5 := by
      funext v
      simp only [F, pull4, p0, p5, Matrix.mul_apply, Matrix.transpose_apply]
      refine congrArg (epsilon ℂ q.1.rev * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
    rw [hpull_eq]
    have hterm (r s : Fin 28) :
        HasStrictFDerivAt
          (fun v => wedge2 (gInv v) r p0 * wedgeMatrix48 y.1 r s * wedge2 (gInv v) s p5)
          (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
           (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5) 0 := by
      have h1 := (hwedge2_deriv r p0).mul_const (wedgeMatrix48 y.1 r s)
      have h2 := h1.mul (hwedge2_deriv s p5)
      have hf_eq :
          ((wedge2 (gInv 0) r p0 * wedgeMatrix48 y.1 r s) • (-dW2_entry s p5) +
            wedge2 (gInv 0) s p5 • (wedgeMatrix48 y.1 r s • (-dW2_entry r p0))) =
          (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
           (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5) := by
        ext v
        simp only [hgInv_0, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
          _root_.neg_apply, smul_eq_mul]
        ring
      rwa [hf_eq] at h2
    have hsum1 (r : Fin 28) := hasStrictFDerivAt_finset_sum Finset.univ _ _ 0 (fun s _ => hterm r s)
    have hsum2 := hasStrictFDerivAt_finset_sum Finset.univ _ _ 0 (fun r _ => hsum1 r)
    have hsc := hsum2.const_mul (epsilon ℂ q.1.rev)
    have hf_eq :
        (epsilon ℂ q.1.rev •
            ∑ r : Fin 28, ∑ s : Fin 28,
              (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
               (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5)) =
        (ContinuousLinearMap.proj q).comp f' := by
      ext v
      change (epsilon ℂ q.1.rev •
          ∑ r : Fin 28, ∑ s : Fin 28,
            (-(wedgeMatrix48 y.1 r s * wedge2 (1 : Mat8 ℂ) s p5) • dW2_entry r p0 -
             (wedge2 (1 : Mat8 ℂ) r p0 * wedgeMatrix48 y.1 r s) • dW2_entry s p5)) v =
        sl8InfAct (L v) y.1 q.1
      simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, _root_.sub_apply,
        smul_eq_mul, dW2_entry, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        wedge2_one, Matrix.one_apply, sl8InfAct, hL_tr v, zero_mul, zero_sub, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, p0, p5]
      have hA : (∑ r : Fin 28, ∑ s : Fin 28,
          (-(wedgeMatrix48 y.1 r s * (if s = p5 then (1 : ℂ) else 0)) * dWedge2 (L v) r p0 -
           (if r = p0 then (1 : ℂ) else 0) * wedgeMatrix48 y.1 r s * dWedge2 (L v) s p5)) =
          -((∑ r : Fin 28, dWedge2 (L v) r p0 * wedgeMatrix48 y.1 r p5) +
            ∑ s : Fin 28, wedgeMatrix48 y.1 p0 s * dWedge2 (L v) s p5) := by
        simp only [Finset.sum_sub_distrib]
        have hL1 : (∑ r : Fin 28, ∑ s : Fin 28,
            -(wedgeMatrix48 y.1 r s * (if s = p5 then (1 : ℂ) else 0)) * dWedge2 (L v) r p0) =
            -(∑ r : Fin 28, dWedge2 (L v) r p0 * wedgeMatrix48 y.1 r p5) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single p5]
          · simp [mul_comm]
          · intro s _ hs; simp [hs]
          · simp
        have hL2 : (∑ r : Fin 28, ∑ s : Fin 28,
            (if r = p0 then (1 : ℂ) else 0) * wedgeMatrix48 y.1 r s * dWedge2 (L v) s p5) =
            ∑ s : Fin 28, wedgeMatrix48 y.1 p0 s * dWedge2 (L v) s p5 := by
          rw [Finset.sum_eq_single p0]
          · refine Finset.sum_congr rfl fun s _ => by simp
          · intro r _ hr; refine Finset.sum_eq_zero fun s _ => by simp [hr]
          · simp
        rw [hL1, hL2]; ring
      rw [hA]; ring
    rwa [hf_eq] at hsc
  -- Step 5: `f'` is surjective since `ad01 h hh y` is surjective!
  have hf'_surj : f'.range = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨X, hX⟩ := hsurj (embedWeight2 h w)
    refine ⟨fun j => b0.repr X j, ?_⟩
    funext q
    have hLX : L (fun j => b0.repr X j) = X.1 := by
      have hval := congrArg Subtype.val (b0.sum_repr X)
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      exact hval
    have hq := congrFun (congrArg Subtype.val hX) q.1
    change sl8InfAct (L (fun j => b0.repr X j)) y.1 q.1 = w q
    rw [hLX]
    simpa [ad01, embedWeight2, q.2] using hq
  -- Step 6: Apply `HasStrictFDerivAt.map_nhds_eq_of_surj`!
  have hmap : Filter.map F (𝓝 (0 : Fin d0 → ℂ)) = 𝓝 (coordWeight2 h y) := by
    rw [← hF_0]
    exact hF_deriv.map_nhds_eq_of_surj hf'_surj
  -- Neighborhood `V = {v | detF v ≠ 0} ∈ 𝓝 0` maps into the `Z_{SL_8}(h)`-orbit!
  let V : Set (Fin d0 → ℂ) := {v | detF v ≠ 0}
  have hV_nhds : V ∈ 𝓝 (0 : Fin d0 → ℂ) := by
    have hcont : ContinuousAt detF 0 := hdetF_deriv.hasFDerivAt.continuousAt
    have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact hcont.preimage_mem_nhds (hopen.mem_nhds (by rw [hdetF_0]; exact one_ne_zero))
  have hFV_nhds : F '' V ∈ 𝓝 (coordWeight2 h y) := by
    rw [← hmap]
    exact Filter.image_mem_map hV_nhds
  refine Filter.mem_of_superset hFV_nhds ?_
  rintro z ⟨v, hv, rfl⟩
  have hgInv_det : (gInv v).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ i : Fin 8, if i = 7 then (detF v)⁻¹ else (1 : ℂ)) = (detF v)⁻¹ := by
      rw [Finset.prod_eq_single 7]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [hprod, inv_mul_cancel₀ hv]
  have hgInv_comm : gInv v * diagC h = diagC h * gInv v := by
    have hsc_comm : scaleLast (detF v)⁻¹ * diagC h = diagC h * scaleLast (detF v)⁻¹ := by
      simp only [scaleLast, diagC, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    have h1L_comm : (1 - L v) * diagC h = diagC h * (1 - L v) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hL_comm v]
    calc
      scaleLast (detF v)⁻¹ * (1 - L v) * diagC h
        = scaleLast (detF v)⁻¹ * ((1 - L v) * diagC h) := Matrix.mul_assoc _ _ _
      _ = scaleLast (detF v)⁻¹ * (diagC h * (1 - L v)) := by rw [h1L_comm]
      _ = (scaleLast (detF v)⁻¹ * diagC h) * (1 - L v) := (Matrix.mul_assoc _ _ _).symm
      _ = (diagC h * scaleLast (detF v)⁻¹) * (1 - L v) := by rw [hsc_comm]
      _ = diagC h * (scaleLast (detF v)⁻¹ * (1 - L v)) := Matrix.mul_assoc _ _ _
  let g : Mat8 ℂ := (gInv v)⁻¹
  have hg_det : g.det = 1 := by rw [Matrix.det_nonsing_inv, hgInv_det, Ring.inverse_one]
  have hginv : g⁻¹ = gInv v := Matrix.nonsing_inv_nonsing_inv (gInv v) (hgInv_det ▸ isUnit_one)
  have hg_comm : g * diagC h = diagC h * g := by
    have hu : IsUnit (gInv v).det := hgInv_det ▸ isUnit_one
    calc
      g * diagC h = g * (diagC h * (gInv v * g)) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = g * ((diagC h * gInv v) * g) := by simp only [Matrix.mul_assoc]
      _ = g * ((gInv v * diagC h) * g) := by rw [hgInv_comm]
      _ = (g * gInv v) * (diagC h * g) := by simp only [Matrix.mul_assoc]
      _ = diagC h * g := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hact_mem : sl8Wedge4Action g y.1 ∈ g1Weight h 2 :=
    sl8Wedge4Action_mem_g1Weight hh ⟨hg_det, hg_comm⟩ y.2
  have hact_eq : sl8Wedge4Action g y.1 = pull4 (gInv v) y.1 := by
    rw [sl8Wedge4Action, hg_det, one_smul, hginv]
  refine ⟨g, ⟨hg_det, hg_comm⟩, ?_⟩
  funext q
  by_cases hq : (∑ i : Fin 4, h (bridgeRowDigit q i)) = 2
  · simp only [embedWeight2, hq, dite_true, F, hact_eq]
  · simp only [embedWeight2, hq, dite_false]
    exact hact_mem q (by simpa using hq)

/-- **Path-Connectedness of the Surjective Locus `U_h`**:
For any `x, y ∈ g1Weight h 2` with `ad01 h hh x` and `ad01 h hh y` both surjective, there is a
continuous path `γ : ℝ → Weight2Idx h → ℂ` from `coordWeight2 h x` to `coordWeight2 h y` staying
inside `U_h` for all `t ∈ [0, 1]`. -/
theorem exists_path_in_surj_locus (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (x y : g1Weight h 2)
    (hx : Function.Surjective (ad01 h hh x))
    (hy : Function.Surjective (ad01 h hh y)) :
    ∃ γ : ℝ → Weight2Idx h → ℂ,
      Continuous γ ∧
      γ 0 = coordWeight2 h x ∧
      γ 1 = coordWeight2 h y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (ad01 h hh (embedWeight2 h (γ t))) := by
  let d0 := Module.finrank ℂ (g0Weight h 0)
  let b0 : Module.Basis (Fin d0) ℂ (g0Weight h 0) := Module.finBasis ℂ (g0Weight h 0)
  let M (z : g1Weight h 2) : Matrix (Weight2Idx h) (Fin d0) ℂ :=
    Matrix.of fun q j => (ad01 h hh z (b0 j)).1 q.1
  -- Extract maximal nonsingular column submatrices at `x` and `y`!
  have hfind_cols (z : g1Weight h 2) (hz : Function.Surjective (ad01 h hh z)) :
      ∃ col : Weight2Idx h → Fin d0, ((M z).submatrix id col).det ≠ 0 := by
    let S : Set (Weight2Idx h → ℂ) := Set.range (fun j : Fin d0 => (M z).col j)
    have hSspan : Submodule.span ℂ S = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨X, hX⟩ := hz (embedWeight2 h w)
      have hw : w = ∑ j : Fin d0, b0.repr X j • (M z).col j := by
        funext q
        have h1 : ad01 h hh z X = ∑ j : Fin d0, b0.repr X j • ad01 h hh z (b0 j) := by
          conv_lhs => rw [← b0.sum_repr X]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
        have hq := congrFun (congrArg Subtype.val (h1.symm.trans hX)) q.1
        simpa [M, embedWeight2, q.2, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hq.symm
      rw [hw]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ S
    have hBtop : Submodule.span ℂ B = ⊤ := by rw [hBspan, hSspan]
    let bB : Module.Basis B ℂ (Weight2Idx h → ℂ) :=
      Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact le_of_eq hBtop.symm)
    have hBfin : Finite B := Module.Finite.finite_basis bB
    let _ : Fintype B := Fintype.ofFinite B
    have hcard : Fintype.card B = Fintype.card (Weight2Idx h) := by
      have h1 := Module.finrank_eq_card_basis bB
      rw [Module.finrank_fintype_fun_eq_card] at h1
      exact h1.symm
    let eB : Weight2Idx h ≃ B := Fintype.equivOfCardEq hcard.symm
    have hpick : ∀ q : Weight2Idx h, ∃ j : Fin d0, (M z).col j = (eB q).1 := fun q => hBS (eB q).2
    choose col hcol using hpick
    refine ⟨col, ?_⟩
    have hli_col : LinearIndependent ℂ ((M z).submatrix id col).col := by
      have hcol_eq : ((M z).submatrix id col).col = fun q => bB (eB q) := by
        funext q r
        have := congrFun (hcol q) r
        simpa [Matrix.col_apply, bB] using this
      rw [hcol_eq]
      exact bB.linearIndependent.comp eB eB.injective
    have hu : IsUnit ((M z).submatrix id col) :=
      (Matrix.linearIndependent_col_iff_isUnit (A := (M z).submatrix id col)).mp hli_col
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨colx, hdetx⟩ := hfind_cols x hx
  obtain ⟨coly, hdety⟩ := hfind_cols y hy
  -- Polynomial determinants along the complex line `L(t) = (1 - t) • x + t • y`!
  let Mline (col : Weight2Idx h → Fin d0) : Matrix (Weight2Idx h) (Weight2Idx h) (Polynomial ℂ) :=
    Matrix.of fun q r =>
      Polynomial.C ((M x) q (col r)) * (1 - Polynomial.X) +
      Polynomial.C ((M y) q (col r)) * Polynomial.X
  let Px : Polynomial ℂ := (Mline colx).det
  let Py : Polynomial ℂ := (Mline coly).det
  have hM_comb (t : ℂ) (q : Weight2Idx h) (j : Fin d0) :
      M ((1 - t) • x + t • y) q j = (1 - t) * M x q j + t * M y q j := by
    simp only [M, Matrix.of_apply, ad01, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_add, SetLike.val_smul, sl8InfAct_add_right, sl8InfAct_smul_right,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hP_eval (col : Weight2Idx h → Fin d0) (t : ℂ) :
      (Mline col).det.eval t = ((M ((1 - t) • x + t • y)).submatrix id col).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext q r
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, Mline,
      Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Matrix.submatrix_apply, id_eq,
      hM_comb]
    ring
  have hPx0 : Px.eval 0 ≠ 0 := by
    rw [hP_eval colx 0]; simpa using hdetx
  have hPy1 : Py.eval 1 ≠ 0 := by
    rw [hP_eval coly 1]; simpa using hdety
  have hPx_ne : Px ≠ 0 := fun hz => hPx0 (by rw [hz, Polynomial.eval_zero])
  -- Common zero set `B ⊆ Px.roots.toFinset` omits `0` and `1`!
  let B : Finset ℂ := Px.roots.toFinset.filter fun z => Py.eval z = 0
  have hB_not0 : (0 : ℂ) ∉ B := by
    intro h0
    have hr := (Polynomial.mem_roots hPx_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h0).1)
    exact hPx0 hr
  have hB_not1 : (1 : ℂ) ∉ B := by
    intro h1
    exact hPy1 (Finset.mem_filter.mp h1).2
  -- Explicit real apex height `r > 0` avoiding every point of `B` on the two-segment broken line!
  let r : ℝ := 1 + ∑ b ∈ B, (|b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|))
  have hr_pos : 0 < r := by
    have hnn : 0 ≤ ∑ b ∈ B, (|b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|)) :=
      Finset.sum_nonneg fun b _ => add_nonneg
        (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
        (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
    linarith
  let apex : ℂ := ⟨1 / 2, r⟩
  let c : ℝ → ℂ := fun t =>
    if t ≤ (1 / 2 : ℝ) then ((2 * t : ℝ) : ℂ) * apex
    else ((2 - 2 * t : ℝ) : ℂ) * apex + ((2 * t - 1 : ℝ) : ℂ) * 1
  have hc_cont : Continuous c := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        continuous_const).add ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).mul continuous_const)
    · intro t ht
      rw [ht]; norm_num
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 1 := by
    simp [c]; norm_num
  have hc_avoids : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∉ B := by
    intro t ht hmem
    have hle_b : |((c t).im)| / (2 * |((c t).re)|) + |((c t).im)| / (2 * |1 - ((c t).re)|) < r := by
      have hterm : |((c t).im)| / (2 * |((c t).re)|) + |((c t).im)| / (2 * |1 - ((c t).re)|) ≤
          ∑ b ∈ B, (|b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|)) :=
        Finset.single_le_sum (f := fun b : ℂ => |b.im| / (2 * |b.re|) + |b.im| / (2 * |1 - b.re|))
          (fun b _ => add_nonneg
            (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
            (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))) hmem
      linarith
    by_cases hhalf : t ≤ (1 / 2 : ℝ)
    · have hct : c t = ((2 * t : ℝ) : ℂ) * apex := by simp only [c, hhalf, ite_true]
      have ht_pos : 0 < t := by
        rcases lt_or_eq_of_le ht.1 with hlt | heq
        · exact hlt
        · rw [← heq, hc0] at hmem; exact (hB_not0 hmem).elim
      have hre : (c t).re = t := by
        rw [hct]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, apex]; ring
      have him : (c t).im = 2 * t * r := by
        rw [hct]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, apex]; ring
      have hratio : |(c t).im| / (2 * |(c t).re|) = r := by
        rw [hre, him, abs_of_pos ht_pos, abs_of_pos (mul_pos (mul_pos (by norm_num) ht_pos) hr_pos)]
        field_simp [ht_pos.ne']
      have hnn2 : 0 ≤ |(c t).im| / (2 * |1 - (c t).re|) :=
        div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      linarith
    · have hct : c t = ((2 - 2 * t : ℝ) : ℂ) * apex + ((2 * t - 1 : ℝ) : ℂ) * 1 := by
        simp only [c, hhalf, ite_false]
      have ht_lt : t < 1 := by
        rcases lt_or_eq_of_le ht.2 with hlt | heq
        · exact hlt
        · rw [heq, hc1] at hmem; exact (hB_not1 hmem).elim
      have hre : (c t).re = t := by
        rw [hct]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, apex]; ring
      have him : (c t).im = 2 * (1 - t) * r := by
        rw [hct]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, apex]; ring
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
      have hratio : |(c t).im| / (2 * |1 - (c t).re|) = r := by
        rw [hre, him, abs_of_pos h1mt, abs_of_pos (mul_pos (mul_pos (by norm_num) h1mt) hr_pos)]
        field_simp [h1mt.ne']
      have hnn1 : 0 ≤ |(c t).im| / (2 * |(c t).re|) :=
        div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      linarith
  let γ : ℝ → Weight2Idx h → ℂ :=
    fun t => coordWeight2 h ((1 - c t) • x + c t • y)
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun q => ?_
    have hq : (fun t => γ t q) = fun t => (1 - c t) * x.1 q.1 + c t * y.1 q.1 := by
      funext t; simp [γ, coordWeight2]
    rw [hq]
    exact ((continuous_const.sub hc_cont).mul continuous_const).add (hc_cont.mul continuous_const)
  refine ⟨γ, hγ_cont, ?_, ?_, ?_⟩
  · simp [γ, hc0]
  · simp [γ, hc1]
  · intro t ht
    have hnotB := hc_avoids t ht
    have hnz : Px.eval (c t) ≠ 0 ∨ Py.eval (c t) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnotB
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPx_ne).mpr hall.1),
        hall.2⟩
    have hsurj_of_det (col : Weight2Idx h → Fin d0)
        (hdet : ((M ((1 - c t) • x + c t • y)).submatrix id col).det ≠ 0) :
        Function.Surjective (ad01 h hh ((1 - c t) • x + c t • y)) := by
      intro w
      let A := (M ((1 - c t) • x + c t • y)).submatrix id col
      have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      let u : Weight2Idx h → ℂ := A⁻¹ *ᵥ coordWeight2 h w
      let X : g0Weight h 0 := ∑ r : Weight2Idx h, u r • b0 (col r)
      refine ⟨X, ?_⟩
      rw [← embed_coordWeight2 h (ad01 h hh _ X), ← embed_coordWeight2 h w]
      congr 1; funext q
      have h1 : coordWeight2 h (ad01 h hh ((1 - c t) • x + c t • y) X) q = (A *ᵥ u) q := by
        simp only [X, map_sum, map_smul, coordWeight2, Submodule.coe_sum, SetLike.val_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, A,
          Matrix.submatrix_apply, id_eq, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [h1]
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
    rw [show embedWeight2 h (γ t) = (1 - c t) • x + c t • y from embed_coordWeight2 h _]
    rcases hnz with h1 | h2
    · rw [hP_eval colx (c t)] at h1; exact hsurj_of_det colx h1
    · rw [hP_eval coly (c t)] at h2; exact hsurj_of_det coly h2

/-- **Euclidean Open-Orbit Uniqueness (`graded_open_orbit_unique`)**:
For any rational Cartan vector `h` (`∑ a, h a = 0`), the surjective locus
`U_h = {α ∈ g1Weight h 2 | ad(α) : g0Weight h 0 → g1Weight h 2 is surjective}`
is a **single `Z_{SL_8}(h)`-orbit**! -/
theorem graded_open_orbit_unique (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0)
    (α β : Z412Alpha) (hα : α ∈ g1Weight h 2) (hβ : β ∈ g1Weight h 2)
    (hsurjα : Function.Surjective (ad01 h hh ⟨α, hα⟩))
    (hsurjβ : Function.Surjective (ad01 h hh ⟨β, hβ⟩)) :
    ∃ g : Mat8 ℂ, g.det = 1 ∧ g * diagC h = diagC h * g ∧ sl8Wedge4Action g α = β := by
  -- Helper: `zSL8 h` is a subgroup (closed under `1`, `*`, `⁻¹`) and `sl8Wedge4Action` is a group action!
  have hzSL8_mul {g1 g2 : Mat8 ℂ} (h1 : g1 ∈ zSL8 h) (h2 : g2 ∈ zSL8 h) :
      g1 * g2 ∈ zSL8 h := by
    refine ⟨by rw [Matrix.det_mul, h1.1, h2.1, mul_one], ?_⟩
    calc
      g1 * g2 * diagC h = g1 * (g2 * diagC h) := Matrix.mul_assoc _ _ _
      _ = g1 * (diagC h * g2) := by rw [h2.2]
      _ = (g1 * diagC h) * g2 := (Matrix.mul_assoc _ _ _).symm
      _ = (diagC h * g1) * g2 := by rw [h1.2]
      _ = diagC h * (g1 * g2) := Matrix.mul_assoc _ _ _
  have hzSL8_inv {g : Mat8 ℂ} (hg : g ∈ zSL8 h) : g⁻¹ ∈ zSL8 h := by
    have hu : IsUnit g.det := hg.1 ▸ isUnit_one
    refine ⟨by rw [Matrix.det_nonsing_inv, hg.1, Ring.inverse_one], ?_⟩
    calc
      g⁻¹ * diagC h = g⁻¹ * (diagC h * (g * g⁻¹)) := by rw [Matrix.mul_nonsing_inv g hu, Matrix.mul_one]
      _ = g⁻¹ * ((diagC h * g) * g⁻¹) := by simp only [Matrix.mul_assoc]
      _ = g⁻¹ * ((g * diagC h) * g⁻¹) := by rw [hg.2]
      _ = (g⁻¹ * g) * (diagC h * g⁻¹) := by simp only [Matrix.mul_assoc]
      _ = diagC h * g⁻¹ := by rw [Matrix.nonsing_inv_mul g hu, Matrix.one_mul]
  have hact_mul {g1 g2 : Mat8 ℂ} (h1 : g1.det = 1) (h2 : g2.det = 1) (x : Z412Alpha) :
      sl8Wedge4Action (g1 * g2) x = sl8Wedge4Action g1 (sl8Wedge4Action g2 x) := by
    apply phi1_injective
    have hg12 : (g1 * g2).det = 1 := by rw [Matrix.det_mul, h1, h2, mul_one]
    have hge_mul (A B : Mat8 ℂ) (hA : A.det = 1) (hB : B.det = 1) :
        groupEmb56 (A * B) = groupEmb56 A * groupEmb56 B := by
      simp only [groupEmb56, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        wedge2_mul, Matrix.mul_inv_rev, ← transpose_mul]
    rw [← groupEmb56_conj_phi1 (g1 * g2) hg12 x, ← groupEmb56_conj_phi1 g1 h1,
      ← groupEmb56_conj_phi1 g2 h2 x, hge_mul g1 g2 h1 h2, Matrix.mul_inv_rev,
      hge_mul g2⁻¹ g1⁻¹ (by rw [Matrix.det_nonsing_inv, h2, Ring.inverse_one])
        (by rw [Matrix.det_nonsing_inv, h1, Ring.inverse_one])]
    simp only [Matrix.mul_assoc]
  -- Orbit of `z : Weight2Idx h → ℂ` in `Weight2Idx h → ℂ`
  let orbit (z : Weight2Idx h → ℂ) : Set (Weight2Idx h → ℂ) :=
    {w | ∃ g ∈ zSL8 h, sl8Wedge4Action g (embedWeight2 h z).1 = (embedWeight2 h w).1}
  have horb_self (z : Weight2Idx h → ℂ) : z ∈ orbit z :=
    ⟨1, ⟨Matrix.det_one, by simp⟩, sl8Wedge4Action_one _⟩
  have horb_symm {z1 z2 : Weight2Idx h → ℂ} (h12 : z2 ∈ orbit z1) : z1 ∈ orbit z2 := by
    obtain ⟨g, hg, hact⟩ := h12
    refine ⟨g⁻¹, hzSL8_inv hg, ?_⟩
    rw [← hact, ← hact_mul (hzSL8_inv hg).1 hg.1,
      Matrix.nonsing_inv_mul g (hg.1 ▸ isUnit_one), sl8Wedge4Action_one]
  have horb_trans {z1 z2 z3 : Weight2Idx h → ℂ} (h12 : z2 ∈ orbit z1) (h23 : z3 ∈ orbit z2) :
      z3 ∈ orbit z1 := by
    obtain ⟨g1, hg1, hact1⟩ := h12
    obtain ⟨g2, hg2, hact2⟩ := h23
    exact ⟨g2 * g1, hzSL8_mul hg2 hg1, by rw [hact_mul hg2.1 hg1.1, hact1, hact2]⟩
  -- Every orbit of a surjective point is open!
  have horb_isOpen (z : Weight2Idx h → ℂ)
      (hz : Function.Surjective (ad01 h hh (embedWeight2 h z))) :
      IsOpen (orbit z) := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨g, hg, hact⟩ := hw
    -- Surjectivity transfers along `g ∈ zSL8 h`!
    have hw_surj : Function.Surjective (ad01 h hh (embedWeight2 h w)) := by
      intro u
      have hu' : sl8Wedge4Action g⁻¹ u.1 ∈ g1Weight h 2 :=
        sl8Wedge4Action_mem_g1Weight hh (hzSL8_inv hg) u.2
      obtain ⟨X, hX⟩ := hz ⟨sl8Wedge4Action g⁻¹ u.1, hu'⟩
      have hXg : g * X.1 * g⁻¹ ∈ g0Weight h 0 := by
        rw [mem_g0Weight_iff_bracket]
        have hXbr := ((mem_g0Weight_iff_bracket h 0 X.1).mp X.2).2
        rw [Int.cast_zero, zero_smul, sub_eq_zero] at hXbr
        refine ⟨?_, ?_⟩
        · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul g (hg.1 ▸ isUnit_one),
            Matrix.one_mul, X.2.1]
        · rw [Int.cast_zero, zero_smul, sub_eq_zero]
          calc
            diagC h * (g * X.1 * g⁻¹) = (diagC h * g) * X.1 * g⁻¹ := by simp only [Matrix.mul_assoc]
            _ = (g * diagC h) * X.1 * g⁻¹ := by rw [hg.2]
            _ = g * (diagC h * X.1) * g⁻¹ := by simp only [Matrix.mul_assoc]
            _ = g * (X.1 * diagC h) * g⁻¹ := by rw [hXbr]
            _ = g * X.1 * (diagC h * g⁻¹) := by simp only [Matrix.mul_assoc]
            _ = g * X.1 * (g⁻¹ * diagC h) := by rw [(hzSL8_inv hg).2]
            _ = g * X.1 * g⁻¹ * diagC h := by simp only [Matrix.mul_assoc]
      refine ⟨⟨g * X.1 * g⁻¹, hXg⟩, ?_⟩
      apply Subtype.ext; apply phi1_injective
      change phi1 (sl8InfAct (g * X.1 * g⁻¹) (embedWeight2 h w).1) = phi1 u.1
      rw [← bracket_phi0_phi1 _ hXg.1, ← hact, ← groupEmb56_conj_phi0 g hg.1 X.1,
        ← groupEmb56_conj_phi1 g hg.1]
      have hG2 := groupEmb56_inv_mul g hg.1
      have hbr_conj : (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹) *
            (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) -
          (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) *
            (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹) =
          groupEmb56 g * (phi0 X.1 * phi1 (embedWeight2 h z).1 -
            phi1 (embedWeight2 h z).1 * phi0 X.1) * groupEmb56 g⁻¹ := by
        have h1 : groupEmb56 g⁻¹ * groupEmb56 g = 1 := hG2
        calc
          (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹) *
              (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) -
          (groupEmb56 g * phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹) *
              (groupEmb56 g * phi0 X.1 * groupEmb56 g⁻¹)
            = groupEmb56 g * phi0 X.1 * (groupEmb56 g⁻¹ * groupEmb56 g) *
                phi1 (embedWeight2 h z).1 * groupEmb56 g⁻¹ -
              groupEmb56 g * phi1 (embedWeight2 h z).1 * (groupEmb56 g⁻¹ * groupEmb56 g) *
                phi0 X.1 * groupEmb56 g⁻¹ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hbr_conj, bracket_phi0_phi1 X.1 X.2.1, groupEmb56_conj_phi1 g hg.1]
      have hX_val : sl8InfAct X.1 (embedWeight2 h z).1 = sl8Wedge4Action g⁻¹ u.1 :=
        congrArg Subtype.val hX
      rw [hX_val, ← hact_mul hg.1 (hzSL8_inv hg).1,
        Matrix.mul_nonsing_inv g (hg.1 ▸ isUnit_one), sl8Wedge4Action_one]
    have hnhds := orbit_mem_nhds_of_surj h hh (embedWeight2 h w) hw_surj
    rw [coord_embedWeight2] at hnhds
    exact Filter.mem_of_superset hnhds fun v hv => horb_trans ⟨g, hg, hact⟩ hv
  -- Join `coordWeight2 h ⟨α, hα⟩` to `coordWeight2 h ⟨β, hβ⟩` by a path `γ` in `U_h`!
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_surj⟩ :=
    exists_path_in_surj_locus h hh ⟨α, hα⟩ ⟨β, hβ⟩ hsurjα hsurjβ
  let zα := coordWeight2 h ⟨α, hα⟩
  let zβ := coordWeight2 h ⟨β, hβ⟩
  let U1 : Set ℝ := γ ⁻¹' orbit zα
  let U2 : Set ℝ := γ ⁻¹' (⋃ z ∈ {z : Weight2Idx h → ℂ |
    Function.Surjective (ad01 h hh (embedWeight2 h z)) ∧ z ∉ orbit zα}, orbit z)
  have hU1_open : IsOpen U1 :=
    (horb_isOpen zα (by rw [embed_coordWeight2]; exact hsurjα)).preimage hγ_cont
  have hU2_open : IsOpen U2 := by
    unfold U2
    apply IsOpen.preimage hγ_cont
    apply isOpen_biUnion
    exact fun z hz => horb_isOpen z hz.1
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U1 ∪ U2 := by
    intro t ht
    by_cases hmem : γ t ∈ orbit zα
    · exact Or.inl hmem
    · refine Or.inr ?_
      exact Set.mem_iUnion₂.mpr ⟨γ t, ⟨hγ_surj t ht, hmem⟩, horb_self (γ t)⟩
  have hdisj : Set.Icc (0 : ℝ) 1 ∩ (U1 ∩ U2) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    obtain ⟨z, ⟨_, hz_not⟩, htz⟩ := Set.mem_iUnion₂.mp h2
    exact hz_not (horb_trans h1 (horb_symm htz))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U1 := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change γ 0 ∈ orbit zα
    rw [hγ0]; exact horb_self zα
  have hnot_inter : ¬(Set.Icc (0 : ℝ) 1 ∩ U2).Nonempty := by
    intro hne2
    have hpre : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
    have hne := hpre U1 U2 hU1_open hU2_open hIcc_sub ⟨0, h0_mem⟩ hne2
    obtain ⟨t, ht⟩ := hne
    have : t ∈ Set.Icc (0 : ℝ) 1 ∩ (U1 ∩ U2) := ⟨ht.1, ht.2⟩
    rw [hdisj] at this
    exact this
  have h1_mem : (1 : ℝ) ∈ U1 := by
    rcases hIcc_sub ⟨zero_le_one, le_rfl⟩ with h1 | h2
    · exact h1
    · exact (hnot_inter ⟨1, ⟨⟨zero_le_one, le_rfl⟩, h2⟩⟩).elim
  have hβ_orb : zβ ∈ orbit zα := by
    change coordWeight2 h ⟨β, hβ⟩ ∈ orbit zα
    rw [← hγ1]; exact h1_mem
  obtain ⟨g, hg, hact⟩ := hβ_orb
  rw [embed_coordWeight2, embed_coordWeight2] at hact
  exact ⟨g, hg.1, hg.2, hact⟩

end

end W4_CoupledCluster.CCZ412GradedJM
