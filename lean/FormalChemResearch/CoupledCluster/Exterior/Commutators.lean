module

public import FormalChemResearch.CoupledCluster.Exterior.Diagonal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dual.Lemmas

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
/-! ## Section 0: Abstract 56×56 Matrix Commutator Identities (O(1) without unfolding `phi0`/`phi1`) -/

theorem mat_comm_add (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B + C) - (B + C) * A = (A * B - B * A) + (A * C - C * A) := by
  noncomm_ring

theorem mat_comm_add_swap (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B + C) - (B + C) * A = (A * C - C * A) - (B * A - A * B) := by
  noncomm_ring

theorem mat_jacobi (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B * C - C * B) - (B * C - C * B) * A =
      ((A * B - B * A) * C - C * (A * B - B * A)) +
      (B * (A * C - C * A) - (A * C - C * A) * B) := by
  noncomm_ring

theorem mat_jacobi_sub (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
    A * (B * C - C * B) - (B * C - C * B) * A -
      (B * (A * C - C * A) - (A * C - C * A) * B) =
      (A * B - B * A) * C - C * (A * B - B * A) := by
  noncomm_ring

theorem mat_double_comm_smul_sub (c : ℂ) (E A B : Matrix (Fin 56) (Fin 56) ℂ) :
    E * (E * (c • (A - B)) - (c • (A - B)) * E) - (E * (c • (A - B)) - (c • (A - B)) * E) * E =
      c • ((E * (E * A - A * E) - (E * A - A * E) * E) -
           (E * (E * B - B * E) - (E * B - B * E) * E)) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  refine congrArg (c • ·) ?_; noncomm_ring

theorem mat_neg_comm (A B : Matrix (Fin 56) (Fin 56) ℂ) :
    -(A * B - B * A) = B * A - A * B := by
  abel

theorem mat_add_sub_comm (A B C D : Matrix (Fin 56) (Fin 56) ℂ) :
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


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
