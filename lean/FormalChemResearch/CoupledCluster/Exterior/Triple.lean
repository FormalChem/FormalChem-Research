module

public import FormalChemResearch.CoupledCluster.Exterior.Adjoint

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
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv_mem
    have hv56_ne : incl28 v ≠ 0 := fun h => hv_ne (by rw [← hproj_incl v, h, map_zero])
    have hv56_eig : h_mat.mulVecLin (incl28 v) = μ • incl28 v := by
      change h_mat *ᵥ incl28 v = μ • incl28 v
      rw [hincl_hmat, hv_mem, map_smul]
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
          apply congrArg phi0; ext i j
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
          apply congrArg phi1; funext r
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
          simp only [Int.cast_add, Int.cast_ofNat, add_comm]⟩⟩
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
          simp only [Int.cast_add, Int.cast_ofNat]⟩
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
          simp only [Int.cast_add, Int.cast_ofNat, add_comm]⟩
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


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
