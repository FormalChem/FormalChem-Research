module

public import FormalChemResearch.CoupledCluster.Exterior.Nilpotence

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


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
