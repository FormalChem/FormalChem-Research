import Conjectures.CoupledCluster.CCN2ContinuousBranchCharts
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open CCN2Integrals
open CCN2RHFBranch (hEnv gEnv)
open CCBeH2Integrals.Packed (TM)

noncomputable section

def edge (i : Fin 21) : ℝ := (1900 + 30 * (i.val:ℝ))/1000

def patch (i : Patch) : Set ℝ :=
  Set.Ioo (edge i.castSucc - 1/2000) (edge i.succ + 1/2000)

def table (s : Fin 2) := Fin.append (hEnv s) (gEnv s)

theorem table_eq : ∀ s j, (table s j).coeff = List.ofFn (coeff s j) := by decide +kernel

theorem patch_subset (i : Patch) {R : ℝ} (h : R ∈ patch i) : R ∈ subInterval (side i) := by
  simp only [patch, Set.mem_Ioo, edge, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one] at h
  by_cases e : i.val < 10
  · have hi : (i.val:ℝ) ≤ 9 := by exact_mod_cast (show i.val ≤ 9 by omega)
    rw [side, ite_eq_left e]
    change _ ≤ R ∧ R ≤ _
    norm_num [subInterval]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · have hi : (10:ℝ) ≤ i.val := by exact_mod_cast (show 10 ≤ i.val by omega)
    have hj : (i.val:ℝ) ≤ 19 := by exact_mod_cast (show i.val ≤ 19 by omega)
    rw [side, ite_eq_right e]
    change _ ≤ R ∧ R ≤ _
    norm_num [subInterval]
    constructor <;> linarith

private theorem coord_local (i : Patch) {R : ℝ} (h : R ∈ patch i) :
    |coordSub (side i) R - (mid i:ℝ)/308| ≤ 31/308 := by
  simp only [patch, Set.mem_Ioo, edge, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one] at h
  by_cases e : i.val < 10 <;>
    norm_num [side, e, mid, coordSub, subCenterQ, subHalfQ, abs_le] <;> constructor <;> linarith

private theorem power_bound (i : Patch) {R : ℝ} (h : R ∈ patch i) (l : ℕ) :
    |coordSub (side i) R ^ l - ((mid i:ℝ)/308)^l| ≤ 31/308*l := by
  have hm : |(mid i:ℝ)/308| ≤ 1 := by
    have hb : ∀ a : Patch, |mid a| ≤ 308 := by decide +kernel
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 308), div_le_one (by norm_num)]
    exact_mod_cast hb i
  have hq := coordSub_bound (subInterval_subset _ (patch_subset i h))
  apply (abs_pow_sub_pow_le ..).trans
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀
    ((abs_nonneg _).trans (le_max_left _ _)) (max_le hq hm))).trans
  exact mul_le_mul_of_nonneg_right (coord_local i h) (by positivity)

private theorem poly_sum {n} (x : ℝ) (a : Fin n → ℤ) :
    TM.value x (List.ofFn a) = ∑ k, (a k:ℝ) * x^k.val := by
  induction n with
  | zero => simp [TM.value]
  | succ n ih =>
    rw [List.ofFn_succ, TM.value, ih, Fin.sum_univ_succ]
    simp [Finset.mul_sum, pow_succ, mul_comm, mul_assoc]

private theorem moments (i : Patch) {R : ℝ} (h : R ∈ patch i) :
    ∃ z : Fin 8 → ℝ, (∀ k, |z k| ≤ 1) ∧ ∀ k,
    coordSub (side i) R ^ k.val = ((mid i:ℝ)/308)^k.val + 31/308 * k.val * z k := by
  have hv (k : Fin 8) : ∃ y : ℝ, |y| ≤ 1 ∧ coordSub (side i) R ^ k.val =
      ((mid i:ℝ)/308)^k.val + 31/308 * k.val * y := by
    by_cases e : k.val = 0
    · exact ⟨0, by norm_num, by simp [e]⟩
    have hp : 0 < (31/308:ℝ)*k.val := by positivity
    refine ⟨(coordSub (side i) R ^ k.val - ((mid i:ℝ)/308)^k.val) / (31/308*k.val), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hp, div_le_one hp]; exact power_bound i h _
    · rw [mul_div_cancel₀ _ hp.ne']; ring
  choose z hz he using hv
  exact ⟨z,hz,he⟩

private theorem lift_power (i : Patch) (k : Fin 8) (y : ℝ) :
    ((2:ℝ)^72 * 10^12 * 308^7) * (((mid i:ℝ)/308)^k.val + 31/308 * k.val * y) / 2^72 =
      10^12 * (mid i:ℝ)^k.val * 308^(7-k.val) + (10^12 * 308^6 * k.val * 31)*y := by
  fin_cases k <;> norm_num <;> ring

theorem model_holds (i : Patch) {R : ℝ} (h : R ∈ patch i) (x : Idx → ℝ)
    (hx : ∀ j, |x j - evalSub (side i) (table (side i) j) R| ≤ 1/200000000) :
    (model i).Holds x := by
  obtain ⟨z,hz,he⟩ := moments i h
  refine ⟨z,hz,fun j => ?_⟩
  have eq : (D:ℝ) * evalSub (side i) (table (side i) j) R =
      ((model i).v j:ℝ) + ∑ k, ((model i).a j k:ℝ) * z k := by
    have hzsum {n} (f : Fin n → ℤ) : sumZ f = ∑ k, f k := by
      induction n with
      | zero => simp [sumZ]
      | succ n ih =>
        rw [Fin.sum_univ_succ, ← ih]
        exact Fin.foldr_succ ..
    rw [evalSub, table_eq, poly_sum]
    simp only [model, hzsum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, D, CCBeH2Integrals.Packed.D, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_div_assoc, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he k]
    linear_combination (coeff (side i) j k:ℝ) * lift_power i k (z k)
  rw [sub_sub, ← eq, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (D:ℝ))).trans (by norm_num [model,D])

end

end W4_CoupledCluster.CCN2ContinuousBranch
