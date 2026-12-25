module

public import FormalChemResearch.CoupledCluster.Exterior.Triple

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
    dsimp [e7RootVec]
    rw [bracket_phi0_phi1 (diagC u) (diagC_trace u hu), ← phi1_smul]
    apply congrArg phi1; funext s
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
(Used directly by `Nullcone.Filter` to eliminate the 142 ungraded trace-orthogonality obstructions.) -/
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
theorem hasStrictFDerivAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
theorem hasStrictFDerivAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
