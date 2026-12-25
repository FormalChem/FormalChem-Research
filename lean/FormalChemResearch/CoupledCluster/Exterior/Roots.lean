module

public import FormalChemResearch.CoupledCluster.Exterior.Closure

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
theorem bracket_phi1_phi1 (α β : Z412Alpha) :
    phi1 α * phi1 β - phi1 β * phi1 α = phi0 (bracket11 α β) := by
  simp only [phi0, phi1, block56_mul, block56_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, sub_zero]
  refine congrArg₂ (fun A D => block56 A 0 0 D) ?_ ?_
  · exact (dWedge2_bracket11 α β).symm
  · rw [dWedge2_bracket11 α β, transpose_sub, transpose_mul, transpose_mul,
      wedge_symm, wedge_symm]
    have hcs (x : Z412Alpha) : (contractMatrix48 x)ᵀ = contractMatrix48 x := wedge_symm (dual4 x)
    rw [hcs, hcs, neg_sub]

/-- The 133-dimensional Z/2-graded Lie subalgebra `e_7 ⊂ M_56(C)`. -/
def e7Subspace : Submodule ℂ (Matrix (Fin 56) (Fin 56) ℂ) where
  carrier := {M | ∃ (X : Mat8 ℂ) (α : Z412Alpha), X.trace = 0 ∧ M = phi0 X + phi1 α}
  zero_mem' := ⟨0, 0, Matrix.trace_zero _ _, by simp [phi0_zero, phi1_zero]⟩
  add_mem' := by
    rintro _ _ ⟨X, α, hX, rfl⟩ ⟨Y, β, hY, rfl⟩
    exact ⟨X + Y, α + β, by simp [Matrix.trace_add, hX, hY], by
      rw [phi0_add, phi1_add, add_add_add_comm]⟩
  smul_mem' := by
    rintro c _ ⟨X, α, hX, rfl⟩
    exact ⟨c • X, c • α, by simp [Matrix.trace_smul, hX], by rw [phi0_smul, phi1_smul, smul_add]⟩

theorem phi0_mem_e7 (X : Mat8 ℂ) (hX : X.trace = 0) : phi0 X ∈ e7Subspace :=
  ⟨X, 0, hX, by simp [phi1_zero]⟩

theorem phi1_mem_e7 (α : Z412Alpha) : phi1 α ∈ e7Subspace :=
  ⟨0, α, Matrix.trace_zero _ _, by simp [phi0_zero]⟩

theorem e7_bracket_mem {U V : Matrix (Fin 56) (Fin 56) ℂ}
    (hU : U ∈ e7Subspace) (hV : V ∈ e7Subspace) :
    U * V - V * U ∈ e7Subspace := by
  rcases hU with ⟨X, α, hX, rfl⟩
  rcases hV with ⟨Y, β, hY, rfl⟩
  have h : (phi0 X + phi1 α) * (phi0 Y + phi1 β) - (phi0 Y + phi1 β) * (phi0 X + phi1 α) =
      (phi0 X * phi0 Y - phi0 Y * phi0 X) +
      (phi0 X * phi1 β - phi1 β * phi0 X) -
      (phi0 Y * phi1 α - phi1 α * phi0 Y) +
      (phi1 α * phi1 β - phi1 β * phi1 α) := by
    generalize phi0 X = A; generalize phi1 α = B; generalize phi0 Y = C; generalize phi1 β = D
    noncomm_ring
  rw [h, bracket_phi0_phi0, bracket_phi0_phi1 X hX, bracket_phi0_phi1 Y hY, bracket_phi1_phi1]
  exact e7Subspace.add_mem
    (e7Subspace.sub_mem
      (e7Subspace.add_mem
        (phi0_mem_e7 _ (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]))
        (phi1_mem_e7 _))
      (phi1_mem_e7 _))
    (phi0_mem_e7 _ (bracket11_trace α β))

theorem e7_theta_mem {U : Matrix (Fin 56) (Fin 56) ℂ} (hU : U ∈ e7Subspace) :
    theta U ∈ e7Subspace := by
  rcases hU with ⟨X, α, hX, rfl⟩
  have hth_add (A B : Matrix (Fin 56) (Fin 56) ℂ) : theta (A + B) = theta A + theta B := by
    simp [theta, Matrix.mul_add, Matrix.add_mul]
  have h : theta (phi0 X + phi1 α) = phi0 X + phi1 (-α) := by
    rw [hth_add, theta_phi0, theta_phi1, show -α = (-1 : ℂ) • α from (neg_one_smul ℂ α).symm,
      phi1_smul, neg_one_smul]
  rw [h]
  exact ⟨X, -α, hX, rfl⟩

/-- Nondegeneracy of the 56×56 trace pairing `tr(U * V)` on `e_7`. -/
theorem e7_trace_nondegenerate {U : Matrix (Fin 56) (Fin 56) ℂ} (hU : U ∈ e7Subspace)
    (horth : ∀ V ∈ e7Subspace, Matrix.trace (U * V) = 0) : U = 0 := by
  rcases hU with ⟨X, α, hX, rfl⟩
  have hX0 : X = 0 := by
    ext a b
    have h1 := horth (phi0 (tracelessSingle b a)) (phi0_mem_e7 _ (tracelessSingle_trace b a))
    rw [Matrix.add_mul, Matrix.trace_add, trace_phi0_phi0 X _ hX (tracelessSingle_trace b a),
      trace_phi1_phi0, add_zero] at h1
    have htr : Matrix.trace (X * tracelessSingle b a) = X a b := by
      unfold tracelessSingle
      by_cases hab : b = a
      · subst hab
        rw [ite_eq_left rfl, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, hX, smul_zero, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
      · rw [ite_eq_right hab, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
    rw [htr] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hα0 : α = 0 := by
    funext q
    have h1 := horth (phi1 (Pi.single q.rev 1)) (phi1_mem_e7 _)
    rw [Matrix.add_mul, Matrix.trace_add, trace_phi0_phi1, zero_add, trace_phi1_phi1] at h1
    have hsum : (∑ r : Fin 70, epsilon ℂ r * α r * (Pi.single q.rev (1 : ℂ) : Z412Alpha) r.rev) =
        epsilon ℂ q * α q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq
        have hrev : r.rev ≠ q.rev := fun h => hrq (Fin.rev_involutive.injective h)
        simp [hrev]
      · simp
    rw [hsum] at h1
    have heps : epsilon ℂ q ≠ 0 := by unfold epsilon; split <;> norm_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_left heps
  rw [hX0, hα0, phi0_zero, phi1_zero, add_zero]

theorem phi0_injective_of_traceless {X Y : Mat8 ℂ} (hX : X.trace = 0) (hY : Y.trace = 0)
    (h : phi0 X = phi0 Y) : X = Y := by
  have h0 : phi0 (X - Y) = 0 := by rw [phi0_sub, h, sub_self]
  have htr : (X - Y).trace = 0 := by rw [Matrix.trace_sub, hX, hY, sub_self]
  have hsub : X - Y = 0 := by
    ext a b
    have h1 : Matrix.trace (phi0 (X - Y) * phi0 (tracelessSingle b a)) = 0 := by
      rw [h0, Matrix.zero_mul, Matrix.trace_zero]
    rw [trace_phi0_phi0 _ _ htr (tracelessSingle_trace b a)] at h1
    have htr2 : Matrix.trace ((X - Y) * tracelessSingle b a) = (X - Y) a b := by
      unfold tracelessSingle
      by_cases hab : b = a
      · subst hab
        rw [ite_eq_left rfl, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, htr, smul_zero, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
      · rw [ite_eq_right hab, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
    rw [htr2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  exact sub_eq_zero.mp hsub

theorem phi1_injective : Function.Injective phi1 := by
  intro α β h
  have h1 := (block56_inj h).2.2.1
  exact wedge_injective ℂ h1

theorem phi0_add_phi1_eq_zero {X : Mat8 ℂ} {α : Z412Alpha} (hX : X.trace = 0)
    (h : phi0 X + phi1 α = 0) : X = 0 ∧ α = 0 := by
  have hb : block56 (dWedge2 X) (contractMatrix48 α) (wedgeMatrix48 α) (-(dWedge2 X)ᵀ) =
      block56 0 0 0 0 := by
    simpa [phi0, phi1, block56_add, block56_zero] using h
  obtain ⟨_, _, h3, _⟩ := block56_inj hb
  have hα : α = 0 := wedge_injective ℂ (by simpa [wedgeMatrix48_zero] using h3)
  rw [hα, phi1_zero, add_zero] at h
  exact ⟨phi0_injective_of_traceless hX (Matrix.trace_zero _ _) (h.trans phi0_zero.symm), hα⟩

/-- Conjugation by `SL_8(C)` inside `GL_56(C)`. -/
def groupEmb56 (g : Mat8 ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 (wedge2 g) 0 0 (wedge2 g⁻¹)ᵀ

theorem groupEmb56_mul_inv (g : Mat8 ℂ) (hg : g.det = 1) :
    groupEmb56 g * groupEmb56 g⁻¹ = 1 := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hw1 : wedge2 g * wedge2 g⁻¹ = 1 := by
    rw [← wedge2_mul, Matrix.mul_nonsing_inv g hu, wedge2_one]
  have hinv_inv : (g⁻¹)⁻¹ = g := Matrix.nonsing_inv_nonsing_inv g hu
  simp only [groupEmb56, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hw1, hinv_inv, ← transpose_mul, transpose_one, block56_one]

theorem groupEmb56_inv_mul (g : Mat8 ℂ) (hg : g.det = 1) :
    groupEmb56 g⁻¹ * groupEmb56 g = 1 := by
  have hdet : g⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hg, Ring.inverse_one]
  simpa [Matrix.nonsing_inv_nonsing_inv g (hg ▸ isUnit_one)] using groupEmb56_mul_inv g⁻¹ hdet

/-- Exterior square vector `x ∧ y ∈ ℂ^28`. -/
def wedge2Vec (x y : Fin 8 → ℂ) : Fin 28 → ℂ :=
  fun p => x (lo p) * y (hi p) - x (hi p) * y (lo p)

theorem wedge2_mulVec_wedge2Vec (A : Mat8 ℂ) (x y : Fin 8 → ℂ) :
    wedge2 A *ᵥ wedge2Vec x y = wedge2Vec (A *ᵥ x) (A *ᵥ y) := by
  funext p
  rw [Matrix.mulVec, dotProduct]
  let f (i j : Fin 8) : ℂ := (A (lo p) i * A (hi p) j) * (x i * y j - x j * y i)
  have hdiag (i : Fin 8) : f i i = 0 := by simp [f]
  have hsum : (∑ i, ∑ j, f i j) = ∑ q : Fin 28, wedge2 A p q * wedge2Vec x y q := by
    rw [sum_pairs twoUnitC f hdiag]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [f, wedge2_entry, wedge2Vec]
    ring
  rw [← hsum]
  simp only [f, mul_sub, Finset.sum_sub_distrib, wedge2Vec, Matrix.mulVec, dotProduct]
  have h1 : (∑ i : Fin 8, ∑ j : Fin 8, A (lo p) i * A (hi p) j * (x i * y j)) =
      (∑ i : Fin 8, A (lo p) i * x i) * (∑ j : Fin 8, A (hi p) j * y j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, A (lo p) i * A (hi p) j * (x j * y i)) =
      (∑ j : Fin 8, A (hi p) j * x j) * (∑ i : Fin 8, A (lo p) i * y i) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]

theorem dWedge2_mulVec_wedge2Vec (H : Mat8 ℂ) (x y : Fin 8 → ℂ) :
    dWedge2 H *ᵥ wedge2Vec x y = wedge2Vec (H *ᵥ x) y + wedge2Vec x (H *ᵥ y) := by
  funext p
  rw [Matrix.mulVec, dotProduct]
  let f (i j : Fin 8) : ℂ :=
    (H (lo p) i * (1 : Mat8 ℂ) (hi p) j + H (hi p) j * (1 : Mat8 ℂ) (lo p) i) *
      (x i * y j - x j * y i)
  have hdiag (i : Fin 8) : f i i = 0 := by simp [f]
  have hsum : (∑ i, ∑ j, f i j) = ∑ q : Fin 28, dWedge2 H p q * wedge2Vec x y q := by
    rw [sum_pairs twoUnitC f hdiag]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [f, dWedge2, of_apply, wedge2Vec]
    ring
  rw [← hsum]
  simp only [f, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc1 (u v : Fin 8) (a b : Fin 8 → ℂ) :
      (∑ i : Fin 8, ∑ j : Fin 8, H u i * (1 : Mat8 ℂ) v j * (a i * b j)) =
        (H *ᵥ a) u * b v := by
    have hi (i : Fin 8) : (∑ j : Fin 8, H u i * (1 : Mat8 ℂ) v j * (a i * b j)) =
        (H u i * a i) * b v := by
      rw [Finset.sum_eq_single v]
      · simp; ring
      · intro j _ hj; simp [hj.symm]
      · simp
    simp_rw [hi, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
  have hc2 (u v : Fin 8) (a b : Fin 8 → ℂ) :
      (∑ i : Fin 8, ∑ j : Fin 8, H u j * (1 : Mat8 ℂ) v i * (a i * b j)) =
        a v * (H *ᵥ b) u := by
    rw [Finset.sum_comm]
    have hj (j : Fin 8) : (∑ i : Fin 8, H u j * (1 : Mat8 ℂ) v i * (a i * b j)) =
        a v * (H u j * b j) := by
      rw [Finset.sum_eq_single v]
      · simp; ring
      · intro i _ hi; simp [hi.symm]
      · simp
    simp_rw [hj, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [hc1, hc2 (hi p) (lo p) x y]
  have h3 : (∑ i : Fin 8, ∑ j : Fin 8, H (lo p) i * (1 : Mat8 ℂ) (hi p) j * (x j * y i)) =
      (H *ᵥ y) (lo p) * x (hi p) := by
    rw [← hc1 (lo p) (hi p) y x]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h4 : (∑ i : Fin 8, ∑ j : Fin 8, H (hi p) j * (1 : Mat8 ℂ) (lo p) i * (x j * y i)) =
      y (lo p) * (H *ᵥ x) (hi p) := by
    rw [← hc2 (hi p) (lo p) y x]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h4]
  simp only [Pi.add_apply, wedge2Vec]
  ring

theorem dWedge2_conj (g : Mat8 ℂ) (hg : g.det = 1) (X : Mat8 ℂ) :
    wedge2 g * dWedge2 X * wedge2 g⁻¹ = dWedge2 (g * X * g⁻¹) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hgg : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hbasis (q : Fin 28) :
      wedge2Vec (Pi.single (lo q) (1 : ℂ)) (Pi.single (hi q) 1) = Pi.single q 1 := by
    funext r
    simp only [wedge2Vec, Pi.single_apply]
    have hno : ¬(hi r = lo q ∧ lo r = hi q) := by
      rintro ⟨h1, h2⟩; have := lo_lt_hi r; have := lo_lt_hi q; omega
    by_cases hrq : r = q
    · subst hrq; simp [lo_ne_hi r, (lo_ne_hi r).symm]
    · have hne : ¬(lo r = lo q ∧ hi r = hi q) := fun ⟨h1, h2⟩ =>
        hrq (by rw [← pairIdx28_lo_hi r, ← pairIdx28_lo_hi q, h1, h2])
      split_ifs with h1 h2 h3 h4 <;> simp_all
  ext p q
  have hvec : (wedge2 g * dWedge2 X * wedge2 g⁻¹) *ᵥ Pi.single q 1 =
      dWedge2 (g * X * g⁻¹) *ᵥ Pi.single q 1 := by
    rw [← hbasis q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      wedge2_mulVec_wedge2Vec, dWedge2_mulVec_wedge2Vec, Matrix.mulVec_add,
      wedge2_mulVec_wedge2Vec, wedge2_mulVec_wedge2Vec, dWedge2_mulVec_wedge2Vec]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hgg, Matrix.one_mulVec]
  have hp := congrFun hvec p
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hp

theorem groupEmb56_conj_phi0 (g : Mat8 ℂ) (hg : g.det = 1) (X : Mat8 ℂ) :
    groupEmb56 g * phi0 X * groupEmb56 g⁻¹ = phi0 (g * X * g⁻¹) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hinv : (g⁻¹)⁻¹ = g := Matrix.nonsing_inv_nonsing_inv g hu
  simp only [groupEmb56, phi0, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hinv, Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  refine congrArg₂ (fun A D => block56 A 0 0 D) ?_ ?_
  · exact dWedge2_conj g hg X
  · refine congrArg Neg.neg ?_
    rw [← dWedge2_conj g hg X, transpose_mul, transpose_mul, Matrix.mul_assoc]

theorem groupEmb56_conj_phi1 (g : Mat8 ℂ) (hg : g.det = 1) (α : Z412Alpha) :
    groupEmb56 g * phi1 α * groupEmb56 g⁻¹ = phi1 (sl8Wedge4Action g α) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hinv : (g⁻¹)⁻¹ = g := Matrix.nonsing_inv_nonsing_inv g hu
  simp only [groupEmb56, phi1, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hinv]
  refine congrArg₂ (fun B C => block56 0 B C 0) ?_ ?_
  · exact (contract_action g hg α).symm
  · rw [sl8Wedge4Action, hg, one_smul, wedge_pull4]

/-- Nilpotency transfer from `W * C` and `C * W` to `phi1 α`. -/
theorem phi1_pow_two (α : Z412Alpha) :
    phi1 α ^ 2 = block56 (contractMatrix48 α * wedgeMatrix48 α) 0 0
      (wedgeMatrix48 α * contractMatrix48 α) := by
  rw [sq, phi1, block56_mul]
  simp

theorem block56_diag_pow (A D : Matrix (Fin 28) (Fin 28) ℂ) (n : ℕ) :
    (block56 A 0 0 D) ^ n = block56 (A ^ n) 0 0 (D ^ n) := by
  induction n with
  | zero => simp [block56_one]
  | succ n ih =>
    rw [pow_succ, ih, block56_mul, pow_succ, pow_succ]
    simp

theorem phi1_nilpotent_of_wc_cw (α : Z412Alpha)
    (hWC : (wedgeMatrix48 α * contractMatrix48 α) ^ 28 = 0)
    (hCW : (contractMatrix48 α * wedgeMatrix48 α) ^ 28 = 0) :
    phi1 α ^ 56 = 0 := by
  calc
    phi1 α ^ 56 = (phi1 α ^ 2) ^ 28 := by rw [← pow_mul]
    _ = block56 ((contractMatrix48 α * wedgeMatrix48 α) ^ 28) 0 0
          ((wedgeMatrix48 α * contractMatrix48 α) ^ 28) := by
        rw [phi1_pow_two, block56_diag_pow]
    _ = 0 := by rw [hCW, hWC, block56_zero]

/-! ## Section 5: The 126-root system of E7, 7 simple roots, Cartan matrix, and Weyl group W(E7) -/

abbrev CartanQ := {h : Fin 8 → ℚ // ∑ a : Fin 8, h a = 0}

def innerQ (u v : Fin 8 → ℚ) : ℚ := ∑ a : Fin 8, u a * v a

theorem innerQ_comm (u v : Fin 8 → ℚ) : innerQ u v = innerQ v u := by
  simp only [innerQ, mul_comm]

theorem innerQ_add_left (u v w : Fin 8 → ℚ) : innerQ (u + v) w = innerQ u w + innerQ v w := by
  simp only [innerQ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem innerQ_add_right (u v w : Fin 8 → ℚ) : innerQ u (v + w) = innerQ u v + innerQ u w := by
  simp only [innerQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem innerQ_smul_left (c : ℚ) (u v : Fin 8 → ℚ) : innerQ (c • u) v = c * innerQ u v := by
  simp only [innerQ, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem innerQ_smul_right (c : ℚ) (u v : Fin 8 → ℚ) : innerQ u (c • v) = c * innerQ u v := by
  rw [innerQ_comm, innerQ_smul_left, innerQ_comm]

theorem innerQ_neg_left (u v : Fin 8 → ℚ) : innerQ (-u) v = -innerQ u v := by
  simp only [innerQ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem innerQ_sub_left (u v w : Fin 8 → ℚ) : innerQ (u - v) w = innerQ u w - innerQ v w := by
  simp only [innerQ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem innerQ_sub_right (u v w : Fin 8 → ℚ) : innerQ u (v - w) = innerQ u v - innerQ u w := by
  simp only [innerQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- 56 roots of `g_0` (`e_i - e_j`, `i ≠ j`) and 70 roots of `g_1` (`r_q`), indexed by `E7RootIdx`. -/
inductive E7RootIdx : Type
  | g0 (a b : Fin 8) (h : a ≠ b)
  | g1 (q : Fin 70)
  deriving DecidableEq

def offDiagPairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

def e7RootIdxFinset : Finset E7RootIdx :=
  (offDiagPairs.attach.image fun p =>
      E7RootIdx.g0 p.1.1 p.1.2 (Finset.mem_filter.mp (show p.1 ∈ Finset.univ.filter (fun x : Fin 8 × Fin 8 => x.1 ≠ x.2) from p.2)).2) ∪
  (Finset.univ.image E7RootIdx.g1)

instance : Fintype E7RootIdx where
  elems := e7RootIdxFinset
  complete := by
    intro r
    cases r with
    | g0 a b hab =>
      unfold e7RootIdxFinset
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      exact ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, Finset.mem_attach _ _, rfl⟩
    | g1 q =>
      unfold e7RootIdxFinset
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩

theorem card_e7RootIdx : Fintype.card E7RootIdx = 126 := by
  change e7RootIdxFinset.card = 126
  rw [e7RootIdxFinset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun x y h => by
      cases x; cases y; simp only [E7RootIdx.g0.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))]
    rw [Finset.card_image_of_injective _ (fun x y h => by cases h; rfl)]
    rw [Finset.card_attach, Finset.card_univ, Fintype.card_fin]
    have h56 : offDiagPairs.card = 56 := by
      have hcomp : offDiagPairs = Finset.univ \ Finset.univ.image (fun a : Fin 8 => (a, a)) := by
        ext ⟨a, b⟩
        simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image]
        constructor
        · intro hab h; obtain ⟨c, hc⟩ := h; exact hab ((Prod.mk.inj hc).1.symm.trans (Prod.mk.inj hc).2)
        · intro h hab; subst hab; exact h ⟨a, rfl⟩
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _
        (fun a b h => (Prod.mk.inj h).1), Finset.card_univ, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    exact E7RootIdx.noConfusion h

/-- Scaled by 2 so all 126 root coordinates live in `ℤ^8` (`±2` for `g_0`, `±1` for `g_1`). -/
def rootVec2Z : E7RootIdx → Fin 8 → ℤ
  | .g0 a b _, i => (if i = a then 2 else 0) - (if i = b then 2 else 0)
  | .g1 q, i => if hasDigit q i then 1 else -1

def rootVec (r : E7RootIdx) (i : Fin 8) : ℚ := (rootVec2Z r i : ℚ) / 2

theorem rootVec_sum_zero (r : E7RootIdx) : ∑ a : Fin 8, rootVec r a = 0 := by
  have hZ : ∑ a : Fin 8, rootVec2Z r a = 0 := by
    cases r with
    | g0 a b hab =>
      simp [rootVec2Z, Finset.sum_sub_distrib]
    | g1 q =>
      have hc : ∀ q : Fin 70, sum8Z (fun a => if hasDigit q a then (1 : ℤ) else -1) = 0 := by
        decide +kernel
      rw [finset_sum8Z]; exact hc q
  simp only [rootVec, ← Finset.sum_div]
  have hQ : (∑ a : Fin 8, (rootVec2Z r a : ℚ)) = 0 := by exact_mod_cast hZ
  rw [hQ, zero_div]

theorem rootVec_norm_sq (r : E7RootIdx) : innerQ (rootVec r) (rootVec r) = 2 := by
  have hZ : ∑ a : Fin 8, rootVec2Z r a * rootVec2Z r a = 8 := by
    cases r with
    | g0 a b hab =>
      have h : ∀ a b : Fin 8, a ≠ b →
          sum8Z (fun i => ((if i = a then (2 : ℤ) else 0) - (if i = b then 2 else 0)) *
            ((if i = a then 2 else 0) - (if i = b then 2 else 0))) = 8 := by decide +kernel
      rw [finset_sum8Z]; exact h a b hab
    | g1 q =>
      simp only [rootVec2Z]
      have h1 (a : Fin 8) : (if hasDigit q a then (1 : ℤ) else -1) *
          (if hasDigit q a then 1 else -1) = 1 := by cases hasDigit q a <;> simp
      simp [h1]
  unfold innerQ rootVec
  have hQ : (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (rootVec2Z r a : ℚ)) = 8 := by exact_mod_cast hZ
  calc
    ∑ a : Fin 8, (rootVec2Z r a : ℚ) / 2 * ((rootVec2Z r a : ℚ) / 2)
      = (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (rootVec2Z r a : ℚ)) / 4 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = 8 / 4 := by rw [hQ]
    _ = 2 := by norm_num

theorem rootVec_g0_pairing (a b : Fin 8) (hab : a ≠ b) (h : Fin 8 → ℚ) :
    innerQ (rootVec (.g0 a b hab)) h = h a - h b := by
  simp only [innerQ, rootVec, rootVec2Z, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
    sub_div, sub_mul, Finset.sum_sub_distrib]
  have h1 (c : Fin 8) : (∑ i : Fin 8, (if i = c then (2 : ℚ) else 0) / 2 * h i) = h c := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro i _ hic; simp [hic]
    · simp
  rw [h1 a, h1 b]

theorem rootVec_g1_pairing (q : Fin 70) (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) :
    innerQ (rootVec (.g1 q)) h = ∑ i : Fin 4, h (bridgeRowDigit q i) := by
  have hdist : ∀ q : Fin 70,
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 1 ∧ bridgeRowDigit q 0 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 1 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 1 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 2 ≠ bridgeRowDigit q 3 := by
    decide +kernel
  have hhalf : (∑ a : Fin 8, (if hasDigit q a then (1 : ℚ) else 0) * h a) =
      ∑ i : Fin 4, h (bridgeRowDigit q i) := by
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hdist q
    rw [Fin.sum_univ_four]
    let S : Finset (Fin 8) :=
      {bridgeRowDigit q 0, bridgeRowDigit q 1, bridgeRowDigit q 2, bridgeRowDigit q 3}
    have hmem (a : Fin 8) : hasDigit q a = true ↔ a ∈ S := by
      simp only [hasDigit, S, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hfilt : (∑ a : Fin 8, (if hasDigit q a then (1 : ℚ) else 0) * h a) = ∑ a ∈ S, h a := by
      have heq : Finset.univ.filter (fun a : Fin 8 => hasDigit q a = true) = S := by
        ext a; simp [hmem]
      rw [← heq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases hasDigit q a <;> simp
    rw [hfilt]
    simp [S, h01, h02, h03, h12, h13, h23, add_assoc]
  unfold innerQ rootVec rootVec2Z
  have hterm (a : Fin 8) :
      ((if hasDigit q a then (1 : ℤ) else -1 : ℤ) : ℚ) / 2 * h a =
        (if hasDigit q a then (1 : ℚ) else 0) * h a - (1 / 2 : ℚ) * h a := by
    cases hasDigit q a <;> simp <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, hhalf, ← Finset.mul_sum, hh, mul_zero, sub_zero]

/-- The 7 simple roots of E7: `e_0 - e_1, ..., e_5 - e_6` and `(-1,-1,-1,-1,1,1,1,1)/2` (`r_{69}`). -/
def simpleRootIdx (i : Fin 7) : E7RootIdx :=
  match i.val with
  | 0 => .g0 0 1 (by decide)
  | 1 => .g0 1 2 (by decide)
  | 2 => .g0 2 3 (by decide)
  | 3 => .g0 3 4 (by decide)
  | 4 => .g0 4 5 (by decide)
  | 5 => .g0 5 6 (by decide)
  | _ => .g1 69

def simpleRoot (i : Fin 7) : Fin 8 → ℚ := rootVec (simpleRootIdx i)

theorem simpleRoot_6_digits : ∀ a : Fin 8, hasDigit 69 a = decide (4 ≤ a.val) := by decide +kernel

/-- The 7×7 E7 Cartan matrix `C_{ij} = ⟨α_i, α_j⟩`. -/
def e7CartanMatrix : Matrix (Fin 7) (Fin 7) ℤ :=
  .of fun i j => sum8Z (fun a => rootVec2Z (simpleRootIdx i) a * rootVec2Z (simpleRootIdx j) a) / 4

/-- `2 * C⁻¹` is an exact integer matrix (denominator LCM = 2). -/
def e7CartanInv2 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![3, 4, 5, 6, 4, 2, 3],
    ![4, 8, 10, 12, 8, 4, 6],
    ![5, 10, 15, 18, 12, 6, 9],
    ![6, 12, 18, 24, 16, 8, 12],
    ![4, 8, 12, 16, 12, 6, 8],
    ![2, 4, 6, 8, 6, 4, 4],
    ![3, 6, 9, 12, 8, 4, 7]]

theorem e7CartanMatrix_mul_inv2 : e7CartanMatrix * e7CartanInv2 = (2 : ℤ) • 1 := by
  ext i j
  rw [Matrix.mul_apply, finset_sum7Z]
  revert i j
  decide +kernel

theorem e7CartanMatrix_det : e7CartanMatrix.det = 2 := by
  let L : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![1, 0, 0, 0, 0, 0, 0],
      ![1, 2, 0, 0, 0, 0, 0],
      ![1, 2, 3, 0, 0, 0, 0],
      ![1, 2, 3, 4, 0, 0, 0],
      ![1, 2, 3, 4, 5, 0, 0],
      ![1, 2, 3, 4, 5, 6, 0],
      ![3, 6, 9, 12, 8, 4, 7]]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![2, -1, 0, 0, 0, 0, 0],
      ![0, 3, -2, 0, 0, 0, 0],
      ![0, 0, 4, -3, 0, 0, 0],
      ![0, 0, 0, 5, -4, 0, -4],
      ![0, 0, 0, 0, 6, -5, -4],
      ![0, 0, 0, 0, 0, 7, -4],
      ![0, 0, 0, 0, 0, 0, 2]]
  have hLU : L * e7CartanMatrix = U := by
    ext i j
    rw [Matrix.mul_apply, finset_sum7Z]
    revert i j
    decide +kernel
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij; revert i j hij; decide +kernel
  have hU_tri : U.BlockTriangular id := by
    intro i j hij; revert i j hij; decide +kernel
  have hL_det : L.det = 5040 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_seven]; decide +kernel
  have hU_det : U.det = 10080 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_seven]; decide +kernel
  have hmul : L.det * e7CartanMatrix.det = U.det := by
    rw [← Matrix.det_mul, hLU]
  rw [hL_det, hU_det] at hmul
  omega

/-- Scaled fundamental coweights `4 * ω_i^∨ ∈ ℤ^8` (`scale = 4`). -/
def coweight4Z : Fin 7 → Fin 8 → ℤ :=
  ![![3, -1, -1, -1, -1, -1, -1, 3],
    ![2, 2, -2, -2, -2, -2, -2, 6],
    ![1, 1, 1, -3, -3, -3, -3, 9],
    ![0, 0, 0, 0, -4, -4, -4, 12],
    ![0, 0, 0, 0, 0, -4, -4, 8],
    ![0, 0, 0, 0, 0, 0, -4, 4],
    ![-1, -1, -1, -1, -1, -1, -1, 7]]

def coweight (i : Fin 7) (a : Fin 8) : ℚ := (coweight4Z i a : ℚ) / 4

theorem coweight_sum_zero (i : Fin 7) : ∑ a : Fin 8, coweight i a = 0 := by
  have hZ : ∀ i : Fin 7, sum8Z (coweight4Z i) = 0 := by decide +kernel
  simp only [coweight, ← Finset.sum_div]
  have h1 : (∑ a : Fin 8, coweight4Z i a) = 0 := by rw [finset_sum8Z]; exact hZ i
  have hQ : (∑ a : Fin 8, (coweight4Z i a : ℚ)) = 0 := by exact_mod_cast h1
  rw [hQ, zero_div]

theorem innerQ_simpleRoot_coweight (i j : Fin 7) :
    innerQ (simpleRoot i) (coweight j) = if i = j then 1 else 0 := by
  have hZ : ∀ i j : Fin 7,
      sum8Z (fun a => rootVec2Z (simpleRootIdx i) a * coweight4Z j a) =
        if i = j then 8 else 0 := by decide +kernel
  unfold innerQ simpleRoot rootVec coweight
  have h1 : (∑ a : Fin 8, rootVec2Z (simpleRootIdx i) a * coweight4Z j a) =
      if i = j then 8 else 0 := by rw [finset_sum8Z]; exact hZ i j
  have hQ : (∑ a : Fin 8, (rootVec2Z (simpleRootIdx i) a : ℚ) * (coweight4Z j a : ℚ)) =
      if i = j then 8 else 0 := by
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  calc
    ∑ a : Fin 8, (rootVec2Z (simpleRootIdx i) a : ℚ) / 2 * ((coweight4Z j a : ℚ) / 4)
      = (∑ a : Fin 8, (rootVec2Z (simpleRootIdx i) a : ℚ) * (coweight4Z j a : ℚ)) / 8 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = (if i = j then 8 else 0) / 8 := by rw [hQ]
    _ = if i = j then 1 else 0 := by split_ifs <;> norm_num

/-- Every traceless `h ∈ Q^8` is uniquely reconstructed from its 7 simple-root pairings
as `h = ∑ i, ⟨α_i, h⟩ • ω_i^∨`. -/
theorem cartan_eq_sum_coweights (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) :
    h = ∑ i : Fin 7, innerQ (simpleRoot i) h • coweight i := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hZ : ∀ a b : Fin 8,
      sum7Z (fun i => rootVec2Z (simpleRootIdx i) b * coweight4Z i a) =
        (if a = b then 8 else 0) - 1 := by decide +kernel
  calc
    h a = (8 * h a - ∑ b : Fin 8, h b) / 8 := by rw [hh, sub_zero]; ring
    _ = (∑ b : Fin 8, ((if a = b then (8 : ℚ) else 0) - 1) * h b) / 8 := by
        simp [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ b : Fin 8, (∑ i : Fin 7,
          (rootVec2Z (simpleRootIdx i) b : ℚ) * (coweight4Z i a : ℚ)) * h b) / 8 := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : (∑ i : Fin 7, rootVec2Z (simpleRootIdx i) b * coweight4Z i a) =
            (if a = b then 8 else 0) - 1 := by rw [finset_sum7Z]; exact hZ a b
        have hQ : (∑ i : Fin 7, (rootVec2Z (simpleRootIdx i) b : ℚ) * (coweight4Z i a : ℚ)) =
            (if a = b then (8 : ℚ) else 0) - 1 := by
          split_ifs at h1 ⊢ <;> exact_mod_cast h1
        rw [hQ]
    _ = ∑ i : Fin 7, innerQ (simpleRoot i) h * coweight i a := by
        simp_rw [Finset.sum_mul, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold innerQ simpleRoot rootVec coweight
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring


end
end FormalChemResearch.CoupledCluster.Exterior.Lie
