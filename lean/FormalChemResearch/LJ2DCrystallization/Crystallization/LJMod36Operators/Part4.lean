module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Operators.Part3

@[expose] public section




/-!
The block system uses coefficients of the raw cardinals. In particular the
origin column is A₀, whose jet is (Q₀, Q₀ D₀). The unit jet coordinates used
by LJMod36Spectral.pairReal have a different origin column.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert
  LJ2DAnalyticBridgeAndUniqueness LJMod36Spectral
open scoped Topology FourierTransform ComplexConjugate

namespace LJMod36Operators

set_option synthInstance.maxHeartbeats 60000


lemma curv_mono {f : ℝ → ℝ} {s u : Set ℝ} {a b : ℝ}
    (hf : CurvatureBound f s a) (hs : u ⊆ s) (hab : a ≤ b) : CurvatureBound f u b :=
  ⟨fun t ht => hf.smooth t (hs ht), fun t ht =>
    (hf.bound t (hs ht)).trans (by gcongr)⟩

theorem finite_direct_curvature (u : FiniteSpace) (s : ℝ) :
    CurvatureBound (scaledDirect (fSpec u) HDamp hDamp) (Ici s) (L_direct s * ‖u‖ / 2) := by
  refine ⟨fun _ _ => (scaledDirect_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [direct_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (Complex.abs_re_le_norm _).trans (fSpec_bound _ _ _
    (phaseHat_bound (by norm_num [HDamp,hDamp]) ht))

theorem finite_dual_curvature (u : FiniteSpace) (s : ℝ) :
    CurvatureBound (dual (fSpec u) HDamp hDamp HDamp_pos) (Ici s) (L_dual s * ‖u‖ / 2) := by
  refine ⟨fun _ _ => (dual_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [dual_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (Complex.abs_re_le_norm _).trans (fSpec_bound _ _ _
    (dualHat_bound HDamp_pos (Or.inl rfl) ht))

theorem P_dual_curvature (s : ℝ) :
    CurvatureBound (dual spectralPCLM hDamp hDamp hDamp_pos) (Ici s) (Vhat s) := by
  refine ⟨fun _ _ => (dual_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [dual_deriv2, Vhat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), spectralP_eq_atom]
  exact (Complex.abs_re_le_norm _).trans (atom_bound _ _ _
    (dualHat_bound hDamp_pos (Or.inr rfl) ht))

theorem tail_direct_curvature (w : TailSpace) (s : ℝ) :
    CurvatureBound (scaledDirect (tSpec w) hDamp hDamp) (Ici s) (T_direct * ‖w‖ / 2) := by
  refine ⟨fun _ _ => (scaledDirect_smooth _ _ _).contDiffAt, fun t _ => ?_⟩
  rw [direct_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (Complex.abs_re_le_norm _).trans (tSpec_bound _ _ _ ?_)
  intro x u hu hx
  rw [phaseHat_eq]
  simp only [phaseHat, sub_self, mul_zero, show (0:ℝ)^2 = 0 by norm_num,
    zero_add, weight, zero_mul, Real.exp_zero, mul_one]
  rw [mul_pow, mul_pow, ← sq_abs x.val]
  gcongr
  exact hx.trans hu

theorem tail_dual_curvature (w : TailSpace) {s : ℝ} (hs : s = 0 ∨ 1 ≤ s) :
    CurvatureBound (dual (tSpec w) hDamp hDamp hDamp_pos) (Ici s) (T_dual s * ‖w‖ / 2) := by
  refine ⟨fun _ _ => (dual_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [dual_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (Complex.abs_re_le_norm _).trans (tSpec_bound _ _ _ ?_)
  intro x _ _ _
  refine (dualHat_bound hDamp_pos (Or.inr rfl) ht x).trans ?_
  simpa only [dualHat, Xwave, waveDen, sq_abs] using peak_bound s hs x

lemma profile_nonneg {E : Type} [NormedAddCommGroup E] {u : E} (hu : u ≠ 0)
    {f : ℝ → ℝ} {s M : ℝ} (h : CurvatureBound f (Ici s) (M * ‖u‖ / 2)) :
    0 ≤ M := by
  have h₀ := (abs_nonneg _).trans (h.bound s (mem_Ici.mpr le_rfl))
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ M * ‖u‖) (norm_pos_iff.mpr hu)

theorem bare_curvature {s : ℝ} (hs : s = 0 ∨ 1 ≤ s) (a b : InputCoeff)
    {U W : ℝ} (ha : ‖a.1‖ ≤ U) (hb : ‖b.1‖ ≤ U)
    (hwa : ‖a.2‖ ≤ W) (hwb : ‖b.2‖ ≤ W) :
    CurvatureBound (bare a b hDamp) (Ici s) (L s * U + T s * W) := by
  have hu : origin 1 ≠ 0 := by
    intro he
    have h := congrArg (fun x : FiniteSpace => x 0) he
    exact one_ne_zero (α := ℝ) h
  let i : TailCoord := (⟨⟨25, by decide, by decide⟩, by decide⟩,0)
  let w : TailSpace := lp.single 1 i 1
  have hw : w ≠ 0 := by
    intro he
    have h := congrArg (fun x : TailSpace => x i) he
    simp [w] at h
  have h₁ := profile_nonneg hu (finite_direct_curvature _ s)
  have h₂ := profile_nonneg hu (finite_dual_curvature _ s)
  have h₃ := profile_nonneg hw (tail_direct_curvature _ s)
  have h₄ := profile_nonneg hw (tail_dual_curvature _ hs)
  refine curv_mono (curv_sum (curv_sum (curv_sum (finite_direct_curvature a.1 s)
    (tail_direct_curvature a.2 s)) (finite_dual_curvature b.1 s))
    (tail_dual_curvature b.2 hs)) (Set.Subset.refl _) ?_
  unfold L T
  linarith [mul_le_mul_of_nonneg_left ha h₁, mul_le_mul_of_nonneg_left hb h₂,
    mul_le_mul_of_nonneg_left hwa h₃, mul_le_mul_of_nonneg_left hwb h₄]


/-! ## Finite numerical obligations -/
def levels : Finset ℝ := {0,1,2,12,29/2,23}

structure OperatorCertHypotheses (p q : ℝ) where
  Lplus : FiniteSpace →L[ℝ] FiniteSpace
  Lminus : FiniteSpace →L[ℝ] FiniteSpace
  plus_right : (1-R_op).comp Lplus = 1
  plus_left : Lplus.comp (1-R_op) = 1
  minus_right : (1+R_op).comp Lminus = 1
  minus_left : Lminus.comp (1+R_op) = 1
  plus_bound : ‖Lplus‖ ≤ Nplus
  minus_bound : ‖Lminus‖ ≤ Nminus
  a1_fin : FiniteSpace
  a2_fin : FiniteSpace
  eq1 : a1_fin = R_op a2_fin + r1 p q
  eq2 : a2_fin = R_op a1_fin + r2 p q
  finite_norm : ‖a1_fin‖ + ‖a2_fin‖ ≤ sumNormA
  finite_max : max ‖a1_fin‖ ‖a2_fin‖ + delta_af_bound ≤ 51
  B_bound : B_cap ≤ bB
  C_bound : C_cap ≤ 7/10^15
  D_bound : D_cap ≤ delta
  A_bound : repCap ≤ 244473/10^15
  K_bound : K_cap ≤ KTV
  Y_bound : 2 * Y_cap p q ≤ YT_sum
  finite_curvature : ∀ s ∈ levels, L s ≤ finiteColumn s
  tail_curvature : ∀ s ∈ levels, T s ≤ LJMod36AtomicCert.tailColumn s
  first_barrier : Vhat (29/2) ≤ 13/10000
  last_barrier : Vhat 23 ≤ 4/10^6
  first_target : physCurvature p q (29/2) ≤ 1/10^14
  last_target : physCurvature p q 23 ≤ 1/10^20

variable {p q : ℝ}

def finiteRef (H : OperatorCertHypotheses p q) : Blocks := ⟨H.a1_fin,H.a2_fin,0,0⟩

structure Certified (H : OperatorCertHypotheses p q) (z : Blocks) : Prop where
  solves : Solves p q z
  origin1 : z.u1 0 = C0Val
  origin2 : z.u2 0 = C0Val
  w1_le : ‖z.w1‖ ≤ a_tail_bound
  w2_le : ‖z.w2‖ ≤ a_tail_bound
  u1_le : ‖z.u1 - H.a1_fin‖ ≤ delta_af_bound
  u2_le : ‖z.u2 - H.a2_fin‖ ≤ delta_af_bound

theorem schur_solution (H : OperatorCertHypotheses p q) :
    ∃ z, Certified H z ∧ ∀ z', Solves p q z' → z' = z := by
  obtain ⟨hs,hd⟩ := targets_norm p q H.Y_bound H.K_bound
  obtain ⟨z,h,hu,hw₁,hw₂,hf₁,hf₂⟩ :=
    lj_mod36_schur_error_bounds R_op B_op C_op A_op D_op H.Lplus H.Lminus
      H.plus_right H.plus_left H.minus_right H.minus_left H.plus_bound H.minus_bound
      (B_op_norm.trans H.B_bound) (D_op_norm.trans H.D_bound) (C_op_norm.trans H.C_bound)
      (A_op_norm.trans H.A_bound) _ _ _ _ H.a1_fin H.a2_fin H.eq1 H.eq2 H.finite_norm hs hd
  have hz : Solves p q z := h
  exact ⟨z, ⟨hz,hz.origin.1,hz.origin.2,hw₁,hw₂,hf₁,hf₂⟩,hu⟩

theorem Certified.finite_norm {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z) :
    ‖z.u1‖ ≤ 51 ∧ ‖z.u2‖ ≤ 51 := by
  have h₂ := H.finite_max
  constructor
  · linarith [norm_le_norm_sub_add z.u1 H.a1_fin, h.u1_le, le_max_left ‖H.a1_fin‖ ‖H.a2_fin‖]
  · linarith [norm_le_norm_sub_add z.u2 H.a2_fin, h.u2_le, le_max_right ‖H.a1_fin‖ ‖H.a2_fin‖]

def JR_fin (H : OperatorCertHypotheses p q) := JR_exact p q (finiteRef H)
def JH_fin (H : OperatorCertHypotheses p q) := JH_exact p q (finiteRef H)
def correctionR (H : OperatorCertHypotheses p q) (z : Blocks) (s : ℝ) :=
  JR_exact p q z s - JR_fin H s
def correctionH (H : OperatorCertHypotheses p q) (z : Blocks) (s : ℝ) :=
  JH_exact p q z s - JH_fin H s

def remainderR (p q : ℝ) (z : Blocks) (s : ℝ) := JR_exact p q z s - C_abs * sineProduct s
def remainderH (p q : ℝ) (z : Blocks) (s : ℝ) := JH_exact p q z s - C_abs * sineProduct s

theorem JR_differentiable (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (JR_exact p q z) s :=
  ((primal_regular p q).1 _ _ hs).fun_sub
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _)

theorem JH_differentiable (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (JH_exact p q z) s :=
  (((dual_regular p q).1 _ _ hs).fun_sub
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _)).neg

theorem finiteRef_hermite (H : OperatorCertHypotheses p q) (i : Fin 10) :
    let s := radius (fNode i)
    (JR_fin H s = 0 ∧ deriv (JR_fin H) s = 0) ∧
    (JH_fin H s = 0 ∧ deriv (JH_fin H) s = 0) := by
  have h₁ : FiniteEquation (left (finiteRef H)) (right (finiteRef H)) C_abs (primal p q) := by
    change H.a1_fin = R_op H.a2_fin + B_op 0 + r1 p q
    rw [map_zero,add_zero,H.eq1]
  have h₂ : FiniteEquation (right (finiteRef H)) (left (finiteRef H)) (-C_abs) (dualTarget p q) := by
    rw [FiniteEquation, ← r2_eq]
    change H.a2_fin = R_op H.a1_fin + B_op 0 + r2 p q
    rw [map_zero,add_zero,H.eq2]
  refine ⟨finiteHermite (primal_regular p q) h₁ (finiteOrigin h₂) i, ?_⟩
  obtain ⟨hv,hd⟩ := finiteHermite (dual_regular p q) h₂ (finiteOrigin h₁) i
  let f := difference (right (finiteRef H)) (left (finiteRef H)) (-C_abs) (dualTarget p q) hDamp
  change -f (radius (fNode i)) = 0 ∧ deriv (-f) (radius (fNode i)) = 0
  rw [deriv.neg]
  exact ⟨congrArg Neg.neg hv |>.trans neg_zero, congrArg Neg.neg hd |>.trans neg_zero⟩

/-- Truncation is collocated at exactly the finite nodes. -/
theorem correction_hermite_nodes {H : OperatorCertHypotheses p q} {z : Blocks}
    (h : Certified H z) (i : Fin 10) :
    let s := radius (fNode i)
    (correctionR H z s = 0 ∧ deriv (correctionR H z) s = 0) ∧
    (correctionH H z s = 0 ∧ deriv (correctionH H z) s = 0) := by
  have hs := radius_pos (fNode i)
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := finiteRef_hermite H i
  have hp : JR_exact p q z (radius (fNode i)) = 0 ∧
      deriv (JR_exact p q z) (radius (fNode i)) = 0 := exact_primal_hermite_nodes h.solves _
  have hd : JH_exact p q z (radius (fNode i)) = 0 ∧
      deriv (JH_exact p q z) (radius (fNode i)) = 0 := exact_dual_hermite_nodes h.solves _
  have hR : DifferentiableAt ℝ (JR_fin H) _ := JR_differentiable _ _ _ hs
  have hH : DifferentiableAt ℝ (JH_fin H) _ := JH_differentiable _ _ _ hs
  unfold correctionR correctionH
  simp only [deriv_fun_sub (JR_differentiable _ _ _ hs) hR,
    deriv_fun_sub (JH_differentiable _ _ _ hs) hH, hp.1, hp.2, hd.1, hd.2, h₁,h₂,h₃,h₄,sub_zero,
    and_self]

theorem sineProduct_jet (n : Node) :
    sineProduct (radius n) = 0 ∧ HasDerivAt sineProduct 0 (radius n) := by
  have h := (double_zero n.property.2).2
  change HasDerivAt P_complex 0 _ at h
  rw [← Complex.ofReal_intCast] at h
  constructor
  · apply Complex.ofReal_injective
    rw [← P_complex_ofReal, radius, ofReal_intCast, P_node, ofReal_zero]
  · simpa only [P_complex_ofReal, ofReal_re, zero_re, radius] using h.real_of_complex

theorem remainder_hermite_nodes {z : Blocks} (h : Solves p q z) (n : Node) :
    let s := radius n
    (remainderR p q z s = 0 ∧ deriv (remainderR p q z) s = 0) ∧
    (remainderH p q z s = 0 ∧ deriv (remainderH p q z) s = 0) := by
  obtain ⟨hv,hd⟩ := sineProduct_jet n
  have hh : HasDerivAt (fun t => C_abs*sineProduct t) 0 (radius n) := by
    simpa only [mul_zero] using hd.const_mul C_abs
  have hs := radius_pos n
  have hp : JR_exact p q z (radius n) = 0 ∧
      deriv (JR_exact p q z) (radius n) = 0 := exact_primal_hermite_nodes h n
  have hw : JH_exact p q z (radius n) = 0 ∧
      deriv (JH_exact p q z) (radius n) = 0 := exact_dual_hermite_nodes h n
  unfold remainderR remainderH
  simp only [deriv_fun_sub (JR_differentiable _ _ _ hs) hh.differentiableAt,
    deriv_fun_sub (JH_differentiable _ _ _ hs) hh.differentiableAt, hp.1, hp.2, hw.1, hw.2,
    hv, hh.deriv, mul_zero, sub_zero, and_self]

def deltaLeft (H : OperatorCertHypotheses p q) (z : Blocks) : InputCoeff :=
  (z.u1 - H.a1_fin,z.w1)
def deltaRight (H : OperatorCertHypotheses p q) (z : Blocks) : InputCoeff :=
  (z.u2 - H.a2_fin,z.w2)

theorem correctionR_eq (H : OperatorCertHypotheses p q) (z : Blocks) :
    correctionR H z = fun s => -bare (deltaLeft H z) (deltaRight H z) hDamp s := by
  funext s
  simp only [correctionR, JR_fin, JR_exact, difference, side, bare, scaledDirect, direct, dual,
    deltaLeft, deltaRight, left, right, finiteRef, map_sub, map_zero, sub_apply, sub_re,
    zero_apply, zero_re]
  ring

theorem correctionH_eq (H : OperatorCertHypotheses p q) (z : Blocks) :
    correctionH H z = bare (deltaRight H z) (deltaLeft H z) hDamp := by
  funext s
  simp only [correctionH, JH_fin, JH_exact, difference, side, bare, scaledDirect, direct, dual,
    deltaLeft, deltaRight, left, right, finiteRef, map_sub, map_zero, sub_apply, sub_re,
    zero_apply, zero_re]
  ring

def gridFloor (s : ℝ) :=
  if 23 ≤ s then 23 else if 29/2 ≤ s then 29/2 else if 12 ≤ s then 12
  else if 2 ≤ s then 2 else if 1 ≤ s then 1 else (0:ℝ)

theorem gridFloor_spec {s : ℝ} (hs : 0 ≤ s) : gridFloor s ∈ levels ∧
    (gridFloor s = 0 ∨ 1 ≤ gridFloor s) ∧ gridFloor s ≤ s ∧
    finiteColumn (gridFloor s) = finiteColumn s ∧
    LJMod36AtomicCert.tailColumn (gridFloor s) = LJMod36AtomicCert.tailColumn s := by
  unfold gridFloor
  split_ifs <;> norm_num [levels, finiteColumn, LJMod36AtomicCert.tailColumn] <;>
    split_ifs <;> norm_num <;> grind

theorem correction_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z)
    {s : ℝ} (hs : 0 ≤ s) :
    CurvatureBound (correctionR H z) (Ici s) (tail_curv_err s) ∧
    CurvatureBound (correctionH H z) (Ici s) (tail_curv_err s) := by
  obtain ⟨hg,hg',hle,hl,ht⟩ := gridFloor_spec hs
  have he : L (gridFloor s)*delta_af_bound + T (gridFloor s)*a_tail_bound ≤ tail_curv_err s := by
    rw [tail_curv_err, ← hl, ← ht]
    exact add_le_add (mul_le_mul_of_nonneg_right (H.finite_curvature _ hg)
      ((norm_nonneg _).trans h.u1_le)) (mul_le_mul_of_nonneg_right (H.tail_curvature _ hg)
        ((norm_nonneg _).trans h.w1_le))
  rw [correctionR_eq, correctionH_eq]
  exact ⟨curv_mono (curv_neg (bare_curvature hg' (deltaLeft H z) (deltaRight H z)
    h.u1_le h.u2_le h.w1_le h.w2_le)) (Ici_subset_Ici.mpr hle) he,
    curv_mono (bare_curvature hg' (deltaRight H z) (deltaLeft H z)
      h.u2_le h.u1_le h.w2_le h.w1_le) (Ici_subset_Ici.mpr hle) he⟩

theorem remainderR_eq (p q : ℝ) (z : Blocks) : remainderR p q z = fun s =>
    target p q 5 2 hDamp s - bare (left z) (right z) hDamp s -
      C_abs * dual spectralPCLM hDamp hDamp hDamp_pos s := by
  funext s
  simp only [remainderR, JR_exact, difference, primal, side, scaledDirect, direct_P, sub_self,
    show weight 0 s = 1 by simp [weight]]
  ring

theorem remainderH_eq (p q : ℝ) (z : Blocks) : remainderH p q z = fun s =>
    target p q (-6) (-3) hDamp s + bare (right z) (left z) hDamp s -
      C_abs * dual spectralPCLM hDamp hDamp hDamp_pos s := by
  funext s
  simp only [remainderH, JH_exact, difference, dualTarget, side, scaledDirect, direct_P, sub_self,
    show weight 0 s = 1 by simp [weight]]
  ring

theorem remainder_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z)
    {s M : ℝ} (hg : s ∈ levels) (hs : 1 ≤ s)
    (hm : physCurvature p q s + (finiteColumn s * 51 +
      LJMod36AtomicCert.tailColumn s * (38/10^9)) + C_abs * Vhat s ≤ M) :
    CurvatureBound (remainderR p q z) (Ici s) M ∧ CurvatureBound (remainderH p q z) (Ici s) M := by
  have h₁ := h.finite_norm.1
  have h₂ := h.finite_norm.2
  have hw₁ := h.w1_le.trans lj_mod36_tail_and_finite_error_certified.1.le
  have hw₂ := h.w2_le.trans lj_mod36_tail_and_finite_error_certified.1.le
  have he : physCurvature p q s + (L s * 51 + T s * (38/10^9)) + |C_abs| * Vhat s ≤ M := by
    rw [abs_of_pos (by norm_num [C_abs] : 0 < C_abs)]
    refine le_trans ?_ hm
    gcongr
    · exact H.finite_curvature _ hg
    · exact H.tail_curvature _ hg
  have hb := curv_mul C_abs (P_dual_curvature s)
  have hp := zero_lt_one.trans_le hs
  rw [remainderR_eq, remainderH_eq]
  exact ⟨curv_mono (curv_sub (curv_sub
    (target_curvature p q (i := 5) (j := 2) (by decide) (by decide) hp)
    (bare_curvature (Or.inr hs) (left z) (right z) h₁ h₂ hw₁ hw₂)) hb) (Subset.refl _) he,
    curv_mono (curv_sub (curv_sum
      (target_curvature p q (i := -6) (j := -3) (by decide) (by decide) hp)
      (bare_curvature (Or.inr hs) (right z) (left z) h₂ h₁ hw₂ hw₁)) hb) (Subset.refl _) he⟩

theorem first_remainder_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z) :
    CurvatureBound (remainderR p q z) (Ici (29/2)) firstTailRemainder ∧
    CurvatureBound (remainderH p q z) (Ici (29/2)) firstTailRemainder := by
  apply remainder_curvature h (by simp [levels]) (by norm_num)
  have ha := H.first_barrier
  norm_num [finiteColumn, LJMod36AtomicCert.tailColumn, firstTailRemainder, C_abs]
  linarith [H.first_target]

theorem last_remainder_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z) :
    CurvatureBound (remainderR p q z) (Ici 23) lastTailRemainder ∧
    CurvatureBound (remainderH p q z) (Ici 23) lastTailRemainder := by
  apply remainder_curvature h (by simp [levels]) (by norm_num)
  have ha := H.last_barrier
  norm_num [finiteColumn, LJMod36AtomicCert.tailColumn, lastTailRemainder, C_abs]
  linarith [H.last_target]

theorem JR_exact_profile (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 < s) :
    JR_exact p q z s = weight hDamp s * (V_short_profile p q s -
      rawPairProfile (left z) (right z) (-C_abs) C_abs s) := by
  rw [JR_exact, difference, primal, target_eq, V_short_moments p q hs, mul_sub, rawPairProfile_side]

theorem JH_exact_profile (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 ≤ s) :
    JH_exact p q z s = weight hDamp s * (W_short_profile p q s +
      rawPairProfile (right z) (left z) C_abs (-C_abs) s) := by
  rw [JH_exact, difference, dualTarget, target_eq, W_short_moments p q hs,
    ← rawPairProfile_side, neg_neg]
  ring

theorem raw_hermite_nodes {z : Blocks} (h : Solves p q z) (m : Node) :
    let f := rawPairProfile (left z) (right z) (-C_abs) C_abs
    let g := rawPairProfile (right z) (left z) C_abs (-C_abs)
    let s := radius m
    (f s = V_short_profile p q s ∧ deriv f s = deriv (V_short_profile p q) s) ∧
    (g s = -W_short_profile p q s ∧ deriv g s = -deriv (W_short_profile p q) s) := by
  let f := rawPairProfile (left z) (right z) (-C_abs) C_abs
  let g := rawPairProfile (right z) (left z) C_abs (-C_abs)
  have hs := radius_pos m
  have hf : DifferentiableAt ℝ f (radius m) :=
    (rawPairProfile_smooth _ _ _ _ (n := 1)).differentiable (by decide) _
  have hg : DifferentiableAt ℝ g (radius m) :=
    (rawPairProfile_smooth _ _ _ _ (n := 1)).differentiable (by decide) _
  obtain ⟨h₁,h₂⟩ := exact_primal_hermite_nodes h m
  obtain ⟨h₃,h₄⟩ := exact_dual_hermite_nodes h m
  have he₁ : V_short_profile p q =ᶠ[𝓝 (radius m)] fun s => damp hDamp s * JR_exact p q z s + f s := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [JR_exact_profile _ _ _ ht, ← mul_assoc, mul_comm (damp _ _), weight_cancel, one_mul]
    exact sub_add_cancel _ _ |>.symm
  have he₂ : W_short_profile p q =ᶠ[𝓝 (radius m)] fun s => damp hDamp s * JH_exact p q z s - g s := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [JH_exact_profile _ _ _ (mem_Ioi.mp ht).le, ← mul_assoc, mul_comm (damp _ _), weight_cancel, one_mul]
    exact add_sub_cancel_right _ _ |>.symm
  have hc : DifferentiableAt ℝ (damp hDamp) (radius m) := by unfold damp; fun_prop
  change JR_exact p q z (radius m) = 0 at h₁
  change deriv (JR_exact p q z) (radius m) = 0 at h₂
  change JH_exact p q z (radius m) = 0 at h₃
  change deriv (JH_exact p q z) (radius m) = 0 at h₄
  have hR := JR_differentiable p q z hs
  have hH := JH_differentiable p q z hs
  change (f _ = _ ∧ deriv f _ = _) ∧ (g _ = _ ∧ deriv g _ = _)
  rw [he₁.eq_of_nhds, he₂.eq_of_nhds, he₁.deriv_eq, he₂.deriv_eq,
    deriv_fun_add (hc.fun_mul hR) hf, deriv_fun_sub (hc.fun_mul hH) hg,
    deriv_fun_mul hc hR, deriv_fun_mul hc hH, h₁, h₂, h₃, h₄]
  simp

theorem weightedMoment_nat (v : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    weightedMoment v n s = Real.exp ((Real.pi*v-cScale)*s) * vs n (cScale*s) := by
  rw [weightedMoment, moment_nat n (mul_pos cScale_pos hs), weight, ← mul_assoc,
    ← Real.exp_add, sub_mul, sub_eq_add_neg]

theorem weightedMoment_neg (v : ℝ) (n : ℕ) (s : ℝ) :
    weightedMoment v (-(n:ℤ)) s =
      Real.exp ((Real.pi*v-cScale)*s) * scaledExpInt n (cScale*s) := by
  rw [weightedMoment, moment_neg, weight, ← mul_assoc, ← Real.exp_add, sub_mul, sub_eq_add_neg]

theorem negativeMoment_continuous {n : ℤ} (hn : n < -1) :
    ContinuousOn (moment n) (Ici 0) := by
  refine continuousOn_of_dominated (F := fun x t : ℝ => t^n * Real.exp (-x*t))
    (μ := volume.restrict (Ioi 1)) (bound := fun t => t ^ (n:ℝ))
    (fun _ _ => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast hn : (n:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)) (Eventually.of_forall fun _ => by fun_prop)
  intro x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_intCast]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht'.le))

theorem W_short_continuous (p q : ℝ) : ContinuousOn (W_short_profile p q) (Ici 0) := by
  have h (n : ℤ) (hn : n < -1) :
      ContinuousOn (fun s => moment n (cScale*s)) (Ici 0) :=
    (negativeMoment_continuous hn).comp (by fun_prop) (fun _ hx => mul_nonneg cScale_pos.le hx)
  exact ((continuousOn_const.mul (h (-6) (by decide))).sub
    (continuousOn_const.mul (h (-3) (by decide)))).congr (fun _ hs => W_short_moments p q hs)

theorem JH_exact_continuous (p q : ℝ) (z : Blocks) : ContinuousOn (JH_exact p q z) (Ici 0) := by
  have hc := (rawPairProfile_smooth (right z) (left z) C_abs (-C_abs) (n := 1)).continuous
  exact ((show ContinuousOn (weight hDamp) (Ici 0) by unfold weight; fun_prop).mul
    ((W_short_continuous p q).add hc.continuousOn)).congr (fun _ hs => JH_exact_profile p q z hs)

theorem correction_hermite_of_lt_25 {H : OperatorCertHypotheses p q} {z : Blocks}
    (h : Certified H z) (m : Node) (hm : m.val < 25) :
    (correctionR H z m.val = 0 ∧ deriv (correctionR H z) m.val = 0) ∧
    (correctionH H z m.val = 0 ∧ deriv (correctionH H z) m.val = 0) := by
  obtain ⟨i,hi⟩ := not_not.mp (mt (tail_iff_not_finite m).mpr (not_le_of_gt hm))
  rw [show m = fNode i from Subtype.ext hi.symm]
  exact correction_hermite_nodes h i

/-- At a tail node the omitted equations appear as the negative reference jet. -/
theorem correction_node_residual {H : OperatorCertHypotheses p q} {z : Blocks}
    (h : Certified H z) (m : Node) :
    (correctionR H z m.val = -JR_fin H m.val ∧
      deriv (correctionR H z) m.val = -deriv (JR_fin H) m.val) ∧
    (correctionH H z m.val = -JH_fin H m.val ∧
      deriv (correctionH H z) m.val = -deriv (JH_fin H) m.val) := by
  have hs : 0 < (m.val:ℝ) := radius_pos m
  have hp := exact_primal_hermite_nodes h.solves m
  have hd := exact_dual_hermite_nodes h.solves m
  have hR : DifferentiableAt ℝ (JR_fin H) _ := JR_differentiable _ _ _ hs
  have hH : DifferentiableAt ℝ (JH_fin H) _ := JH_differentiable _ _ _ hs
  unfold correctionR correctionH
  simp only [deriv_fun_sub (JR_differentiable _ _ _ hs) hR,
    deriv_fun_sub (JH_differentiable _ _ _ hs) hH, hp.1, hp.2, hd.1, hd.2, zero_sub, and_self]

end LJMod36Operators
end
