module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Monotonicity

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {B D A : Mat 3}

theorem shifted_det (D : Mat 3) (t : ℝ) :
    (D + t • (1 : Mat 3)).det = D.det +
      (t : ℂ) * (minor D 0 1 + minor D 0 2 + minor D 1 2) +
      (t : ℂ)^2 * (D 0 0 + D 1 1 + D 2 2) + (t : ℂ)^3 := by
  simp [det_fin_three,minor,Complex.real_smul]
  ring

theorem minor_nonneg (hb : B.PosSemidef) (i j : Fin 3) : 0 ≤ minor B i j := by
  have h := (hb.submatrix ![i,j]).det_nonneg
  rw [det_fin_two] at h
  exact h

theorem psd_from_det (hb : B.PosSemidef) (hd : D.IsHermitian) (h : SameData B D)
    (hdet : 0 ≤ D.det.re) : D.PosSemidef := by
  rw [hd.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra! hi
  let t := -hd.eigenvalues i
  have ht : 0 < t := neg_pos.mpr hi
  have em := hd.eigenvalues_mem_spectrum_real i
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one] at em
  have hn : (D + t • (1 : Mat 3)).det = 0 := by
    by_contra he
    apply em
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
    simpa [t,sub_eq_add_neg,add_comm] using hu.neg
  have hm : 0 ≤ (minor D 0 1 + minor D 0 2 + minor D 1 2).re := by
    rw [← minor_same hb.isHermitian hd h 0 1 (by decide),← minor_same hb.isHermitian hd h 0 2 (by decide),
      ← minor_same hb.isHermitian hd h 1 2 (by decide)]
    exact (Complex.nonneg_iff.mp (add_nonneg (add_nonneg (minor_nonneg hb _ _) (minor_nonneg hb _ _))
      (minor_nonneg hb _ _))).1
  have ha : 0 ≤ (D 0 0 + D 1 1 + D 2 2).re := by
    rw [← h.diag,← h.diag,← h.diag]
    exact (Complex.nonneg_iff.mp (add_nonneg (add_nonneg hb.diag_nonneg hb.diag_nonneg)
      hb.diag_nonneg)).1
  rw [shifted_det,← Complex.ofReal_pow,← Complex.ofReal_pow] at hn
  have e := congrArg Complex.re hn
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,zero_re] at e hm ha
  linarith [mul_nonneg ht.le hm,mul_nonneg (sq_nonneg t) ha,pow_pos ht 3]

def radius (B : Mat 3) := ‖B 0 1‖ * ‖B 1 2‖ * ‖B 0 2‖

def floorValue (B : Mat 3) := max (-radius B) ((sigma B - diagProd B)/2)

theorem triple_abs (hb : B.PosSemidef) : |triple B| ≤ radius B := by
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul,norm_mul,← hb.isHermitian.apply 2 0,star_def,norm_conj]
  rfl

theorem floor_bound (hb : B.PosSemidef) : floorValue B ≤ triple B := by
  apply max_le (abs_le.mp (triple_abs hb)).1
  have e := (Complex.nonneg_iff.mp hb.det_nonneg).1
  rw [determinant_real hb.isHermitian] at e
  linarith

theorem SameData.floor (h : SameData B D) : floorValue B = floorValue D := by
  simp only [floorValue,radius,sigma,diagProd,h.diag,Complex.norm_def,
    h.off 0 1 (by decide),h.off 0 2 (by decide),h.off 1 2 (by decide)]

theorem phase_choice {s r y : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (h : |y| ≤ s*r) :
    ∃ z : ℂ, ‖z‖ = r ∧ s*z.re = y := by
  by_cases hz : s = 0
  · subst s
    simp at h
    exact ⟨r,by simp [abs_of_nonneg hr],by simp [h]⟩
  have hp := hs.lt_of_ne (Ne.symm hz)
  have ht : |y/s| ≤ r := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact h
  have hu : 0 ≤ r^2 - (y/s)^2 := sub_nonneg.mpr (sq_le_sq.mpr (ht.trans (le_abs_self _)))
  refine ⟨⟨y/s,Real.sqrt (r^2-(y/s)^2)⟩,?_,mul_div_cancel₀ _ hz⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) hr,Complex.sq_norm,Complex.normSq_apply]
  dsimp
  nlinarith [Real.sq_sqrt hu]

theorem hermitian_rep (hb : B.PosSemidef) (z : ℂ) : (representative B z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [representative,hb.isHermitian.apply]

def Boundary (B : Mat 3) := B.det = 0 ∨ triple B = -radius B

theorem attain (hb : B.PosSemidef) :
    ∃ D : Mat 3, D.PosSemidef ∧ SameData B D ∧ Boundary D ∧ triple D = floorValue B := by
  have h : |floorValue B| ≤ radius B :=
    abs_le.mpr ⟨le_max_left _ _,(floor_bound hb).trans (abs_le.mp (triple_abs hb)).2⟩
  obtain ⟨z,hz,e⟩ := phase_choice (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) h
  let D := representative B z
  have hh : D.IsHermitian := hermitian_rep hb _
  have hs : SameData B D := representative_data B hz
  have he : triple D = floorValue B := (triple_rep B z).trans e
  have hmax : triple D = max (-radius D) ((sigma D - diagProd D)/2) := he.trans hs.floor
  have hd : D.PosSemidef := by
    apply psd_from_det hb hh hs
    rw [determinant_real hh,hmax]
    linarith [le_max_right (-radius D) ((sigma D - diagProd D)/2)]
  refine ⟨D,hd,hs,?_,he⟩
  rcases le_total (-radius D) ((sigma D - diagProd D)/2) with hle|hle
  · left
    apply Complex.ext
    · rw [determinant_real hh,hmax,max_eq_right hle,zero_re]
      ring
    · exact (Complex.nonneg_iff.mp hd.det_nonneg).2.symm
  · exact Or.inr (hmax.trans (max_eq_left hle))

theorem defect_min_at_boundary {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hb : B.PosSemidef) :
    ∃ D : Mat 3, D.PosSemidef ∧ SameData B D ∧ Boundary D ∧ triple D = floorValue B ∧
      ∀ C : Mat 3, C.PosSemidef → SameData B C → ∀ n m : ℕ, 1 ≤ m →
      average (diagReal x) D n m -
        ((diagReal (fun i => x i ^ ((n:ℝ)/m)) * D)^m).trace.re ≤
      average (diagReal x) C n m -
        ((diagReal (fun i => x i ^ ((n:ℝ)/m)) * C)^m).trace.re := by
  obtain ⟨D,hd,hs,he,ht⟩ := attain hb
  refine ⟨D,hd,hs,he,ht,?_⟩
  intro C hc hg n m hm
  exact defect_monotone_reTriple hx hc hd (hg.compare hs)
    ((ht.trans hg.floor).le.trans (floor_bound hc)) n m hm

theorem defect_min_at_boundary_inBasis (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ D : Mat 3, D.PosSemidef ∧ SameData (rotate ha B) (rotate ha D) ∧ Boundary (rotate ha D) ∧
      triple (rotate ha D) = floorValue (rotate ha B) ∧
      ∀ C : Mat 3, C.PosSemidef → SameData (rotate ha B) (rotate ha C) → ∀ n m : ℕ, 1 ≤ m →
        average A D n m - ((A^((n:ℝ)/m)*D)^m).trace.re ≤
        average A C n m - ((A^((n:ℝ)/m)*C)^m).trace.re := by
  obtain ⟨E,he,hs,hbnd,ht⟩ := attain (rotate_psd ha hb)
  let D := (rotate ha).symm E
  have hd : D.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact map_nonneg (rotate ha).symm he.nonneg
  have ed : rotate ha D = E := (rotate ha).apply_symm_apply E
  refine ⟨D,hd,by rw [ed]; exact hs,by rw [ed]; exact hbnd,by rw [ed]; exact ht,?_⟩
  intro C hc hg n m hm
  apply defect_monotone_inBasis ha hc hd _ _ n m hm
  · rw [ed]
    exact hg.compare hs
  · rw [ed,ht,hg.floor]
    exact floor_bound (rotate_psd ha hc)

end
end FormalChemResearch.RefinedBMV.PhaseOrder
