module

public import FormalChemResearch.MoharMedians.Extensions.NonProjectivePlaneCore

@[expose] public section

open Matrix Unitary
open scoped BigOperators

namespace FormalChemResearch.MoharMedians

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

section Graph

noncomputable def rowDefect (d : ℕ) (v : V) : ℝ :=
  ((d : ℝ) - G.degree v) + ∑ w, (defectMatrix G d v w : ℝ) ^ 2

theorem rowDefect_nonneg {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (v : V) :
    0 ≤ rowDefect G d v := by
  exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast hdeg v))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem one_le_rowDefect_of_entry {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    {v w : V} (h : defectMatrix G d v w ≠ 0) : 1 ≤ rowDefect G d v := by
  have h₁ : (1 : ℝ) ≤ (defectMatrix G d v w : ℝ) ^ 2 := by
    exact_mod_cast (show (1 : ℤ) ≤ defectMatrix G d v w ^ 2 from by
      have hh := sq_pos_of_ne_zero h
      omega)
  exact h₁.trans ((Finset.single_le_sum (fun j _ => sq_nonneg (defectMatrix G d v j : ℝ))
    (Finset.mem_univ w)).trans (le_add_of_nonneg_left
      (sub_nonneg.mpr (by exact_mod_cast hdeg v))))

theorem one_le_rowDefect_of_degree {d : ℕ} {v : V} (h : G.degree v < d) :
    1 ≤ rowDefect G d v := by
  have hh : (G.degree v : ℝ) + 1 ≤ d := by exact_mod_cast h
  exact (show (1 : ℝ) ≤ d - G.degree v by linarith).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem connected_defect_bound [Nonempty V] (hconn : G.Connected) {d : ℕ}
    (hnozero : (∀ v, G.degree v = d) → defectMatrix G d ≠ 0) (hdeg : ∀ v, G.degree v ≤ d) :
    (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤ ∑ v, rowDefect G d v := by
  have hB : (1 : ℝ) ≤ projectivePlaneBallBound d := by
    exact_mod_cast (show 1 ≤ projectivePlaneBallBound d by
      unfold projectivePlaneBallBound
      omega)
  by_cases hsmall : Fintype.card V ≤ projectivePlaneBallBound d
  · have hcount : (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤ 1 :=
      (div_le_one (by linarith)).mpr (by exact_mod_cast hsmall)
    apply hcount.trans
    suffices ∃ v, 1 ≤ rowDefect G d v from by
      obtain ⟨v, hv⟩ := this
      exact hv.trans (Finset.single_le_sum (fun j _ => rowDefect_nonneg G hdeg j)
        (Finset.mem_univ v))
    by_cases hreg : ∀ v, G.degree v = d
    · have hn := hnozero hreg
      obtain ⟨v, w, h⟩ : ∃ v w, defectMatrix G d v w ≠ 0 := by
        by_contra! he
        exact hn (Matrix.ext fun v w => he v w)
      exact ⟨v, one_le_rowDefect_of_entry G hdeg h⟩
    · push Not at hreg
      obtain ⟨v, hv⟩ := hreg
      exact ⟨v, one_le_rowDefect_of_degree G (lt_of_le_of_ne (hdeg v) hv)⟩
  · calc
      _ ≤ (Fintype.card V : ℝ) := div_le_self (by positivity) hB
      _ = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
        obtain ⟨w, hw⟩ := defectMatrix_row_nonzero_of_large G hconn hdeg (lt_of_not_ge hsmall) v
        exact one_le_rowDefect_of_entry G hdeg hw

set_option linter.style.haveILetI false in
theorem defect_bound {d : ℕ} (hd : 3 ≤ d) (hplane : ¬HasProjectivePlane (d - 1))
    (hdeg : ∀ v, G.degree v ≤ d) :
    (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤ ∑ v, rowDefect G d v := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI componentFintype (C : G.ConnectedComponent) : Fintype C :=
    @Subtype.fintype V (fun w => w ∈ C.supp) (fun a => Classical.propDecidable _) inferInstance
  let e : (Σ C : G.ConnectedComponent, C.supp) ≃ V :=
    Equiv.sigmaFiberEquiv G.connectedComponentMk
  have hrow (C : G.ConnectedComponent) (v : C) :
      rowDefect (G.induce C.supp) d v = rowDefect G d v.val := by
    have hclosed {u w : V} (hu : u ∈ C.supp) (haw : G.Adj u w) : w ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp hu haw
    have hdegree := degree_induce_of_closed G C.supp hclosed v
    change (d - ((G.induce C.supp).degree v : ℝ)) +
      (∑ w : C, (defectMatrix (G.induce C.supp) d v w : ℝ) ^ 2) = _
    simp only [hdegree, rowDefect, defectMatrix_induce_of_closed G C.supp hclosed]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter (fun w => w ∈ C.supp))
      (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
      (fun w => (defectMatrix G d v.val w : ℝ) ^ 2)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w _ hw
    have hn : G.connectedComponentMk v.val ≠ G.connectedComponentMk w := by
      intro he
      apply hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm.trans v.property⟩
    simp [defectMatrix_other_component G d hn]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (C : G.ConnectedComponent) _ => by
    have : Nonempty C := C.nonempty_supp.to_subtype
    exact connected_defect_bound (G.induce C.supp) C.connected_toSimpleGraph
      (fun hreg hz => hplane ((regular_defectMatrix_zero (G.induce C.supp)
        C.connected_toSimpleGraph hd hreg hz).1))
      (fun v : C => by
        exact (degree_induce_of_closed G C.supp
          (fun hu ha => C.mem_supp_of_adj_mem_supp hu ha) v).trans_le (hdeg v.val)))
  simp only [hrow, ← Finset.sum_div, ← Nat.cast_sum, ← Fintype.card_sigma] at hsum
  rw [Fintype.card_congr e] at hsum
  rw [← e.sum_comp (rowDefect G d)]
  change _ ≤ ∑ x : (Σ C : G.ConnectedComponent, C.supp), rowDefect G d x.2.val
  rwa [Fintype.sum_sigma]

theorem sum_defect_spectral (d : ℕ) :
    (∑ v, ∑ w, (defectMatrix G d v w : ℝ) ^ 2) =
      ∑ v, (projectivePlaneGapPolynomial d (adjacencyEigenvalue G v)) ^ 2 := by
  let f : Matrix V V ℤ →+* Matrix V V ℝ := (Int.castRingHom ℝ).mapMatrix
  let R := f (defectMatrix G d)
  let A := G.adjMatrix ℝ
  have hA : f (G.adjMatrix ℤ) = A := by
    ext i j
    by_cases h : G.Adj i j <;> simp [f, A, SimpleGraph.adjMatrix_apply, h]
  have hsmul (z : ℤ) : f (z • (1 : Matrix V V ℤ)) = (z : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    change ((z • (1 : Matrix V V ℤ) : Matrix V V ℤ) i j : ℝ) =
      ((z : ℝ) • (1 : Matrix V V ℝ) : Matrix V V ℝ) i j
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split <;> simp
  have hR : R = (A ^ 2 - ((d : ℝ) - 1) • 1) * (A ^ 2 - (d : ℝ) ^ 2 • 1) := by
    simp only [R, defectMatrix, map_mul, map_sub, map_pow, hA, hsmul, Int.cast_sub,
      Int.cast_natCast, Int.cast_one, Int.cast_pow]
  have ht : Rᵀ = R := by
    have htA : Aᵀ = A := G.transpose_adjMatrix
    rw [hR]
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_pow, htA]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    rw [mul_comm ((d : ℝ) ^ 2)]
    abel_nf
    simp
  have htrace : (∑ v, ∑ w, (defectMatrix G d v w : ℝ) ^ 2) = (R ^ 2).trace := by
    simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    have hs : R w v = R v w := congrFun (congrFun ht v) w
    rw [hs]
    rfl
  rw [htrace]
  let U := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvectorUnitary
  let D := Matrix.diagonal (adjacencyEigenvalue G)
  let T := conjStarAlgAut ℝ _ U
  have hspec : A = T D := by
    unfold A T D U adjacencyEigenvalue
    simpa using (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).spectral_theorem
  have hh : R = T (Matrix.diagonal (projectivePlaneGapPolynomial d ∘ adjacencyEigenvalue G)) := by
    have hmap : T ((D ^ 2 - ((d : ℝ) - 1) • 1) * (D ^ 2 - (d : ℝ) ^ 2 • 1)) = R := by
      rw [hR, hspec]
      simp only [map_mul, map_sub, map_pow, map_smul, map_one]
    rw [← hmap]
    congr 1
    have hdiag (r : ℝ) : D ^ 2 - r • (1 : Matrix V V ℝ) =
        Matrix.diagonal (fun i => adjacencyEigenvalue G i ^ 2 - r) := by
      dsimp only [D]
      rw [Matrix.diagonal_pow]
      ext i j
      by_cases he : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, Pi.pow_apply]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ he,
          Matrix.one_apply_ne he, smul_zero, sub_zero]
    rw [hdiag, hdiag, Matrix.diagonal_mul_diagonal]
    rfl
  rw [hh, ← map_pow]
  dsimp only [T]
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def]

theorem sum_rowDefect (d : ℕ) :
    (∑ v, rowDefect G d v) = ((d : ℝ) * Fintype.card V - ∑ i, adjacencyEigenvalue G i ^ 2) +
      ∑ i, projectivePlaneGapPolynomial d (adjacencyEigenvalue G i) ^ 2 := by
  simp only [rowDefect, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sum_defect_spectral, ← sum_eigenvalue_sq,
    mul_comm (Fintype.card V : ℝ)]

-- In the nonbipartite case the cube has trace 13 · 4 modulo three,
-- whereas the finite-field trace identity forces its trace to vanish.
theorem d4_regular_defectMatrix_ne_zero [Nonempty V] (hconn : G.Connected)
    (hbip : ¬G.IsBipartite) (hreg : ∀ v, G.degree v = 4) :
    defectMatrix G 4 ≠ 0 := by
  intro hz
  obtain ⟨hn, hs⟩ := (regular_defectMatrix_zero G hconn (by decide : 3 ≤ 4) hreg hz).2.resolve_left hbip
  have hn' : Fintype.card V = 13 := hn
  let f : Matrix V V ℤ →+* Matrix V V (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix
  have hf : f (G.adjMatrix ℤ) = G.adjMatrix (ZMod 3) := by
    ext i j
    by_cases he : G.Adj i j <;> simp [f, SimpleGraph.adjMatrix_apply, he]
  let J : Matrix V V (ZMod 3) := Matrix.of (fun _ _ => 1)
  have hs' : G.adjMatrix (ZMod 3) ^ 2 = J := by
    rw [← hf, ← map_pow, hs]
    ext i j
    change (((((4 : ℤ) - 1) • 1 + Matrix.of (fun _ _ => 1) : Matrix V V ℤ) i j) :
      ZMod 3) = 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply]
    split <;> decide
  have ht : (G.adjMatrix (ZMod 3) ^ 3).trace = 0 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [ZMod.trace_pow_card]
    simp
  rw [pow_succ', hs'] at ht
  have hdiag (i : V) : (G.adjMatrix (ZMod 3) * J) i i = 4 := by
    rw [G.adjMatrix_mul_apply]
    simp only [J, Matrix.of_apply, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      hreg, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have he : (G.adjMatrix (ZMod 3) * J).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ, hn']
    exact (by decide : (13 : ℕ) • (4 : ZMod 3) = 1)
  rw [he] at ht
  exact one_ne_zero ht

/-- The combined degree deficit and squared spectral defect, per vertex. -/
theorem projectivePlane_spectral_defect [Nonempty V] {d : ℕ} (hd : 3 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d) :
    1 / (projectivePlaneBallBound d : ℝ) ≤
      (d - (∑ i, adjacencyEigenvalue G i ^ 2) / Fintype.card V) +
        (∑ i, (projectivePlaneGapPolynomial d (adjacencyEigenvalue G i)) ^ 2) / Fintype.card V := by
  have h := defect_bound G hd hplane hdeg
  rw [sum_rowDefect] at h
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have h' := (div_le_div_iff_of_pos_right hn).mpr h
  rw [div_div, mul_comm (projectivePlaneBallBound d : ℝ), ← div_div, div_self hn.ne',
    add_div, sub_div, mul_div_cancel_right₀ _ hn.ne'] at h'
  exact h'


end Graph


section Quartic

noncomputable def quartic (D s x : ℝ) : ℝ :=
  (D + 2 * s ^ 2 / (D + 2 * s) - x) * (x + s) ^ 2 * (x + D)

noncomputable def penalizedQuartic (D s x : ℝ) : ℝ :=
  quartic D s x - projectivePlaneGapPolynomial D x ^ 2 / (4 * D ^ 4)

theorem quartic_scaled (D s x : ℝ) (ha : D + 2 * s ≠ 0) :
    (D + 2 * s) * quartic D s x =
      (D ^ 2 + 2 * D * s + 2 * s ^ 2 - (D + 2 * s) * x) * (x + s) ^ 2 * (x + D) := by
  unfold quartic
  field_simp

theorem quartic_endpoints {D s x : ℝ} (hd : 0 < D) (hs : 0 ≤ s) :
    quartic D s x - quartic D s D = (x - s) * (D - x) *
      (x ^ 2 + ((D + s) * (D + 4 * s) * x +
        s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2)) / (D + 2 * s)) := by
  have ha : 0 < D + 2 * s := by linarith
  apply (mul_right_inj' ha.ne').mp
  rw [mul_sub, quartic_scaled _ _ _ ha.ne', quartic_scaled _ _ _ ha.ne']
  field_simp
  ring

theorem penalized_nonneg {D s x : ℝ} (hd : 0 < D) (hs : 0 ≤ s)
    (hsd : s ≤ D) (hs2 : s ^ 2 = D - 1) (hx : |x| ≤ D) :
    0 ≤ penalizedQuartic D s x := by
  have ⟨hl, hr⟩ := abs_le.mp hx
  let a := (x - s) ^ 2 * (D ^ 2 - x ^ 2)
  let b := (D - x) * (x + s) ^ 2 * (x + D)
  have ha : a ≤ 4 * D ^ 4 := by
    have h₁ : (x - s) ^ 2 ≤ 4 * D ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * D - (x - s) by linarith)
        (show 0 ≤ 2 * D + (x - s) by linarith)]
    have h₂ : 0 ≤ D ^ 2 - x ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ D - x by linarith) (show 0 ≤ D + x by linarith)]
    calc
      a ≤ (4 * D ^ 2) * (D ^ 2 - x ^ 2) := mul_le_mul_of_nonneg_right h₁ h₂
      _ ≤ (4 * D ^ 2) * D ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (by positivity)
      _ = _ := by ring
  have hb : 0 ≤ b := by
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have hP : projectivePlaneGapPolynomial D x ^ 2 = a * b := by
    unfold projectivePlaneGapPolynomial
    rw [← hs2]
    dsimp [a, b]
    ring
  have hf : b ≤ quartic D s x := by
    have hh : 0 ≤ 2 * s ^ 2 / (D + 2 * s) * (x + s) ^ 2 * (x + D) := by
      have : 0 ≤ x + D := by linarith
      positivity
    unfold quartic
    dsimp [b]
    linarith only [hh]
  unfold penalizedQuartic
  rw [sub_nonneg, hP, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right ha hb).trans (by
    rw [mul_comm (4 * D ^ 4)]
    exact mul_le_mul_of_nonneg_right hf (by positivity))

theorem penalized_above_endpoint {D s x : ℝ} (hd : 0 < D) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = D - 1) (hl : s ≤ x) (hr : x ≤ D) :
    quartic D s D ≤ penalizedQuartic D s x := by
  have hx : 0 ≤ x := hs.trans hl
  have hxs : 0 ≤ x - s := sub_nonneg.mpr hl
  have hdx : 0 ≤ D - x := sub_nonneg.mpr hr
  let a := (x - s) * (D - x)
  let b := x * (D + x)
  have ha : 0 ≤ a := mul_nonneg hxs hdx
  have hb : 0 ≤ b := mul_nonneg hx (by positivity)
  have hP : projectivePlaneGapPolynomial D x ^ 2 = a ^ 2 * (x + s) ^ 2 * (D + x) ^ 2 := by
    unfold projectivePlaneGapPolynomial
    rw [← hs2]
    dsimp [a]
    ring
  have h₁ : (x + s) ^ 2 ≤ 4 * x ^ 2 := by
    nlinarith [mul_nonneg hxs (show 0 ≤ 3 * x + s by positivity)]
  have h₂ : a * b ≤ D ^ 4 := by
    have hdx₂ : (D - x) * (D + x) ≤ D ^ 2 := by nlinarith [sq_nonneg x]
    calc
      a * b = (x - s) * x * ((D - x) * (D + x)) := by dsimp [a, b]; ring
      _ ≤ (x - s) * x * D ^ 2 := mul_le_mul_of_nonneg_left hdx₂ (mul_nonneg hxs hx)
      _ ≤ D * D * D ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h₃ : a * b ≤ quartic D s x - quartic D s D := by
    rw [quartic_endpoints hd hs]
    apply mul_le_mul_of_nonneg_left _ ha
    dsimp [b]
    have hden : 0 < D + 2 * s := by positivity
    have hnum : (x * D) * (D + 2 * s) ≤
        (D + s) * (D + 4 * s) * x + s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2) := by
      have hh : 0 ≤ (3 * D * s + 4 * s ^ 2) * x +
          s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2) := by positivity
      linarith only [hh]
    linarith only [(le_div_iff₀ hden).mpr hnum]
  have h₄ : projectivePlaneGapPolynomial D x ^ 2 ≤
      (quartic D s x - quartic D s D) * (4 * D ^ 4) := by
    calc
      _ = a ^ 2 * (x + s) ^ 2 * (D + x) ^ 2 := hP
      _ ≤ a ^ 2 * (4 * x ^ 2) * (D + x) ^ 2 := by gcongr
      _ = (a * b) * (4 * (a * b)) := by dsimp [b]; ring
      _ ≤ (a * b) * (4 * D ^ 4) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  have hh := (div_le_iff₀ (show 0 < 4 * D ^ 4 by positivity)).mpr h₄
  unfold penalizedQuartic
  linarith only [hh]

theorem penalized_lipschitz {D s x y : ℝ} (hd : 3 ≤ D) (hs : 0 ≤ s)
    (hsd : s ≤ D) (hx : |x| ≤ D) (hy : |y| ≤ D) :
    |penalizedQuartic D s x - penalizedQuartic D s y| ≤ 48 * D ^ 3 * |x - y| := by
  let a := D + 2 * s ^ 2 / (D + 2 * s)
  let P := projectivePlaneGapPolynomial D
  let p' (t : ℝ) := 2 * t * (t ^ 2 - D ^ 2) + (t ^ 2 - (D - 1)) * (2 * t)
  let f' (t : ℝ) := -(t + s) ^ 2 * (t + D) +
    (a - t) * (2 * (t + s)) * (t + D) + (a - t) * (t + s) ^ 2
  let g' (t : ℝ) := f' t - 2 * P t * p' t / (4 * D ^ 4)
  have hd0 : 0 < D := by linarith
  have ha₁ : D ≤ a := by
    dsimp [a]
    exact le_add_of_nonneg_right (by positivity)
  have ha₂ : a ≤ 2 * D := by
    have ha : 0 < D + 2 * s := by positivity
    have h : 2 * s ^ 2 / (D + 2 * s) ≤ D := (div_le_iff₀ ha).mpr (by
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hsd), sq_nonneg D])
    dsimp [a]
    linarith
  have hp (t : ℝ) : HasDerivAt P (p' t) t := by
    have h := (hasDerivAt_id t).pow 2
    convert (h.sub_const (D - 1)).mul (h.sub_const (D ^ 2)) using 1
    · rfl
    · norm_num [p', id]
  have hf (t : ℝ) : HasDerivAt (quartic D s) (f' t) t := by
    have h := hasDerivAt_id t
    convert ((h.const_sub a).mul ((h.add_const s).pow 2)).mul (h.add_const D) using 1
    · rfl
    · norm_num [f', id]
      ring
  have hg (t : ℝ) : HasDerivAt (penalizedQuartic D s) (g' t) t := by
    convert (hf t).sub (((hp t).pow 2).div_const (4 * D ^ 4)) using 1
    · rfl
    · simp [g', mul_assoc]
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (-D) D) : ‖g' t‖ ≤ 48 * D ^ 3 := by
    have ht' : |t| ≤ D := abs_le.mpr ht
    have ht2 : t ^ 2 ≤ D ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ D - t from sub_nonneg.mpr ht.2)
        (show 0 ≤ D + t by linarith [ht.1])]
    have hA : |a - t| ≤ 3 * D := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hS : |t + s| ≤ 2 * D := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hD : |t + D| ≤ 2 * D := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hQ : |t ^ 2 - (D - 1)| ≤ D ^ 2 := by
      have hq : D - 1 ≤ D ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ D - 1 by linarith) hd0.le]
      exact abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith⟩
    have hE : |t ^ 2 - D ^ 2| ≤ D ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith [sq_nonneg D]⟩
    have hP : |P t| ≤ D ^ 4 := by
      unfold P projectivePlaneGapPolynomial
      rw [abs_mul]
      calc
        _ ≤ D ^ 2 * D ^ 2 := mul_le_mul hQ hE (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hp' : |p' t| ≤ 4 * D ^ 3 := by
      calc
        _ ≤ |2 * t * (t ^ 2 - D ^ 2)| + |(t ^ 2 - (D - 1)) * (2 * t)| :=
          abs_add_le ..
        _ ≤ 2 * D * D ^ 2 + D ^ 2 * (2 * D) := by
          simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          gcongr
        _ = _ := by ring
    have hf' : |f' t| ≤ 44 * D ^ 3 := by
      calc
        _ ≤ |-(t + s) ^ 2 * (t + D)| +
            |(a - t) * (2 * (t + s)) * (t + D)| + |(a - t) * (t + s) ^ 2| :=
          (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
        _ ≤ (2 * D) ^ 2 * (2 * D) + 3 * D * (2 * (2 * D)) * (2 * D) +
            3 * D * (2 * D) ^ 2 := by
          simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          gcongr
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |f' t| + |2 * P t * p' t / (4 * D ^ 4)| := by
        change |f' t - 2 * P t * p' t / (4 * D ^ 4)| ≤ _
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (f' t) (-(2 * P t * p' t / (4 * D ^ 4)))
      _ ≤ 44 * D ^ 3 + 2 * D ^ 4 * (4 * D ^ 3) / (4 * D ^ 4) := by
        simp only [abs_div, abs_mul, abs_pow, abs_of_pos hd0,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
        gcongr
      _ ≤ _ := by
        have h : 2 * D ^ 4 * (4 * D ^ 3) / (4 * D ^ 4) = 2 * D ^ 3 := by
          field_simp
        rw [h]
        nlinarith [show 0 ≤ D ^ 3 by positivity]
  have h := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) hbound (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using h

open Classical in
theorem penalized_tail_count {V : Type*} [Fintype V] [Nonempty V]
    {d : ℕ} (hd : 4 ≤ d) (x : V → ℝ) (habs : ∀ i, |x i| ≤ d)
    (h₁ : ∑ i, x i = 0) (h₂ : ∑ i, x i ^ 2 ≤ (d : ℝ) * Fintype.card V)
    (h₃ : 0 ≤ ∑ i, x i ^ 3)
    (h₄ : ∑ i, ((4 * (d : ℝ) - 1) * x i ^ 2 - x i ^ 4) ≤
      2 * (d : ℝ) ^ 2 * Fintype.card V)
    (hdef : (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤
      ((d : ℝ) * Fintype.card V - ∑ i, x i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial d (x i) ^ 2) :
    2 * Fintype.card {i // Real.sqrt ((d : ℝ) - 1) - projectivePlaneGap d ≤ x i} <
      Fintype.card V := by
  let D : ℝ := d
  let B : ℝ := projectivePlaneBallBound d
  let M : ℝ := 4 * D ^ 4
  let L : ℝ := 48 * D ^ 3
  let s := Real.sqrt (D - 1)
  let F := quartic D s D
  let δ := projectivePlaneGap d
  let g := penalizedQuartic D s
  let n : ℝ := Fintype.card V
  have hd' : 4 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hB : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast (show 1 ≤ projectivePlaneBallBound d by unfold projectivePlaneBallBound; omega)
  have hD : 0 < D := by linarith
  have hM : 1 ≤ M := by
    dsimp [M]
    nlinarith [show (1 : ℝ) ^ 4 ≤ D ^ 4 from pow_le_pow_left₀ zero_le_one (by linarith) _]
  have hL : 0 < L := by dsimp [L]; positivity
  have hBM : 1 ≤ B * M := by
    simpa only [one_mul] using mul_le_mul hB hM zero_le_one (by linarith : 0 ≤ B)
  have hBMpos : 0 < B * M := by linarith
  have hδ : L * δ = 1 / (B * M) := by
    change L * (1 / (B * M * L)) = _
    field_simp
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hsd : s ≤ D := by
    by_contra! h
    nlinarith [mul_pos (show 0 < s + D by positivity) (sub_pos.mpr h),
      mul_nonneg hD.le (show 0 ≤ D - 1 by linarith)]
  let a := D + 2 * s
  let b := D ^ 2 + 2 * D * s + 2 * s ^ 2
  let C := D * (D - 3)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hD.le (show 0 ≤ D - 4 by linarith)]
  have hc3 : b - a ^ 2 ≤ 0 := by
    dsimp [b, a]
    nlinarith [mul_nonneg hD.le hs, sq_nonneg s]
  have hC : D ^ 2 + s ^ 2 - (4 * D - 1) = C := by dsimp [C]; linarith
  have hvalue : a * F / 2 = a * (2 * D ^ 2) + a * C * D + b * s ^ 2 * D := by
    rw [← hC]
    dsimp only [F, a]
    rw [quartic_scaled _ _ _ ha.ne']
    dsimp [C, b]
    linear_combination (D * (D - 1) * (D + 2 * s)) * hs2
  have hF : 1 ≤ F := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    dsimp only [a, F]
    rw [quartic_scaled _ _ _ ha.ne']
    have he : D ^ 2 + 2 * D * s + 2 * s ^ 2 - (D + 2 * s) * D = 2 * s ^ 2 := by ring
    rw [he]
    have hprod : (2 : ℝ) * 1 * 1 * (D + D) ≤ 2 * s ^ 2 * (D + s) ^ 2 * (D + D) := by
      gcongr
      · linarith
      · nlinarith [sq_nonneg (D + s - 1)]
    linarith
  have hsumF : (∑ i, quartic D s (x i)) ≤ F / 2 * n - C * (D * n - ∑ i, x i ^ 2) := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    rw [Finset.mul_sum]
    have hexp (t : ℝ) : a * quartic D s t =
        a * ((4 * D - 1) * t ^ 2 - t ^ 4) + a * C * t ^ 2 + (b - a ^ 2) * t ^ 3 +
          (b * (2 * D * s + s ^ 2) - a * D * s ^ 2) * t + b * s ^ 2 * D := by
      dsimp only [a]
      rw [quartic_scaled _ _ _ ha.ne', ← hC]
      dsimp [b]
      ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      h₁, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero]
    have hm := mul_le_mul_of_nonneg_left h₄ ha.le
    change a * (∑ i, ((4 * D - 1) * x i ^ 2 - x i ^ 4)) ≤ a * (2 * D ^ 2 * n) at hm
    have hcube := mul_nonpos_of_nonpos_of_nonneg hc3 h₃
    have hcalc : a * (F / 2 * n - C * (D * n - ∑ i, x i ^ 2)) =
        a * (2 * D ^ 2 * n) + a * C * (∑ i, x i ^ 2) + b * s ^ 2 * D * n := by
      linear_combination n * hvalue
    rw [hcalc]
    dsimp only [n] at *
    linarith only [hm, hcube]
  have hsumG : (∑ i, g (x i)) ≤ F / 2 * n - n / (B * M) := by
    have hn2 : 0 ≤ D * n - ∑ i, x i ^ 2 := sub_nonneg.mpr h₂
    have hcM : 1 ≤ C * M := by
      simpa only [one_mul] using mul_le_mul hc hM zero_le_one (by linarith : 0 ≤ C)
    have hdef' : n / B ≤ C * M * (D * n - ∑ i, x i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial D (x i) ^ 2 := by
      refine hdef.trans (add_le_add_left ?_ _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcM hn2
    have hpen' := (div_le_div_iff_of_pos_right (show 0 < M by linarith)).mpr hdef'
    rw [div_div, add_div] at hpen'
    have he (t : ℝ) : C * M * t / M = C * t := by
      rw [mul_right_comm, mul_div_cancel_right₀ _ (show M ≠ 0 by linarith)]
    rw [he] at hpen'
    change (∑ i, (quartic D s (x i) - projectivePlaneGapPolynomial D (x i) ^ 2 / M)) ≤ _
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    linarith only [hsumF, hpen']
  let T := Finset.univ.filter (fun i => s - δ ≤ x i)
  by_contra! hbad
  have hcount : n ≤ 2 * (T.card : ℝ) := by
    dsimp only [n]
    exact_mod_cast (show Fintype.card V ≤ 2 * T.card by
      simpa only [T, Fintype.card_subtype] using hbad)
  have hFδ : 0 ≤ F - L * δ := by
    rw [hδ]
    linarith [(div_le_one hBMpos).mpr hBM]
  have hpoint (i : V) : (if s - δ ≤ x i then F - L * δ else 0) ≤ g (x i) := by
    split_ifs with h
    · by_cases hi : s ≤ x i
      · have htop := penalized_above_endpoint hD hs hs2 hi (abs_le.mp (habs i)).2
        have hp : 0 ≤ 1 / (B * M) := by positivity
        rw [hδ]
        change _ ≤ penalizedQuartic D s (x i)
        linarith
      · have htail := penalized_lipschitz (show 3 ≤ D by linarith) hs hsd (habs i)
          (by simpa [abs_of_nonneg hs] using hsd : |s| ≤ D)
        have he : g s = F := by
          have hz : projectivePlaneGapPolynomial D s = 0 := by
            simp [projectivePlaneGapPolynomial, hs2]
          have he := quartic_endpoints (x := s) hD hs
          simp only [sub_self, zero_mul] at he
          simp [g, penalizedQuartic, hz, sub_eq_zero.mp he, F]
        have ha' : |x i - s| ≤ δ := by rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]; linarith
        change |g (x i) - g s| ≤ L * |x i - s| at htail
        rw [he] at htail
        linarith [(abs_le.mp htail).1, mul_le_mul_of_nonneg_left ha' hL.le]
    · exact penalized_nonneg hD hs hsd hs2 (habs i)
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hlow
  change (T.card : ℝ) * (F - L * δ) ≤ _ at hlow
  have hmass := mul_le_mul_of_nonneg_right hcount hFδ
  have hcalc : n * (L * δ) = n / (B * M) := by rw [hδ, mul_one_div]
  have hpos : 0 < n / (B * M) := div_pos hn hBMpos
  linarith only [hsumG, hlow, hmass, hcalc, hpos]

end Quartic


section Medians

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nonempty V] in
theorem defect_bound_for_spectrum {d : ℕ} (hd : 3 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d) :
    (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤
      ((d : ℝ) * Fintype.card V - ∑ i, adjacencyEigenvalue G i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial d (adjacencyEigenvalue G i) ^ 2 := by
  simpa only [sum_rowDefect] using defect_bound G hd hplane hdeg

theorem upper_median_lt_of_tail_count (t : ℝ)
    (ht : 2 * Fintype.card {i // t ≤ adjacencyEigenvalue G i} < Fintype.card V) :
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ < t := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let mid : Fin n := ⟨(n - 1) / 2, by omega⟩
  change (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀ mid < t
  by_contra! h
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : Fin ((n - 1) / 2 + 1)) : {j // t ≤ adjacencyEigenvalue G j} :=
    ⟨reorder ⟨i.val, by have := i.isLt; omega⟩, by
      change t ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact h.trans ((Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀_antitone (by
        change i.val ≤ (n - 1) / 2
        have := i.isLt
        omega))⟩
  have hcount := Fintype.card_le_of_injective f (fun a b he => by
    have hh := congrArg (fun i : Fin n => i.val) (reorder.injective (congrArg Subtype.val he))
    exact Fin.ext hh)
  rw [Fintype.card_fin] at hcount
  change 2 * Fintype.card {i // t ≤ adjacencyEigenvalue G i} < n at ht
  omega

theorem lower_median_gt_of_tail_count (t : ℝ)
    (ht : 2 * Fintype.card {i // adjacencyEigenvalue G i ≤ t} < Fintype.card V) :
    t < (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let mid : Fin n := ⟨n / 2, by omega⟩
  change t < (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀ mid
  by_contra! h
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : Fin (n - n / 2)) : {j // adjacencyEigenvalue G j ≤ t} :=
    ⟨reorder ⟨n / 2 + i.val, by have := i.isLt; omega⟩, by
      change (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀ (reorder.symm (reorder _)) ≤ t
      rw [Equiv.symm_apply_apply]
      exact ((Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀_antitone (by
        change n / 2 ≤ n / 2 + i.val
        omega)).trans h⟩
  have hcount := Fintype.card_le_of_injective f (fun a b he => by
    have hh := congrArg Fin.val (reorder.injective (congrArg Subtype.val he))
    change n / 2 + a.val = n / 2 + b.val at hh
    exact Fin.ext (by omega))
  rw [Fintype.card_fin] at hcount
  change 2 * Fintype.card {i // adjacencyEigenvalue G i ≤ t} < n at ht
  omega

/-- A uniform strict upper-median gap at degrees with no projective plane. -/
theorem mohar_non_pp_upper_gap {d : ℕ} (hd : 4 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d) :
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt ((d : ℝ) - 1) - projectivePlaneGap d := by
  apply upper_median_lt_of_tail_count
  exact penalized_tail_count hd (adjacencyEigenvalue G) (abs_eigenvalue_le G hdeg)
    (sum_eigenvalue G) (sum_eigenvalue_sq_le G hdeg) (sum_eigenvalue_cube_nonneg G)
    (sum_eigenvalue_moment_bound G d) (defect_bound_for_spectrum G (by omega) hplane hdeg)

/-- The strict lower-median gap when the graph has zero cubic trace. -/
theorem mohar_non_pp_triangle_free_lower_gap {d : ℕ} (hd : 4 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d)
    (htriangle : (G.adjMatrix ℝ ^ 3).trace = 0) :
    -Real.sqrt ((d : ℝ) - 1) + projectivePlaneGap d <
      (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  apply lower_median_gt_of_tail_count
  have hc : (∑ i, adjacencyEigenvalue G i ^ 3) = 0 := (trace_adj_pow_eq G 3).symm.trans htriangle
  have hs₂ (i : V) : (-adjacencyEigenvalue G i) ^ 2 = adjacencyEigenvalue G i ^ 2 := by ring
  have hs₃ (i : V) : (-adjacencyEigenvalue G i) ^ 3 = -(adjacencyEigenvalue G i ^ 3) := by ring
  have hs₄ (i : V) : (-adjacencyEigenvalue G i) ^ 4 = adjacencyEigenvalue G i ^ 4 := by ring
  have hp (i : V) : projectivePlaneGapPolynomial d (-adjacencyEigenvalue G i) =
      projectivePlaneGapPolynomial d (adjacencyEigenvalue G i) := by
    simp only [projectivePlaneGapPolynomial, hs₂ i]
  have ht := penalized_tail_count hd (fun i => -adjacencyEigenvalue G i)
    (fun i => by simpa only [abs_neg] using abs_eigenvalue_le G hdeg i)
    (by simp [Finset.sum_neg_distrib, sum_eigenvalue G])
    (by simpa only [hs₂] using sum_eigenvalue_sq_le G hdeg)
    (by simp [hs₃, Finset.sum_neg_distrib, hc])
    (by simpa only [hs₂, hs₄] using sum_eigenvalue_moment_bound G d)
    (by simpa only [hs₂, hp] using defect_bound_for_spectrum G (by omega) hplane hdeg)
  have he (i : V) : Real.sqrt ((d : ℝ) - 1) - projectivePlaneGap d ≤ -adjacencyEigenvalue G i ↔
      adjacencyEigenvalue G i ≤ -Real.sqrt ((d : ℝ) - 1) + projectivePlaneGap d :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  simpa only [he] using ht

/-- The degree-four gap on connected nonbipartite graphs. -/
theorem mohar_d4_connected_nonbipartite_upper_gap (hconn : G.Connected)
    (hbip : ¬G.IsBipartite) (hdeg : ∀ v, G.degree v ≤ 4) :
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt 3 - 1 / 166723584 := by
  have h := connected_defect_bound G hconn (d4_regular_defectMatrix_ne_zero G hconn hbip) hdeg
  have hdef : (Fintype.card V : ℝ) / projectivePlaneBallBound 4 ≤
      (4 * (Fintype.card V : ℝ) - ∑ i, adjacencyEigenvalue G i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial 4 (adjacencyEigenvalue G i) ^ 2 := by
    simpa only [sum_rowDefect, Nat.cast_ofNat] using h
  have ht := penalized_tail_count (d := 4) (by decide) (adjacencyEigenvalue G) (abs_eigenvalue_le G hdeg)
    (sum_eigenvalue G) (sum_eigenvalue_sq_le G hdeg) (sum_eigenvalue_cube_nonneg G)
    (sum_eigenvalue_moment_bound G 4) (by simpa only [Nat.cast_ofNat] using hdef)
  have hm := upper_median_lt_of_tail_count G _ ht
  simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num,
    show projectivePlaneGap 4 = 1 / 166723584 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using hm

theorem mohar_d7_upper_gap (hdeg : ∀ v, G.degree v ≤ 7) :
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt 6 - 1 / 47752317312 := by
  simpa only [Nat.cast_ofNat, show (7 : ℝ) - 1 = 6 by norm_num,
    show projectivePlaneGap 7 = 1 / 47752317312 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_upper_gap G (d := 7) (by decide) not_hasProjectivePlane_six hdeg)

theorem mohar_d7_triangle_free_lower_gap (hdeg : ∀ v, G.degree v ≤ 7)
    (htriangle : (G.adjMatrix ℝ ^ 3).trace = 0) :
    -Real.sqrt 6 + 1 / 47752317312 <
      (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  simpa only [Nat.cast_ofNat, show (7 : ℝ) - 1 = 6 by norm_num,
    show projectivePlaneGap 7 = 1 / 47752317312 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_triangle_free_lower_gap G (d := 7) (by decide)
      not_hasProjectivePlane_six hdeg htriangle)

theorem mohar_d11_upper_gap (hplane : ¬HasProjectivePlane 10) (hdeg : ∀ v, G.degree v ≤ 11) :
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt 10 - 1 / 4572158008704 := by
  simpa only [Nat.cast_ofNat, show (11 : ℝ) - 1 = 10 by norm_num,
    show projectivePlaneGap 11 = 1 / 4572158008704 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_upper_gap G (d := 11) (by decide) hplane hdeg)

theorem mohar_d11_triangle_free_lower_gap (hplane : ¬HasProjectivePlane 10)
    (hdeg : ∀ v, G.degree v ≤ 11) (htriangle : (G.adjMatrix ℝ ^ 3).trace = 0) :
    -Real.sqrt 10 + 1 / 4572158008704 <
      (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  simpa only [Nat.cast_ofNat, show (11 : ℝ) - 1 = 10 by norm_num,
    show projectivePlaneGap 11 = 1 / 4572158008704 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_triangle_free_lower_gap G (d := 11) (by decide) hplane hdeg htriangle)

end Medians

end FormalChemResearch.MoharMedians
