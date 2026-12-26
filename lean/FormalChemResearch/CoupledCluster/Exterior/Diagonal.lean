module

public import FormalChemResearch.CoupledCluster.Exterior.Weyl

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
theorem ker_sq_eq_ker_of_iSup_eigenspace_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (htop : ⨆ μ : ℂ, f.eigenspace μ = ⊤) :
    ∀ μ : ℂ, ∀ v : V, ((f - μ • (1 : Module.End ℂ V)) ^ 2) v = 0 →
      (f - μ • (1 : Module.End ℂ V)) v = 0 := by
  intro μ v hv
  have hmem : v ∈ ⨆ lam : ℂ, f.eigenspace lam := htop ▸ Submodule.mem_top
  obtain ⟨m, hm, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  have happ (k : ℕ) (lam : ℂ) (x : V) (hx : x ∈ f.eigenspace lam) :
      ((f - μ • (1 : Module.End ℂ V)) ^ k) x = (lam - μ) ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
        Module.End.mem_eigenspace_iff.mp hx, LinearMap.smul_apply, one_apply_eq_self,
        ← sub_smul, smul_smul, pow_succ]
  have hsum_k (k : ℕ) :
      ((f - μ • (1 : Module.End ℂ V)) ^ k) (m.sum fun _ x => x) =
        m.sum fun lam x => (lam - μ) ^ k • x := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun lam _ => happ k lam (m lam) (hm lam)
  rw [hsum_k 2] at hv
  have hsum1 := hsum_k 1
  rw [pow_one] at hsum1
  rw [hsum1]
  have hind := f.eigenspaces_iSupIndep
  have hcomp : ∀ lam : ℂ, (lam - μ) ^ 2 • m lam = 0 := by
    intro lam
    have hsum_all : (lam - μ) ^ 2 • m lam +
        ∑ l ∈ m.support.erase lam, (l - μ) ^ 2 • m l = 0 := by
      by_cases hmem_s : lam ∈ m.support
      · rw [← hv, Finsupp.sum]
        exact Finset.add_sum_erase m.support (fun l => (l - μ) ^ 2 • m l) hmem_s
      · rw [Finsupp.notMem_support_iff.mp hmem_s, smul_zero, zero_add,
          Finset.erase_eq_of_notMem hmem_s, ← hv, Finsupp.sum]
    have hmem1 : (lam - μ) ^ 2 • m lam ∈ f.eigenspace lam :=
      Submodule.smul_mem _ _ (hm lam)
    have hmem2 : ∑ l ∈ m.support.erase lam, (l - μ) ^ 2 • m l ∈
        ⨆ l ∈ ({lam}ᶜ : Set ℂ), f.eigenspace l := by
      refine Submodule.sum_mem _ fun l hl => ?_
      have hne : l ≠ lam := Finset.ne_of_mem_erase hl
      exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hne (Submodule.smul_mem _ _ (hm l)))
    have hdisj : Disjoint (f.eigenspace lam) (⨆ l ∈ ({lam}ᶜ : Set ℂ), f.eigenspace l) :=
      hind.disjoint_biSup (show lam ∉ ({lam}ᶜ : Set ℂ) by simp)
    have hneg : (lam - μ) ^ 2 • m lam = -(∑ l ∈ m.support.erase lam, (l - μ) ^ 2 • m l) :=
      eq_neg_of_add_eq_zero_left hsum_all
    have hboth : (lam - μ) ^ 2 • m lam ∈ f.eigenspace lam ⊓ ⨆ l ∈ ({lam}ᶜ : Set ℂ), f.eigenspace l :=
      ⟨hmem1, hneg ▸ Submodule.neg_mem _ hmem2⟩
    rw [hdisj.eq_bot] at hboth
    exact hboth
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun lam _ => ?_
  have h2 := hcomp lam
  rcases smul_eq_zero.mp h2 with hsq | hm0
  · rw [pow_one, sq_eq_zero_iff.mp hsq, zero_smul]
  · rw [hm0, smul_zero]

/-- **Jordan-block contradiction**: if `dWedge2 H` is diagonalizable over `ℂ`, then `H`
itself has no height-2 generalized eigenvectors and is therefore diagonalizable over `ℂ`. -/
theorem sl8_eigenspaces_span_top_of_dWedge2_diag (H : Mat8 ℂ)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤) :
    ⨆ μ : ℂ, Module.End.eigenspace H.mulVecLin μ = ⊤ := by
  have hd_ker := ker_sq_eq_ker_of_iSup_eigenspace_eq_top (dWedge2 H).mulVecLin hdiag
  apply iSup_eigenspace_eq_top_of_ker_sq_eq_ker H.mulVecLin
  intro lam w hw
  by_contra hv_ne
  set v : Fin 8 → ℂ := (H.mulVecLin - lam • (1 : Module.End ℂ (Fin 8 → ℂ))) w
  have hHv : H *ᵥ v = lam • v := by
    have h0 : (H.mulVecLin - lam • (1 : Module.End ℂ (Fin 8 → ℂ))) v = 0 := by
      simpa [sq, v] using hw
    simpa [LinearMap.sub_apply, sub_eq_zero] using h0
  have hHw : H *ᵥ w = lam • w + v := by
    have : H *ᵥ w - lam • w = v := rfl
    exact eq_add_of_sub_eq' this
  let W : Submodule ℂ (Fin 8 → ℂ) := Submodule.span ℂ {v, w}
  have hvW : v ∈ W := Submodule.subset_span (Set.mem_insert v {w})
  have hwW : w ∈ W := Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton w))
  have hW_inv : ∀ x ∈ W, H.mulVecLin x ∈ W := by
    intro x hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun y1 y2 _ _ h1 h2 => by rw [map_add]; exact W.add_mem h1 h2)
      (fun c y _ hy => by rw [map_smul]; exact W.smul_mem c hy) hx
    rcases hy with hy1 | hy2
    · rw [hy1]; change H *ᵥ v ∈ W; rw [hHv]; exact W.smul_mem lam hvW
    · rw [Set.mem_singleton_iff.mp hy2]; change H *ᵥ w ∈ W; rw [hHw]
      exact W.add_mem (W.smul_mem lam hwW) hvW
  have hW_finrank : Module.finrank ℂ W ≤ 2 := by
    classical
    have hcard : ({v, w} : Set (Fin 8 → ℂ)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    exact (finrank_span_le_card ({v, w} : Set (Fin 8 → ℂ))).trans hcard
  have hQ_nontriv : Nontrivial ((Fin 8 → ℂ) ⧸ W) := by
    rw [← Module.finrank_pos_iff (R := ℂ)]
    have hadd := Submodule.finrank_quotient_add_finrank W
    have h8 : Module.finrank ℂ (Fin 8 → ℂ) = 8 := Module.finrank_fin_fun ℂ
    omega
  let Hbar : Module.End ℂ ((Fin 8 → ℂ) ⧸ W) :=
    Submodule.mapQ W W H.mulVecLin (fun x hx => hW_inv x hx)
  obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue Hbar
  obtain ⟨ubar, hubar_eig⟩ := hmu.exists_hasEigenvector
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W ubar
  have hu_notW : u ∉ W := fun huW => hubar_eig.2 ((Submodule.Quotient.mk_eq_zero W).mpr huW)
  have hHu_sub : H *ᵥ u - mu • u ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero W]
    have h1 : Hbar (Submodule.Quotient.mk u) = mu • Submodule.Quotient.mk u :=
      Module.End.mem_eigenspace_iff.mp hubar_eig.1
    change Submodule.Quotient.mk (H *ᵥ u - mu • u) = 0
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero]
    exact h1
  have hmem_span2 {z : Fin 8 → ℂ} (hz : z ∈ W) : ∃ a b : ℂ, z = a • v + b • w := by
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨a, b, hab⟩ := hz
    exact ⟨a, b, hab.symm⟩
  obtain ⟨a, b, hHu_eq⟩ := hmem_span2 hHu_sub
  have hHu : H *ᵥ u = mu • u + a • v + b • w := by
    calc
      H *ᵥ u = mu • u + (H *ᵥ u - mu • u) := by abel
      _ = mu • u + (a • v + b • w) := by rw [hHu_eq]
      _ = mu • u + a • v + b • w := by abel
  have hT (c : ℂ) (x y : Fin 8 → ℂ) :
      ((dWedge2 H).mulVecLin - c • (1 : Module.End ℂ (Fin 28 → ℂ))) (wedge2Vec x y) =
        wedge2Vec (H *ᵥ x) y + wedge2Vec x (H *ᵥ y) - c • wedge2Vec x y := by
    simp [LinearMap.sub_apply, dWedge2_mulVec_wedge2Vec]
  by_cases hml : mu = lam
  · subst hml
    have hTvw : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
        (wedge2Vec v w) = 0 := by
      rw [hT, hHv, hHw, wedge2Vec_smul_left, wedge2Vec_add_right, wedge2Vec_smul_right,
        wedge2Vec_self, add_zero, ← add_smul, two_mul, sub_self]
    have hvw_ne : wedge2Vec v w ≠ 0 := by
      apply wedge2Vec_ne_zero_of_not_mem_span hv_ne
      intro c hc
      have : H *ᵥ w = mu • w := by rw [hc, Matrix.mulVec_smul, hHv, smul_comm]
      rw [hHw] at this
      exact hv_ne (by linear_combination this)
    by_cases hb0 : b = 0
    · have hTvu : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
          (wedge2Vec v u) = 0 := by
        rw [hT, hHv, hHu, hb0, zero_smul, add_zero, wedge2Vec_smul_left, wedge2Vec_add_right,
          wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_self, smul_zero, add_zero,
          ← add_smul, two_mul, sub_self]
      have hTwu : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
          (wedge2Vec w u) = wedge2Vec v (u - a • w) := by
        rw [hT, hHw, hHu, hb0, zero_smul, add_zero, wedge2Vec_add_left, wedge2Vec_smul_left,
          wedge2Vec_add_right, wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_sub_right,
          wedge2Vec_smul_right, wedge2Vec_swap v w, smul_neg]
        ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hsq0 : (((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ))) ^ 2)
          (wedge2Vec w u) = 0 := by
        rw [sq, mul_apply_eq_comp, hTwu, wedge2Vec_sub_right, wedge2Vec_smul_right,
          map_sub, map_smul, hTvu, hTvw, smul_zero, sub_self]
      have h10 := hd_ker (2 * mu) (wedge2Vec w u) hsq0
      rw [hTwu] at h10
      apply wedge2Vec_ne_zero_of_not_mem_span hv_ne (y := u - a • w)
      · intro c hc
        apply hu_notW
        have : u = c • v + a • w := by linear_combination hc
        rw [this]
        exact W.add_mem (W.smul_mem c hvW) (W.smul_mem a hwW)
      · exact h10
    · have hTvu : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
          (wedge2Vec v u) = b • wedge2Vec v w := by
        rw [hT, hHv, hHu, wedge2Vec_smul_left, wedge2Vec_add_right, wedge2Vec_add_right,
          wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_self,
          smul_zero, add_zero]
        ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsq0 : (((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ))) ^ 2)
          (wedge2Vec v u) = 0 := by
        rw [sq, mul_apply_eq_comp, hTvu, map_smul, hTvw, smul_zero]
      have h10 := hd_ker (2 * mu) (wedge2Vec v u) hsq0
      rw [hTvu] at h10
      exact (smul_eq_zero.mp h10).elim hb0 hvw_ne
  · have hdiff : lam - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hml)
    let c1 : ℂ := (a * (lam - mu) - b) / (lam - mu) ^ 2
    let c2 : ℂ := b / (lam - mu)
    let u' : Fin 8 → ℂ := u - (c1 • v + c2 • w)
    have hHu' : H *ᵥ u' = mu • u' := by
      simp only [u', Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hHu, hHv, hHw]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1, c2]
      field_simp [hdiff]
      ring
    have hTvu' : ((dWedge2 H).mulVecLin - (lam + mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
        (wedge2Vec v u') = 0 := by
      rw [hT, hHv, hHu', wedge2Vec_smul_left, wedge2Vec_smul_right, ← add_smul, sub_self]
    have hTwu' : ((dWedge2 H).mulVecLin - (lam + mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
        (wedge2Vec w u') = wedge2Vec v u' := by
      rw [hT, hHw, hHu', wedge2Vec_add_left, wedge2Vec_smul_left, wedge2Vec_smul_right]
      ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq0 : (((dWedge2 H).mulVecLin - (lam + mu) • (1 : Module.End ℂ (Fin 28 → ℂ))) ^ 2)
        (wedge2Vec w u') = 0 := by
      rw [sq, mul_apply_eq_comp, hTwu', hTvu']
    have h10 := hd_ker (lam + mu) (wedge2Vec w u') hsq0
    rw [hTwu'] at h10
    apply wedge2Vec_ne_zero_of_not_mem_span hv_ne (y := u')
    · intro c hc
      apply hu_notW
      have : u = (c + c1) • v + c2 • w := by
        calc
          u = u' + (c1 • v + c2 • w) := by simp [u']
          _ = c • v + (c1 • v + c2 • w) := by rw [hc]
          _ = (c + c1) • v + c2 • w := by rw [add_smul]; abel
      rw [this]
      exact W.add_mem (W.smul_mem _ hvW) (W.smul_mem _ hwW)
    · exact h10

/-- Extract an `SL_8(C)`-conjugating matrix from a spanning set of eigenvectors. -/
theorem sl8_diag_of_dWedge2_diag (H : Mat8 ℂ) (hHtr : H.trace = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤) :
    ∃ (g : Mat8 ℂ) (d : Fin 8 → ℂ),
      g.det = 1 ∧ (∑ a, d a = 0) ∧ g * H * g⁻¹ = diagonal d := by
  have htop := sl8_eigenspaces_span_top_of_dWedge2_diag H hdiag
  let S : Set (Fin 8 → ℂ) := ⋃ μ : ℂ, (Module.End.eigenspace H.mulVecLin μ : Set (Fin 8 → ℂ))
  have hSspan : Submodule.span ℂ S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa [Submodule.span_coe_eq_restrictScalars] using htop
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ S
  have hBtop : Submodule.span ℂ B = ⊤ := by rw [hBspan, hSspan]
  let b : Module.Basis B ℂ (Fin 8 → ℂ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact le_of_eq hBtop.symm)
  have hBfin : Finite B := Module.Finite.finite_basis b
  let _ : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = 8 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun ℂ] at h1
    exact h1.symm
  let e : Fin 8 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let v : Fin 8 → (Fin 8 → ℂ) := fun j => (e j).1
  have hv_eig : ∀ j : Fin 8, ∃ μ : ℂ, H *ᵥ v j = μ • v j := by
    intro j
    have hmem : v j ∈ S := hBS (e j).2
    rw [Set.mem_iUnion] at hmem
    obtain ⟨μ, hμ⟩ := hmem
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp hμ⟩
  choose d hd using hv_eig
  let P : Mat8 ℂ := Matrix.of fun i j => v j i
  have hP_li : LinearIndependent ℂ P.col := by
    have hcol : P.col = fun j => b (e j) := by
      funext j i; simp [P, Matrix.col_apply, v, b]
    rw [hcol]
    exact b.linearIndependent.comp e e.injective
  have hP_unit : IsUnit P := (Matrix.linearIndependent_col_iff_isUnit (A := P)).mp hP_li
  have hP_det : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero
  let Q : Mat8 ℂ := P * diagonal (fun j => if j = 0 then P.det⁻¹ else 1)
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ j : Fin 8, if j = 0 then P.det⁻¹ else (1 : ℂ)) = P.det⁻¹ := by
      rw [Finset.prod_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hprod, mul_inv_cancel₀ hP_det]
  have hHQ : H * Q = Q * diagonal d := by
    have hHP : H * P = P * diagonal d := by
      ext i j
      rw [Matrix.mul_diagonal]
      have := congrFun (hd j) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, mul_comm (d j)] using this
    calc
      H * Q = (H * P) * diagonal (fun j => if j = 0 then P.det⁻¹ else 1) := by
        simp only [Q, Matrix.mul_assoc]
      _ = P * diagonal d * diagonal (fun j => if j = 0 then P.det⁻¹ else 1) := by rw [hHP]
      _ = Q * diagonal d := by
        simp only [Q, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 2; ext j; ring
  let g : Mat8 ℂ := Q⁻¹
  have hg_det : g.det = 1 := by rw [Matrix.det_nonsing_inv, hQ_det, Ring.inverse_one]
  have hginv : g⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q (hQ_det ▸ isUnit_one)
  have hconj : g * H * g⁻¹ = diagonal d := by
    rw [hginv, Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Q (hQ_det ▸ isUnit_one), Matrix.one_mul]
  have hd_sum : ∑ a, d a = 0 := by
    have htr := congrArg Matrix.trace hconj
    rw [Matrix.trace_diagonal, Matrix.trace_mul_cycle, hginv,
      Matrix.mul_nonsing_inv Q (hQ_det ▸ isUnit_one), Matrix.one_mul, hHtr] at htr
    exact htr.symm
  exact ⟨g, d, hg_det, hd_sum, hconj⟩

/-- Signed permutation matrix in `SL_8(C)` sorting rational diagonal entries in descending order. -/
theorem sl8_diag_descending_rat (H : Mat8 ℂ) (hHtr : H.trace = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤)
    (hrat : ∀ μ : ℂ, Module.End.HasEigenvalue (dWedge2 H).mulVecLin μ → ∃ k : ℤ, μ = (k : ℂ)) :
    ∃ (g : Mat8 ℂ) (h : Fin 8 → ℚ),
      g.det = 1 ∧ (∑ a, h a = 0) ∧ (∀ a b : Fin 8, a ≤ b → h b ≤ h a) ∧
      g * H * g⁻¹ = diagonal (fun a => (h a : ℂ)) := by
  obtain ⟨g0, d, hg0_det, hd_sum, hconj0⟩ := sl8_diag_of_dWedge2_diag H hHtr hdiag
  have hpair_int (a b : Fin 8) (hab : a < b) : ∃ k : ℤ, d a + d b = (k : ℂ) := by
    have hexp : ∀ a b : Fin 8, a < b → ∃ p : Fin 28, lo p = a ∧ hi p = b := by decide +kernel
    obtain ⟨p, h1, h2⟩ := hexp a b hab
    let v0 : Fin 28 → ℂ := Pi.single p 1
    let v : Fin 28 → ℂ := wedge2 g0⁻¹ *ᵥ v0
    have hv_ne : v ≠ 0 := by
      intro hz
      have hw : wedge2 g0 * wedge2 g0⁻¹ = 1 := by
        rw [← wedge2_mul, Matrix.mul_nonsing_inv g0 (hg0_det ▸ isUnit_one), wedge2_one]
      have h1' : v0 = 0 := by
        calc
          v0 = (1 : Matrix (Fin 28) (Fin 28) ℂ) *ᵥ v0 := (Matrix.one_mulVec v0).symm
          _ = wedge2 g0 *ᵥ (wedge2 g0⁻¹ *ᵥ v0) := by rw [← hw, Matrix.mulVec_mulVec]
          _ = 0 := by change wedge2 g0 *ᵥ v = 0; rw [hz, Matrix.mulVec_zero]
      have := congrFun h1' p
      simp [v0] at this
    have heig : (dWedge2 H).mulVecLin v = (d a + d b) • v := by
      have hdw := dWedge2_conj g0 hg0_det H
      rw [hconj0, dWedge2_diagonal] at hdw
      have hdw' : dWedge2 H * wedge2 g0⁻¹ = wedge2 g0⁻¹ * diagonal (fun q => d (lo q) + d (hi q)) := by
        have hw : wedge2 g0⁻¹ * wedge2 g0 = 1 := by
          rw [← wedge2_mul, Matrix.nonsing_inv_mul g0 (hg0_det ▸ isUnit_one), wedge2_one]
        calc
          dWedge2 H * wedge2 g0⁻¹ = (wedge2 g0⁻¹ * wedge2 g0) * (dWedge2 H * wedge2 g0⁻¹) := by
            rw [hw, Matrix.one_mul]
          _ = wedge2 g0⁻¹ * (wedge2 g0 * dWedge2 H * wedge2 g0⁻¹) := by simp only [Matrix.mul_assoc]
          _ = wedge2 g0⁻¹ * diagonal (fun q => d (lo q) + d (hi q)) := by rw [hdw]
      have hv0 : (diagonal fun q => d (lo q) + d (hi q)) *ᵥ v0 = (d a + d b) • v0 := by
        funext i
        rw [Matrix.mulVec_diagonal]
        simp only [v0, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = p
        · subst hi; simp [h1, h2]
        · simp [hi]
      change dWedge2 H *ᵥ (wedge2 g0⁻¹ *ᵥ v0) = (d a + d b) • (wedge2 g0⁻¹ *ᵥ v0)
      rw [Matrix.mulVec_mulVec, hdw', ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_smul]
    have hhas : Module.End.HasEigenvalue (dWedge2 H).mulVecLin (d a + d b) :=
      Module.End.hasEigenvalue_iff.mpr (by
        intro hbot
        have hmem : v ∈ Module.End.eigenspace (dWedge2 H).mulVecLin (d a + d b) :=
          Module.End.mem_eigenspace_iff.mpr heig
        rw [hbot] at hmem
        exact hv_ne hmem)
    exact hrat _ hhas
  have hd_rat : ∀ a : Fin 8, ∃ q : ℚ, d a = (q : ℂ) := by
    intro a
    have hpair (x y : Fin 8) (hxy : x ≠ y) : ∃ k : ℤ, d x + d y = (k : ℂ) := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact hpair_int x y hlt
      · obtain ⟨k, hk⟩ := hpair_int y x hgt
        exact ⟨k, by rw [add_comm, hk]⟩
    have hex : ∃ b c : Fin 8, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
      have : ∀ a : Fin 8, ∃ b c : Fin 8, b ≠ a ∧ c ≠ a ∧ b ≠ c := by decide +kernel
      exact this a
    obtain ⟨b, c, hba, hca, hbc⟩ := hex
    obtain ⟨k1, hk1⟩ := hpair a b hba.symm
    obtain ⟨k2, hk2⟩ := hpair a c hca.symm
    obtain ⟨k3, hk3⟩ := hpair b c hbc
    refine ⟨((k1 + k2 - k3 : ℤ) : ℚ) / 2, ?_⟩
    push_cast
    linear_combination (hk1 + hk2 - hk3) / 2
  choose h0 hh0 using hd_rat
  have hh0_sum : ∑ a : Fin 8, h0 a = 0 := by
    have : ((∑ a : Fin 8, h0 a : ℚ) : ℂ) = 0 := by
      push_cast; simp_rw [← hh0]; exact hd_sum
    exact_mod_cast this
  let σ : Equiv.Perm (Fin 8) := Tuple.sort (fun a => OrderDual.toDual (h0 a))
  let h : Fin 8 → ℚ := h0 ∘ σ
  have hh_anti : ∀ a b : Fin 8, a ≤ b → h b ≤ h a := by
    intro a b hab
    exact Tuple.monotone_sort (fun x => OrderDual.toDual (h0 x)) hab
  have hh_sum : ∑ a : Fin 8, h a = 0 := by
    change ∑ a : Fin 8, h0 (σ a) = 0
    rw [Equiv.sum_comp σ h0]; exact hh0_sum
  let Pσ : Mat8 ℂ := (1 : Mat8 ℂ).submatrix σ id
  have hPσ_det : Pσ.det = (Equiv.Perm.sign σ : ℂ) := by
    dsimp only [Pσ]; rw [Matrix.det_permute, Matrix.det_one, mul_one]
  let sgn : ℂ := (Equiv.Perm.sign σ : ℂ)
  have hsgn_sq : sgn * sgn = 1 := by
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let Dsgn : Mat8 ℂ := diagonal (fun a => if a = 0 then sgn else 1)
  have hDsgn_det : Dsgn.det = sgn := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  let S : Mat8 ℂ := Dsgn * Pσ
  have hS_det : S.det = 1 := by rw [Matrix.det_mul, hDsgn_det, hPσ_det]; exact hsgn_sq
  have hS_conj : S * diagonal d * S⁻¹ = diagonal (fun a => (h a : ℂ)) := by
    let Qσ : Mat8 ℂ := (1 : Mat8 ℂ).submatrix σ.symm id
    have hP_inv : Pσ⁻¹ = Qσ := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp only [Pσ, Qσ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hD_inv : Dsgn⁻¹ = Dsgn := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; by_cases ha : a = 0 <;> simp [ha, hsgn_sq]
      · simp [hab]
    have hS_inv : S⁻¹ = Qσ * Dsgn := by
      rw [Matrix.mul_inv_rev, hP_inv, hD_inv]
    rw [hS_inv]
    have hP_diag : Pσ * diagonal d * Qσ = diagonal (d ∘ σ) := by
      ext i j
      simp only [Pσ, Qσ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    calc
      Dsgn * Pσ * diagonal d * (Qσ * Dsgn)
        = Dsgn * (Pσ * diagonal d * Qσ) * Dsgn := by
          simp only [Matrix.mul_assoc]
      _ = Dsgn * diagonal (d ∘ σ) * Dsgn := by rw [hP_diag]
      _ = diagonal (fun a => (h a : ℂ)) := by
          simp only [Dsgn, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            by_cases hi : i = 0
            · subst hi; simp [h, hh0]; linear_combination (h0 (σ 0) : ℂ) * hsgn_sq
            · simp [hi, h, hh0]
          · simp [hij]
  refine ⟨S * g0, h, by rw [Matrix.det_mul, hS_det, hg0_det, mul_one], hh_sum, hh_anti, ?_⟩
  rw [Matrix.mul_inv_rev]
  calc
    S * g0 * H * (g0⁻¹ * S⁻¹) = S * (g0 * H * g0⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S * diagonal d * S⁻¹ := by rw [hconj0]
    _ = diagonal (fun a => (h a : ℂ)) := hS_conj


end
end FormalChemResearch.CoupledCluster.Exterior.Lie
