module

public import FormalChemResearch.CoupledCluster.Exterior.Commutators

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
/-! ## Section 2: Finite-Dimensional Nilpotency and Step-1 Flag-Trace Telescoping -/

/-- The trace of any nilpotent endomorphism of a finite-dimensional complex space is zero. -/
theorem trace_eq_zero_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (N : Module.End ℂ V) (hN : IsNilpotent N) :
    LinearMap.trace ℂ V N = 0 := by
  obtain ⟨m, hm⟩ := hN
  induction hdim : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases hd0 : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hdim.trans hd0)
      have hN0 : N = 0 := Subsingleton.elim N 0
      rw [hN0, map_zero]
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (M := V)
        (hdim ▸ Nat.pos_of_ne_zero hd0)
      have hker_ne : LinearMap.ker N ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective N := LinearMap.ker_eq_bot.mp hbot
        have hinj_pow : ∀ r : ℕ, Function.Injective (N ^ r) := by
          intro r
          induction r with
          | zero => exact Function.injective_id
          | succ k ihk =>
            intro x y h
            exact ihk (hinj (by simpa [pow_succ', mul_apply_eq_comp] using h))
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have h0 : (N ^ m) v = (N ^ m) 0 := by rw [hm]; simp
        exact hv (hinj_pow m h0)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let L : Submodule ℂ V := Submodule.span ℂ {v}
      obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
      have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      have hW_dim : Module.finrank ℂ W < d := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hLW
        rw [hL_dim, hdim] at hsum
        omega
      let eLW : (L × W) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl L W hLW
      let pL : V →ₗ[ℂ] L := (LinearMap.fst ℂ L W).comp eLW.symm.toLinearMap
      let pW : V →ₗ[ℂ] W := (LinearMap.snd ℂ L W).comp eLW.symm.toLinearMap
      have hdecomp_all : ∀ x : V, (pL x : V) + (pW x : V) = x := fun x => eLW.apply_symm_apply x
      have hpW_self : ∀ w : W, pW w.1 = w := fun w => by
        have h1 : eLW.symm w.1 = (0, w) := by
          apply eLW.injective
          rw [eLW.apply_symm_apply]
          change (w : V) = (0 : V) + (w : V)
          rw [zero_add]
        simp [pW, h1]
      let N_W : Module.End ℂ W := pW.comp (N.comp W.subtype)
      have hNW_pow : ∀ k : ℕ, ∀ w : W, (N_W ^ k) w = pW ((N ^ k) w.1) := by
        intro k
        induction k with
        | zero => intro w; simpa using (hpW_self w).symm
        | succ k ihk =>
          intro w
          rw [pow_succ', mul_apply_eq_comp, ihk, pow_succ', mul_apply_eq_comp]
          dsimp [N_W]
          have hdecomp := hdecomp_all ((N ^ k) w.1)
          have hNL : N (pL ((N ^ k) w.1) : V) = 0 := by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (pL ((N ^ k) w.1)).2
            rw [← hc, map_smul, LinearMap.mem_ker.mp hv_mem, smul_zero]
          have hN_eq : N (pW ((N ^ k) w.1) : V) = N ((N ^ k) w.1) := by
            have := congrArg N hdecomp
            rw [map_add, hNL, zero_add] at this
            exact this
          rw [hN_eq]
      have hNW_nilp : N_W ^ m = 0 := by
        ext w; rw [hNW_pow, hm]; simp
      have htr_NW : LinearMap.trace ℂ W N_W = 0 := ih _ hW_dim N_W hNW_nilp rfl
      have hsum_proj : L.subtype.comp pL + W.subtype.comp pW = LinearMap.id := by
        ext x; exact hdecomp_all x
      have hsplit : N = (L.subtype.comp (pL.comp N)) + (W.subtype.comp (pW.comp N)) := by
        calc
          N = LinearMap.id.comp N := rfl
          _ = (L.subtype.comp pL + W.subtype.comp pW).comp N := by rw [hsum_proj]
          _ = (L.subtype.comp (pL.comp N)) + (W.subtype.comp (pW.comp N)) := by
            simp [LinearMap.add_comp, LinearMap.comp_assoc]
      have htrL : LinearMap.trace ℂ L ((pL.comp N).comp L.subtype) = 0 := by
        have hz : (pL.comp N).comp L.subtype = 0 := by
          ext ⟨x, hx⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          simp [LinearMap.mem_ker.mp hv_mem]
        rw [hz, map_zero]
      calc
        LinearMap.trace ℂ V N
          = LinearMap.trace ℂ V (L.subtype.comp (pL.comp N)) +
            LinearMap.trace ℂ V (W.subtype.comp (pW.comp N)) := by
              conv_lhs => rw [hsplit]
              exact map_add _ _ _
        _ = LinearMap.trace ℂ L ((pL.comp N).comp L.subtype) +
            LinearMap.trace ℂ W ((pW.comp N).comp W.subtype) := by
              rw [LinearMap.trace_comp_comm' L.subtype (pL.comp N),
                LinearMap.trace_comp_comm' W.subtype (pW.comp N)]
        _ = 0 + 0 := by rw [htrL]; exact congrArg (0 + ·) htr_NW
        _ = 0 := add_zero 0

/-- If `tr(C^k) = 0` for all `k ≥ 1` on a finite-dim complex space, then `C` is nilpotent. -/
theorem isNilpotent_of_trace_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (C : Module.End ℂ V)
    (htr : ∀ k : ℕ, 1 ≤ k → LinearMap.trace ℂ V (C ^ k) = 0) :
    IsNilpotent C := by
  classical
  have htr_poly : ∀ P : Polynomial ℂ, P.coeff 0 = 0 →
      LinearMap.trace ℂ V (Polynomial.aeval C P) = 0 := by
    intro P hP0
    rw [Polynomial.as_sum_range_C_mul_X_pow P, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [hP0]
    · rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        htr k (Nat.pos_of_ne_zero hk), smul_zero]
  -- Every generalized eigenspace `maxGenEigenspace μ` with `μ ∉ C.charpoly.roots` is `⊥`.
  let S : Finset ℂ := C.charpoly.roots.toFinset
  have hbot_of_not_mem : ∀ μ : ℂ, μ ∉ S → C.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    -- Extract an eigenvector in `maxGenEigenspace μ`, which is a root of `C.charpoly`.
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Module.End.mem_maxGenEigenspace] at hv_mem
    obtain ⟨k, hk⟩ := hv_mem
    have hpos : ∃ j : ℕ, ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ j) v = 0 := ⟨k, hk⟩
    let m := Nat.find hpos
    have hm0 : ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ m) v = 0 := Nat.find_spec hpos
    have hm_pos : 0 < m := by
      by_contra h0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm_eq, pow_zero] at hm0
      exact hv_ne hm0
    let w : V := ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ (m - 1)) v
    have hw_ne : w ≠ 0 := Nat.find_min hpos (Nat.sub_lt hm_pos Nat.one_pos)
    have hw_eig : C w = μ • w := by
      have h1 : (C - algebraMap ℂ (Module.End ℂ V) μ) w = 0 := by
        have : (C - algebraMap ℂ (Module.End ℂ V) μ) w =
            ((C - algebraMap ℂ (Module.End ℂ V) μ) ^ m) v := by
          change ((C - algebraMap ℂ (Module.End ℂ V) μ) *
            (C - algebraMap ℂ (Module.End ℂ V) μ) ^ (m - 1)) v = _
          rw [← pow_succ', Nat.sub_add_cancel hm_pos]
        rw [this, hm0]
      simpa [LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, sub_eq_zero] using h1
    have hhas : C.HasEigenvalue μ :=
      Module.End.hasEigenvalue_iff.mpr fun hbot => by
        have hmem : w ∈ C.eigenspace μ := Module.End.mem_eigenspace_iff.mpr hw_eig
        rw [hbot] at hmem
        exact hw_ne hmem
    have hroot : C.charpoly.IsRoot μ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly C μ).mp hhas
    have hne_poly : C.charpoly ≠ 0 := (LinearMap.charpoly_monic C).ne_zero
    exact hμ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_poly).mpr hroot))
  have htop_S : (⨆ μ ∈ S, C.maxGenEigenspace μ) = ⊤ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top C]
    apply le_antisymm
    · exact iSup₂_le fun μ _ => le_iSup C.maxGenEigenspace μ
    · refine iSup_le fun μ => ?_
      by_cases hμ : μ ∈ S
      · exact le_biSup C.maxGenEigenspace hμ
      · rw [hbot_of_not_mem μ hμ]; exact bot_le
  -- Uniform exponent `n` killing `C - μ • 1` on `C.maxGenEigenspace μ` for every `μ ∈ S` (no finrank-lemma name needed!).
  have hex_exp (μ : ℂ) : ∃ k : ℕ, ∀ y ∈ C.maxGenEigenspace μ, ((C - μ • (1 : Module.End ℂ V)) ^ k) y = 0 := by
    let d := Module.finrank ℂ (C.maxGenEigenspace μ)
    let b : Module.Basis (Fin d) ℂ (C.maxGenEigenspace μ) := Module.finBasis ℂ (C.maxGenEigenspace μ)
    have hbi : ∀ i : Fin d, ∃ k : ℕ, ((C - μ • (1 : Module.End ℂ V)) ^ k) (b i).1 = 0 := by
      intro i
      have h2 := (b i).2
      rw [Module.End.mem_maxGenEigenspace] at h2
      exact h2
    choose ki hki using hbi
    refine ⟨Finset.univ.sup ki, fun y hy => ?_⟩
    have hy_sum : y = ∑ i : Fin d, b.repr ⟨y, hy⟩ i • (b i).1 := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1.symm
    rw [hy_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have hle : ki i ≤ Finset.univ.sup ki := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, add_comm, pow_add, mul_apply_eq_comp, hki i, map_zero, smul_zero]
  choose kexp hkexp using hex_exp
  let n : ℕ := S.sup kexp
  have hkill_S (μ : ℂ) (hμ : μ ∈ S) (y : V) (hy : y ∈ C.maxGenEigenspace μ) :
      ((C - μ • (1 : Module.End ℂ V)) ^ n) y = 0 := by
    have hle : kexp μ ≤ n := Finset.le_sup hμ
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, add_comm, pow_add, mul_apply_eq_comp, hkexp μ y hy, map_zero]
  -- Now show every `μ₀ ∈ S` must be `0`.
  have hS_zero : ∀ μ₀ ∈ S, μ₀ = 0 := by
    intro μ₀ hμ₀
    by_contra hne0
    let Q : Polynomial ℂ := Polynomial.X * ∏ μ ∈ S.erase μ₀, (Polynomial.X - Polynomial.C μ) ^ n
    have hQ0 : Q.coeff 0 = 0 := by simp [Q]
    have htrQ : LinearMap.trace ℂ V (Polynomial.aeval C Q) = 0 := htr_poly Q hQ0
    let W : Submodule ℂ V := C.maxGenEigenspace μ₀
    let W' : Submodule ℂ V := ⨆ μ ∈ S.erase μ₀, C.maxGenEigenspace μ
    have hcompl : IsCompl W W' := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hx hx'
        have hind := C.independent_maxGenEigenspace
        have hdisj : Disjoint (C.maxGenEigenspace μ₀) (⨆ μ ∈ ({μ₀}ᶜ : Set ℂ), C.maxGenEigenspace μ) :=
          hind.disjoint_biSup (by simp)
        have hle : W' ≤ ⨆ μ ∈ ({μ₀}ᶜ : Set ℂ), C.maxGenEigenspace μ :=
          iSup₂_le fun μ hμ => le_biSup C.maxGenEigenspace (Finset.ne_of_mem_erase hμ)
        exact (Submodule.disjoint_def.mp hdisj) x hx (hle hx')
      · rw [codisjoint_iff]
        have hsup : W ⊔ W' = ⨆ μ ∈ S, C.maxGenEigenspace μ := by
          apply le_antisymm
          · exact sup_le (le_biSup C.maxGenEigenspace hμ₀)
              (iSup₂_le fun μ hμ => le_biSup C.maxGenEigenspace (Finset.mem_of_mem_erase hμ))
          · refine iSup₂_le fun μ hμ => ?_
            by_cases heq : μ = μ₀
            · subst heq; exact le_sup_left
            · exact le_trans (le_biSup C.maxGenEigenspace (Finset.mem_erase.mpr ⟨heq, hμ⟩)) le_sup_right
        rw [hsup, htop_S]
    -- `aeval C Q` annihilates `W'` and preserves `W`.
    have hQ_W' : ∀ x ∈ W', Polynomial.aeval C Q x = 0 := by
      have hkill_one (μ : ℂ) (hμ : μ ∈ S.erase μ₀) (y : V) (hy : y ∈ C.maxGenEigenspace μ) :
          Polynomial.aeval C Q y = 0 := by
        have hfactor : (Polynomial.X - Polynomial.C μ) ^ n ∣ Q :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hμ) _
        obtain ⟨R, hR⟩ := hfactor
        rw [hR, mul_comm, map_mul, mul_apply_eq_comp]
        have hpow : Polynomial.aeval C ((Polynomial.X - Polynomial.C μ) ^ n) y = 0 := by
          simpa [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one] using hkill_S μ (Finset.mem_of_mem_erase hμ) y hy
        rw [hpow, map_zero]
      intro x hx
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hx
      obtain ⟨f, hf_mem, rfl⟩ := hx
      rw [map_finsuppSum, Finsupp.sum]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hfm := hf_mem μ
      by_cases hμ : μ ∈ S.erase μ₀
      · have hle : (⨆ (_ : μ ∈ S.erase μ₀), C.maxGenEigenspace μ) ≤ C.maxGenEigenspace μ :=
          iSup_le fun _ => le_rfl
        exact hkill_one μ hμ (f μ) (hle hfm)
      · have hbot : (⨆ (_ : μ ∈ S.erase μ₀), C.maxGenEigenspace μ) = ⊥ := by
          simp [hμ]
        rw [hbot] at hfm
        have hz : f μ = 0 := hfm
        rw [hz, map_zero]
    have hQ_W_mem : ∀ x ∈ W, Polynomial.aeval C Q x ∈ W := by
      intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx ⊢
      obtain ⟨k, hk⟩ := hx
      refine ⟨k, ?_⟩
      have hcomm : Commute ((C - μ₀ • (1 : Module.End ℂ V)) ^ k) (Polynomial.aeval C Q) := by
        have h1 : (C - μ₀ • (1 : Module.End ℂ V)) ^ k =
            Polynomial.aeval C ((Polynomial.X - Polynomial.C μ₀) ^ k) := by
          simp [map_pow, map_sub, Algebra.algebraMap_eq_smul_one]
        rw [h1]
        exact Commute.map (Commute.all _ _) (Polynomial.aeval C)
      rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hk, map_zero]
    -- Compute `trace V (aeval C Q) = trace W (aeval C Q |_ W)`.
    let eWW' : (W × W') ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W W' hcompl
    let pW : V →ₗ[ℂ] W := (LinearMap.fst ℂ W W').comp eWW'.symm.toLinearMap
    let pW' : V →ₗ[ℂ] W' := (LinearMap.snd ℂ W W').comp eWW'.symm.toLinearMap
    have hsum_proj : W.subtype.comp pW + W'.subtype.comp pW' = LinearMap.id := by
      ext x; exact eWW'.apply_symm_apply x
    have hpW_self : ∀ w : W, pW w.1 = w := fun w => by
      have h1 : eWW'.symm w.1 = (w, 0) := by
        apply eWW'.injective
        rw [eWW'.apply_symm_apply]
        change (w : V) = (w : V) + (0 : V)
        rw [add_zero]
      simp [pW, h1]
    have htr_eq : LinearMap.trace ℂ V (Polynomial.aeval C Q) =
        LinearMap.trace ℂ W ((Polynomial.aeval C Q).restrict hQ_W_mem) := by
      have hsplit : Polynomial.aeval C Q =
          (Polynomial.aeval C Q).comp (W.subtype.comp pW) +
          (Polynomial.aeval C Q).comp (W'.subtype.comp pW') := by
        calc
          Polynomial.aeval C Q = (Polynomial.aeval C Q).comp LinearMap.id := rfl
          _ = (Polynomial.aeval C Q).comp (W.subtype.comp pW + W'.subtype.comp pW') := by
            rw [hsum_proj]
          _ = _ := by rw [LinearMap.comp_add]
      have hz2 : (Polynomial.aeval C Q).comp (W'.subtype.comp pW') = 0 := by
        ext x; exact hQ_W' (pW' x).1 (pW' x).2
      have hrest : (pW.comp ((Polynomial.aeval C Q).comp W.subtype)) =
          (Polynomial.aeval C Q).restrict hQ_W_mem := by
        ext ⟨x, hx⟩
        exact congrArg Subtype.val (hpW_self ⟨Polynomial.aeval C Q x, hQ_W_mem x hx⟩)
      calc
        LinearMap.trace ℂ V (Polynomial.aeval C Q)
          = LinearMap.trace ℂ V ((Polynomial.aeval C Q).comp (W.subtype.comp pW)) := by
              conv_lhs => rw [hsplit, hz2, add_zero]
        _ = LinearMap.trace ℂ V (((Polynomial.aeval C Q).comp W.subtype).comp pW) := by
              rw [LinearMap.comp_assoc]
        _ = LinearMap.trace ℂ W (pW.comp ((Polynomial.aeval C Q).comp W.subtype)) :=
              LinearMap.trace_comp_comm' _ _
        _ = LinearMap.trace ℂ W ((Polynomial.aeval C Q).restrict hQ_W_mem) := by rw [hrest]
    -- On `W`, `aeval C Q |_ W - Q(μ₀) • 1` is nilpotent!
    let QW : Module.End ℂ W := (Polynomial.aeval C Q).restrict hQ_W_mem
    have hnilp_W : IsNilpotent (QW - Q.eval μ₀ • (1 : Module.End ℂ W)) := by
      have hdvd : (Polynomial.X - Polynomial.C μ₀) ∣ (Q - Polynomial.C (Q.eval μ₀)) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp)
      obtain ⟨R, hR⟩ := hdvd
      refine ⟨n, ?_⟩
      have hpow_val : ∀ k : ℕ, ∀ x : W,
          (((QW - Q.eval μ₀ • (1 : Module.End ℂ W)) ^ k) x).1 =
            ((Polynomial.aeval C (Q - Polynomial.C (Q.eval μ₀))) ^ k) x.1 := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ihk =>
          intro x
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihk x]
          simp [QW, Algebra.algebraMap_eq_smul_one]
      ext x
      have hcomm : Commute (Polynomial.aeval C (Polynomial.X - Polynomial.C μ₀)) (Polynomial.aeval C R) :=
        Commute.map (Commute.all _ _) (Polynomial.aeval C)
      have hv0 : (((QW - Q.eval μ₀ • (1 : Module.End ℂ W)) ^ n) x).1 = 0 := by
        rw [hpow_val n x, hR, map_mul, hcomm.mul_pow, (hcomm.pow_pow n n).eq, mul_apply_eq_comp]
        have hpow1 : (Polynomial.aeval C (Polynomial.X - Polynomial.C μ₀) ^ n) x.1 = 0 := by
          simpa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using
            hkill_S μ₀ hμ₀ x.1 x.2
        rw [hpow1, map_zero]
      exact hv0
    have htr_W : LinearMap.trace ℂ W QW = (Module.finrank ℂ W : ℂ) * Q.eval μ₀ := by
      have h0 := trace_eq_zero_of_isNilpotent _ hnilp_W
      rw [map_sub, map_smul, show (1 : Module.End ℂ W) = LinearMap.id from rfl,
        LinearMap.trace_id, sub_eq_zero] at h0
      rw [h0, smul_eq_mul, mul_comm]
    -- `finrank W ≥ 1` since `μ₀ ∈ S = charpoly.roots` is an eigenvalue!
    have hW_pos : 0 < Module.finrank ℂ W := by
      have hroot : C.charpoly.IsRoot μ₀ :=
        (Polynomial.mem_roots (LinearMap.charpoly_monic C).ne_zero).mp (Multiset.mem_toFinset.mp hμ₀)
      have hhas : C.HasEigenvalue μ₀ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly C μ₀).mpr hroot
      have hne_bot : W ≠ ⊥ := fun hbot =>
        Module.End.hasEigenvalue_iff.mp hhas
          (le_antisymm (hbot ▸ Module.End.eigenspace_le_maxGenEigenspace (f := C)) bot_le)
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
      exact Module.finrank_pos
    have hQ_ne : Q.eval μ₀ ≠ 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_C]
      refine mul_ne_zero hne0 (Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_)
      exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm)
    have hprod_ne : (Module.finrank ℂ W : ℂ) * Q.eval μ₀ ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hW_pos.ne') hQ_ne
    exact hprod_ne (htr_W.symm.trans (htr_eq.symm.trans htrQ))
  -- Therefore `C.maxGenEigenspace 0 = ⊤`, so `C ^ kexp 0 = 0`!
  have htop0 : C.maxGenEigenspace 0 = ⊤ := by
    rw [← htop_S]
    apply le_antisymm
    · rw [htop_S]; exact le_top
    · refine iSup₂_le fun μ hμ => ?_
      rw [hS_zero μ hμ]
  refine ⟨kexp 0, ?_⟩
  ext x
  have hx : x ∈ C.maxGenEigenspace 0 := htop0 ▸ Submodule.mem_top
  simpa using hkexp 0 x hx

/-- **Step 1 (Non-Circular Flag-Trace Telescoping)**:
If `E^56 = 0` and `[E, [E, A]] = 0` in `M_56(C)`, then `tr(E * A) = 0`. -/
theorem trace_mul_eq_zero_of_comm_commutator (E A : Matrix (Fin 56) (Fin 56) ℂ)
    (hE : E ^ 56 = 0)
    (hcomm : E * (E * A - A * E) = (E * A - A * E) * E) :
    Matrix.trace (E * A) = 0 := by
  let C : Matrix (Fin 56) (Fin 56) ℂ := E * A - A * E
  have hEC : E * C = C * E := hcomm
  have hEC_pow : ∀ k : ℕ, E * C ^ k = C ^ k * E := fun k => Commute.pow_right hEC k
  have hEkC : ∀ k : ℕ, E ^ k * C = C * E ^ k := fun k => Commute.pow_left hEC k
  -- Every power `C^k` (`k ≥ 1`) has zero trace!
  have hpowC : ∀ r : ℕ, C.mulVecLin ^ r = (C ^ r).mulVecLin := by
    intro r
    induction r with
    | zero => ext; simp
    | succ j ih =>
      rw [pow_succ, pow_succ, ih, Matrix.mulVecLin_mul]
      rfl
  have htr_Ck : ∀ k : ℕ, 1 ≤ k → LinearMap.trace ℂ (Fin 56 → ℂ) (C.mulVecLin ^ k) = 0 := by
    intro k hk
    rw [hpowC k, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 56))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 56)) (Pi.basisFun ℂ (Fin 56)) (C ^ k).mulVecLin = C ^ k := by
      ext i j; simp [Matrix.mulVec_single]
    rw [hmat]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [pow_succ', show C * C ^ m = E * (A * C ^ m) - (A * E) * C ^ m by
      simp only [C, Matrix.sub_mul, Matrix.mul_assoc]]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm E (A * C ^ m), Matrix.mul_assoc,
      ← hEC_pow m, ← Matrix.mul_assoc, sub_self]
  have hC_nilp : IsNilpotent C.mulVecLin := isNilpotent_of_trace_pow_eq_zero C.mulVecLin htr_Ck
  -- Flag `K j = ker (E^j)` (`0 ≤ j ≤ 56`)
  let K : ℕ → Submodule ℂ (Fin 56 → ℂ) := fun j => LinearMap.ker (E ^ j).mulVecLin
  have hE_map : ∀ j : ℕ, ∀ v ∈ K (j + 1), E.mulVecLin v ∈ K j := by
    intro j v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (E ^ j) *ᵥ (E *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ]
    exact hv
  have hC_map : ∀ j : ℕ, ∀ v ∈ K j, C.mulVecLin v ∈ K j := by
    intro j v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (E ^ j) *ᵥ v = 0 at hv
    change (E ^ j) *ᵥ (C *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hEkC j, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hA_map : ∀ j : ℕ, ∀ v ∈ K j, A.mulVecLin v ∈ K (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa [K] using hv
      rw [hv0, map_zero]; exact (K 1).zero_mem
    | succ j ih =>
      intro v hv
      rw [LinearMap.mem_ker]
      change (E ^ (j + 2)) *ᵥ (A *ᵥ v) = 0
      have hstep : E ^ (j + 2) * A = E ^ (j + 1) * (A * E) + E ^ (j + 1) * C := by
        have hEA : E * A = A * E + C := by simp [C]
        calc
          E ^ (j + 2) * A = E ^ (j + 1) * (E * A) := by rw [pow_succ, Matrix.mul_assoc]
          _ = E ^ (j + 1) * (A * E + C) := by rw [hEA]
          _ = E ^ (j + 1) * (A * E) + E ^ (j + 1) * C := Matrix.mul_add _ _ _
      rw [Matrix.mulVec_mulVec, hstep, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : (E ^ (j + 1)) *ᵥ (A *ᵥ (E *ᵥ v)) = 0 :=
        LinearMap.mem_ker.mp (ih (E *ᵥ v) (hE_map j v hv))
      have h2 : (E ^ (j + 1)) *ᵥ (C *ᵥ v) = 0 :=
        LinearMap.mem_ker.mp (hC_map (j + 1) v hv)
      rw [h1, h2, add_zero]
  have hEA_map : ∀ j : ℕ, ∀ v ∈ K j, (E * A).mulVecLin v ∈ K j := by
    intro j v hv
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    exact hE_map j _ (hA_map j v hv)
  have hAE_map : ∀ j : ℕ, ∀ v ∈ K j, (A * E).mulVecLin v ∈ K j := by
    intro j
    cases j with
    | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa [K] using hv
      rw [hv0, map_zero]; exact (K 0).zero_mem
    | succ j =>
      intro v hv
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
      exact hA_map j _ (hE_map j v hv)
  -- Telescoping induction: `trace ((E * A)|_{K j}) = 0` for all `j : ℕ`!
  have htr_Kj : ∀ j : ℕ, LinearMap.trace ℂ (K j) ((E * A).mulVecLin.restrict (hEA_map j)) = 0 := by
    intro j
    induction j with
    | zero =>
      have hK0 : K 0 = ⊥ := by ext v; simp [K]
      have : Subsingleton (K 0) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 = 0 := by simpa [hK0] using a.2
        have hb : b.1 = 0 := by simpa [hK0] using b.2
        exact ha.trans hb.symm
      rw [Subsingleton.elim ((E * A).mulVecLin.restrict (hEA_map 0)) 0, map_zero]
    | succ j ih =>
      -- Step A: `trace ((E * A)|_{K(j+1)}) = trace ((A * E)|_{K(j+1)})` since `C|_{K(j+1)}` is nilpotent!
      have hC_rest_nilp : IsNilpotent (C.mulVecLin.restrict (hC_map (j + 1))) := by
        obtain ⟨m, hm⟩ := hC_nilp
        refine ⟨m, ?_⟩
        have hpow_val : ∀ r : ℕ, ∀ x : K (j + 1),
            (((C.mulVecLin.restrict (hC_map (j + 1))) ^ r) x).1 = (C.mulVecLin ^ r) x.1 := by
          intro r
          induction r with
          | zero => intro x; rfl
          | succ r ihr =>
            intro x
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change C.mulVecLin (((C.mulVecLin.restrict (hC_map (j + 1))) ^ r) x).1 = _
            rw [ihr x]
        refine LinearMap.ext fun x => Subtype.ext ?_
        rw [hpow_val m x, hm]
        rfl
      have htr_C_rest : LinearMap.trace ℂ (K (j + 1)) (C.mulVecLin.restrict (hC_map (j + 1))) = 0 :=
        trace_eq_zero_of_isNilpotent _ hC_rest_nilp
      have hC_sub : C.mulVecLin.restrict (hC_map (j + 1)) =
          (E * A).mulVecLin.restrict (hEA_map (j + 1)) -
          (A * E).mulVecLin.restrict (hAE_map (j + 1)) := by
        refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
        simp [C]
      rw [hC_sub, map_sub (LinearMap.trace ℂ (K (j + 1))), sub_eq_zero] at htr_C_rest
      -- Step B: `trace ((A * E)|_{K(j+1)}) = trace ((E * A)|_{K j})` via `trace_comp_comm`!
      let Ej : K (j + 1) →ₗ[ℂ] K j :=
        { toFun := fun v => ⟨E.mulVecLin v.1, hE_map j v.1 v.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      let Aj : K j →ₗ[ℂ] K (j + 1) :=
        { toFun := fun v => ⟨A.mulVecLin v.1, hA_map j v.1 v.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      have hcomp1 : Aj.comp Ej = (A * E).mulVecLin.restrict (hAE_map (j + 1)) := by
        ext ⟨v, hv⟩; simp [Aj, Ej, Matrix.mulVecLin_mul]
      have hcomp2 : Ej.comp Aj = (E * A).mulVecLin.restrict (hEA_map j) := by
        ext ⟨v, hv⟩; simp [Aj, Ej, Matrix.mulVecLin_mul]
      calc
        LinearMap.trace ℂ (K (j + 1)) ((E * A).mulVecLin.restrict (hEA_map (j + 1)))
          = LinearMap.trace ℂ (K (j + 1)) ((A * E).mulVecLin.restrict (hAE_map (j + 1))) := htr_C_rest
        _ = LinearMap.trace ℂ (K (j + 1)) (Aj.comp Ej) := by rw [hcomp1]
        _ = LinearMap.trace ℂ (K j) (Ej.comp Aj) := (LinearMap.trace_comp_comm' Aj Ej).symm
        _ = LinearMap.trace ℂ (K j) ((E * A).mulVecLin.restrict (hEA_map j)) := by rw [hcomp2]
        _ = 0 := ih
  -- Specialize to `j = 56`: `K 56 = ⊤` since `E^56 = 0`!
  have hK56 : K 56 = ⊤ := by ext v; simp [K, hE]
  let eTop : K 56 ≃ₗ[ℂ] (Fin 56 → ℂ) :=
    (LinearEquiv.ofEq (K 56) ⊤ hK56).trans Submodule.topEquiv
  have hconj : eTop.conj ((E * A).mulVecLin.restrict (hEA_map 56)) = (E * A).mulVecLin := by
    ext v; rfl
  have htr_lin : LinearMap.trace ℂ (Fin 56 → ℂ) (E * A).mulVecLin = 0 := by
    rw [← hconj, LinearMap.trace_conj', htr_Kj 56]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 56))] at htr_lin
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 56)) (Pi.basisFun ℂ (Fin 56)) (E * A).mulVecLin =
      E * A := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rwa [hmat] at htr_lin


end
end FormalChemResearch.CoupledCluster.Exterior.Graded
