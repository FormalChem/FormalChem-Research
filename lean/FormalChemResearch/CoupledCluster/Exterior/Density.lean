module

public import FormalChemResearch.CoupledCluster.Exterior.DensityMinor

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Reflection
open Cartan Chart Certificates Reduction Orbit Invariants FormalChemResearch.CoupledCluster.Exterior.Quotient
noncomputable section
/-! ### Zariski density of SL_8(C) · c via Localization.Away discr71 and dual-number specialization -/

abbrev Base71 := MvPolynomial (Fin 71) ℂ

def mat71 {S : Type} (w : Fin 71 → S) : Mat8 S :=
  .of fun a b => w (Fin.castAdd 7 (index8 (a, b)))

def cvec71 {S : Type} (w : Fin 71 → S) : Fin 7 → S :=
  fun j => w (Fin.natAdd 64 j)

def scaleLast {R : Type} [CommRing R] (d : R) : Mat8 R :=
  diagonal fun a => if a = 7 then d else 1

def chart {K : Type} [Field K] (T : Mat8 K) : Mat8 K :=
  scaleLast T.det⁻¹ * T

theorem chart_det {K : Type} [Field K] (T : Mat8 K) (h : T.det ≠ 0) :
    (chart T).det = 1 := by
  rw [chart, det_mul, scaleLast, det_diagonal]
  simp [h]

def generic71 : Mat8 Base71 := mat71 X
def discr71 : Base71 := generic71.det

def w0 : Fin 71 → ℂ := fun t =>
  if h : t.val < 64 then
    (1 : Mat8 ℂ) (index8.symm ⟨t.val, h⟩).1 (index8.symm ⟨t.val, h⟩).2
  else cartanWitness ⟨t.val - 64, by omega⟩

theorem w0_left (a b : Fin 8) :
    w0 (Fin.castAdd 7 (index8 (a, b))) = (1 : Mat8 ℂ) a b := by
  have hlt : (Fin.castAdd 7 (index8 (a, b))).val < 64 := (index8 (a, b)).isLt
  rw [w0]
  simp only [hlt, dite_true]
  have heq : (⟨(Fin.castAdd 7 (index8 (a, b))).val, hlt⟩ : Fin 64) = index8 (a, b) := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

theorem mat71_w0 : mat71 w0 = (1 : Mat8 ℂ) := by
  ext a b
  exact w0_left a b

theorem cvec71_w0 : cvec71 w0 = cartanWitness := by
  funext j
  have hge : ¬(64 + j.val < 64) := by omega
  simp [cvec71, w0, hge]

theorem eval_generic71 {K : Type} [CommRing K] [Algebra ℂ K] (w : Fin 71 → K) :
    generic71.map (aeval w : Base71 →ₐ[ℂ] K) = mat71 w := by
  ext a b
  exact aeval_X w _

theorem eval_discr71 {K : Type} [CommRing K] [Algebra ℂ K] (w : Fin 71 → K) :
    aeval w discr71 = (mat71 w).det :=
  ((aeval w : Base71 →ₐ[ℂ] K).map_det generic71).trans (congrArg Matrix.det (eval_generic71 w))

theorem aeval_w0_discr71 : aeval w0 discr71 = 1 := by
  rw [eval_discr71, mat71_w0, det_one]

theorem discr71_ne : discr71 ≠ 0 := by
  intro h
  have := aeval_w0_discr71
  rw [h, map_zero] at this
  exact zero_ne_one this

abbrev L71 := Localization.Away discr71
abbrev K71 := FractionRing Base71

theorem map_wedge_ring {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (α : Fin 70 → R) : (wedgeMatrix48 α).map f = wedgeMatrix48 (f ∘ α) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, Certificates.coefficient]
  split_ifs <;> simp

theorem map_pull_ring {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Mat8 R) (α : Fin 70 → R) : f ∘ pull4 g α = pull4 (g.map f) (f ∘ α) := by
  have hg : (wedge2 g).map f = wedge2 (g.map f) := by
    ext i j
    simp only [wedge2, Matrix.of_apply, Matrix.map_apply, map_mul, map_sub]
  have he (q : Fin 70) : f (epsilon R q) = epsilon S q := by
    unfold epsilon; split <;> simp
  funext q
  simp only [Function.comp_apply, pull4, map_mul, he]
  congr 1
  change (((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g).map f) _ _ = _
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, hg, map_wedge_ring]

theorem map_cartanEmbed {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Fin 7 → R) : f ∘ cartanEmbed c = cartanEmbed (f ∘ c) := by
  funext q
  simp only [Function.comp_apply, cartanEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul, map_intCast]

def G71 : Mat8 L71 :=
  scaleLast (IsLocalization.Away.invSelf discr71 : L71) * generic71.map (algebraMap Base71 L71)

def PhiL : Fin 70 → L71 :=
  pull4 G71.adjugate (cartanEmbed (fun j => algebraMap Base71 L71 (X (Fin.natAdd 64 j))))

theorem isUnit_discr71_K71 :
    IsUnit ((IsScalarTower.toAlgHom ℂ Base71 K71) discr71) :=
  IsLocalization.map_units K71 ⟨discr71, mem_nonZeroDivisors_of_ne_zero discr71_ne⟩

def ι71 : L71 →ₐ[ℂ] K71 :=
  IsLocalization.Away.liftAlgHom discr71 isUnit_discr71_K71

theorem ι71_algebraMap (x : Base71) :
    ι71 (algebraMap Base71 L71 x) = algebraMap Base71 K71 x :=
  IsLocalization.Away.lift_eq discr71 (g := (IsScalarTower.toAlgHom ℂ Base71 K71).toRingHom)
    isUnit_discr71_K71 x

theorem ι71_injective : Function.Injective ι71 := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj discr71 y
  have h1 := congrArg ι71 ha
  rw [map_mul, map_pow, hy, zero_mul, ι71_algebraMap] at h1
  have ha0 : a = 0 := IsFractionRing.injective Base71 K71 (h1.symm.trans (map_zero _).symm)
  rw [ha0, map_zero] at ha
  have hu : IsUnit (algebraMap Base71 L71 discr71 ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit discr71).pow n
  exact hu.mul_left_eq_zero.mp ha

def Phi : Fin 70 → K71 := fun r => ι71 (PhiL r)

theorem aeval_Phi_eq_zero_of_vanish (F : Ordered.Poly 70)
    (hF : ∀ (g : Mat8 ℂ) (c : Fin 7 → ℂ), g.det = 1 →
      aeval (sl8Wedge4Action g (cartanEmbed c)) F = 0) :
    aeval Phi F = 0 := by
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj discr71 (aeval PhiL F)
  have hq0 : discr71 * q = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [← aeval_eq_eval, map_mul, map_zero]
    by_cases hw : aeval w discr71 = 0
    · rw [hw, zero_mul]
    · let u : L71 →ₐ[ℂ] ℂ :=
        IsLocalization.Away.liftAlgHom discr71 (isUnit_iff_ne_zero.mpr hw)
      have hu (x : Base71) : u (algebraMap Base71 L71 x) = aeval w x :=
        IsLocalization.Away.lift_eq discr71 (g := (aeval w : Base71 →ₐ[ℂ] ℂ).toRingHom)
          (isUnit_iff_ne_zero.mpr hw) x
      have hv : u (IsLocalization.Away.invSelf discr71) = (aeval w discr71)⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      have hG : G71.map u.toRingHom = chart (mat71 w) := by
        unfold G71 chart
        rw [Matrix.map_mul, ← eval_discr71 w]
        congr 1
        · ext a b
          simp only [scaleLast, diagonal_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, apply_ite u, map_zero, map_one, hv]
        · ext a b
          simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hu]
          exact aeval_X w _
      have hdet : (mat71 w).det ≠ 0 := by rwa [← eval_discr71 w]
      have hPhi : u.toRingHom ∘ PhiL = sl8Wedge4Action (chart (mat71 w)) (cartanEmbed (cvec71 w)) := by
        unfold PhiL
        have hadj : G71.adjugate.map u.toRingHom = (G71.map u.toRingHom).adjugate :=
          u.toRingHom.map_adjugate G71
        rw [map_pull_ring, hadj, hG, map_cartanEmbed]
        have hc : u.toRingHom ∘ (fun j => algebraMap Base71 L71 (X (Fin.natAdd 64 j))) = cvec71 w := by
          funext j
          simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hu, aeval_X,
            cvec71]
        rw [hc, sl8Wedge4Action, chart_det _ hdet, one_smul, Matrix.inv_def, chart_det _ hdet]
        simp
      have h1 := congrArg u hq
      rw [map_mul, map_pow, comp_aeval_apply, show (fun r => u (PhiL r)) = u.toRingHom ∘ PhiL from rfl,
        hPhi, hF (chart (mat71 w)) (cvec71 w) (chart_det _ hdet), zero_mul, hu] at h1
      rw [← h1, mul_zero]
  have hqz : q = 0 := (mul_eq_zero.mp hq0).resolve_left discr71_ne
  rw [hqz, map_zero] at hq
  have h1 := congrArg ι71 hq
  rw [map_mul, map_pow, comp_aeval_apply, ι71_algebraMap, map_zero] at h1
  have hd : algebraMap Base71 K71 discr71 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Base71 K71)).mpr discr71_ne
  exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ hd)

section DualJets
open TrivSqZeroExt

abbrev DualC := TrivSqZeroExt ℂ ℂ

def frameC (A : Mat8 ℂ) : Mat8 DualC :=
  1 + (inr 1 : DualC) • A.map (inlHom ℂ ℂ)

theorem frameC_val (A : Mat8 ℂ) (i j : Fin 8) :
    (frameC A i j).fst = (1 : Mat8 ℂ) i j ∧ (frameC A i j).snd = A i j := by
  simp [frameC, Matrix.one_apply, apply_ite TrivSqZeroExt.fst, apply_ite TrivSqZeroExt.snd,
    smul_eq_mul, snd_mul, inlHom]

theorem frameC_mul_add (A B : Mat8 ℂ) : frameC A * frameC B = frameC (A + B) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  apply TrivSqZeroExt.ext
  · change (∑ k : Fin 8, frameC A i k * frameC B k j).fst = (frameC (A + B) i j).fst
    rw [(frameC_val _ _ _).1]
    change (fstHom ℂ ℂ ℂ) (∑ k : Fin 8, frameC A i k * frameC B k j) = _
    rw [map_sum]
    have h1 : ∀ k : Fin 8, (fstHom ℂ ℂ ℂ) (frameC A i k * frameC B k j) =
        (1 : Mat8 ℂ) i k * (1 : Mat8 ℂ) k j := fun k => by
      rw [map_mul]; exact congrArg₂ (· * ·) (frameC_val A i k).1 (frameC_val B k j).1
    simp_rw [h1]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  · change (∑ k : Fin 8, frameC A i k * frameC B k j).snd = (frameC (A + B) i j).snd
    rw [(frameC_val _ _ _).2, Matrix.add_apply]
    change (sndHom ℂ ℂ) (∑ k : Fin 8, frameC A i k * frameC B k j) = _
    rw [map_sum]
    have h2 : ∀ k : Fin 8, (sndHom ℂ ℂ) (frameC A i k * frameC B k j) =
        (1 : Mat8 ℂ) i k * B k j + A i k * (1 : Mat8 ℂ) k j := fun k => by
      change (frameC A i k * frameC B k j).snd = _
      rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul,
        (frameC_val A i k).1, (frameC_val A i k).2,
        (frameC_val B k j).1, (frameC_val B k j).2, mul_comm ((1 : Mat8 ℂ) k j)]
    simp_rw [h2, Finset.sum_add_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one, add_comm]

theorem frameC_mul (A : Mat8 ℂ) : frameC A * frameC (-A) = 1 := by
  rw [frameC_mul_add, add_neg_cancel, frameC, Matrix.map_zero _ (map_zero _), smul_zero, add_zero]

theorem det_frameC (A : Mat8 ℂ) : (frameC A).det = 1 + (inr A.trace : DualC) := by
  rw [frameC, det_one_add_smul, sq, inr_mul_inr, mul_zero, add_zero]
  congr 1
  have he : (A.map (inlHom ℂ ℂ)).trace = inlHom ℂ ℂ A.trace := by simp [Matrix.trace, diag]
  rw [he]
  ext <;> simp [snd_mul, inlHom]

theorem adjugate_frameC (A : Mat8 ℂ) (ht : A.trace = 0) :
    (frameC A).adjugate = frameC (-A) := by
  have hdet : (frameC A).det = 1 := by rw [det_frameC, ht, inr_zero, add_zero]
  calc (frameC A).adjugate
      = (frameC A).adjugate * (frameC A * frameC (-A)) := by rw [frameC_mul, Matrix.mul_one]
    _ = ((frameC A).adjugate * frameC A) * frameC (-A) := by rw [Matrix.mul_assoc]
    _ = frameC (-A) := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]

theorem dualC_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι DualC) :
    (A * B).map TrivSqZeroExt.snd =
      A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  change sndHom ℂ ℂ ((A * B) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (A i k * B k j).snd = _
  rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, mul_comm (B k j).fst]
  rfl

theorem wedge2_frameC (H : Mat8 ℂ) :
    wedge2 (frameC H) = 1 + (inr 1 : DualC) • (Lie.dWedge2 H).map (inlHom ℂ ℂ) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · have h1 : (wedge2 (frameC H) i j).fst = wedge2 (1 : Mat8 ℂ) i j := by
      simp only [wedge2, Matrix.of_apply, fst_sub, fst_mul, (frameC_val _ _ _).1]
    have h2 : ((1 + (inr 1 : DualC) • (Lie.dWedge2 H).map (inlHom ℂ ℂ)) i j).fst =
        (1 : Matrix (Fin 28) (Fin 28) ℂ) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, h2, wedge2_oneK ℂ]
  · have h2 : ((1 + (inr 1 : DualC) • (Lie.dWedge2 H).map (inlHom ℂ ℂ)) i j).snd = Lie.dWedge2 H i j := by
      by_cases hij : i = j <;> simp [hij, smul_eq_mul, snd_mul]
    rw [h2]
    simp only [wedge2, Matrix.of_apply, snd_sub, snd_mul, op_smul_eq_smul, smul_eq_mul,
      (frameC_val _ _ _).1, (frameC_val _ _ _).2, Lie.dWedge2]
    change (1 : Mat8 ℂ) (lo28 i) (lo28 j) * H (hi28 i) (hi28 j) +
      (1 : Mat8 ℂ) (hi28 i) (hi28 j) * H (lo28 i) (lo28 j) -
      ((1 : Mat8 ℂ) (lo28 i) (hi28 j) * H (hi28 i) (lo28 j) +
       (1 : Mat8 ℂ) (hi28 i) (lo28 j) * H (lo28 i) (hi28 j)) = _
    ring

theorem snd_pull_frameC (H : Mat8 ℂ) (x : Fin 70 → ℂ) :
    TrivSqZeroExt.snd ∘ pull4 (frameC H) (inlHom ℂ ℂ ∘ x) = infinitesimal H x := by
  let F : Matrix (Fin 28) (Fin 28) DualC := 1 + (inr 1 : DualC) • (Lie.dWedge2 H).map (inlHom ℂ ℂ)
  have hF_fst : F.map TrivSqZeroExt.fst = 1 := by
    ext i j; simp [F, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]
  have hF_snd : F.map TrivSqZeroExt.snd = Lie.dWedge2 H := by
    ext i j; simp [F, Matrix.one_apply, apply_ite TrivSqZeroExt.snd, smul_eq_mul, snd_mul]
  have hW_fst : ((wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.fst = wedgeMatrix48 x := rfl
  have hW_snd : ((wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.snd = 0 := rfl
  have hF_fst_mul : (Fᵀ * (wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.fst =
      wedgeMatrix48 x := by
    change (Fᵀ * (wedgeMatrix48 x).map (inlHom ℂ ℂ)).map (fstHom ℂ ℂ ℂ).toRingHom = _
    rw [Matrix.map_mul]
    change Fᵀ.map TrivSqZeroExt.fst * ((wedgeMatrix48 x).map (inlHom ℂ ℂ)).map TrivSqZeroExt.fst = _
    rw [Matrix.transpose_map, hF_fst, hW_fst, transpose_one, Matrix.one_mul]
  have Hmul :
      (Fᵀ * (wedgeMatrix48 x).map (inlHom ℂ ℂ) * F).map TrivSqZeroExt.snd =
      (Lie.dWedge2 H)ᵀ * wedgeMatrix48 x + wedgeMatrix48 x * Lie.dWedge2 H := by
    rw [dualC_mul, hF_fst_mul, hF_snd, hF_fst, dualC_mul, hW_fst, hW_snd,
      show Fᵀ.map TrivSqZeroExt.snd = (Lie.dWedge2 H)ᵀ by rw [Matrix.transpose_map, hF_snd],
      Matrix.mul_zero, zero_add, Matrix.mul_one, add_comm]
  funext q
  have he (a : DualC) : (epsilon DualC q.rev * a).snd = epsilon ℂ q.rev * a.snd := by
    unfold epsilon; split <;> simp
  have hh := congrArg₂ (fun A B : Matrix (Fin 28) (Fin 28) DualC => Aᵀ * B * A)
    (wedge2_frameC H) (map_wedge_ring (inlHom ℂ ℂ) x).symm
  have hg := (congrArg (fun A => A.map TrivSqZeroExt.snd) hh).trans Hmul
  have subst_snd (M : Matrix (Fin 28) (Fin 28) DualC)
      (N : Matrix (Fin 28) (Fin 28) ℂ) (eq : M.map TrivSqZeroExt.snd = N) :
      (epsilon DualC q.rev * M (bridgeSlot q.rev 0) (bridgeSlot q.rev 5)).snd =
      epsilon ℂ q.rev * N (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) := by
    subst N
    exact he _
  exact subst_snd _ _ hg

theorem snd_pull_one_dual (y : Fin 70 → DualC) :
    TrivSqZeroExt.snd ∘ pull4 (1 : Mat8 DualC) y = TrivSqZeroExt.snd ∘ y := by
  have h1 : pull4 (1 : Mat8 DualC) y = y := by
    apply wedge_injective DualC
    have h2 : IsUnit (2 : DualC) := by
      rw [isUnit_iff_isUnit_fst]
      rw [show (2 : DualC).fst = 2 by rw [← one_add_one_eq_two, fst_add, fst_one, one_add_one_eq_two]]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    rw [wedge_pull4K h2, wedge2_oneK, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [h1]

theorem exists_L71_derivations :
    ∃ D_L : Fin 71 → Derivation ℂ L71 L71,
      ∀ s t : Fin 71, D_L s (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0 := by
  have hex (s : Fin 71) :
      ∃ D : Derivation ℂ L71 L71,
        ∀ t : Fin 71, D (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0 := by
    let a := algebraMap Base71 L71
    let g : Base71 →ₐ[ℂ] TrivSqZeroExt L71 L71 :=
      aeval fun t => inl (a (X t)) + if s = t then inr 1 else 0
    let p := fstHom ℂ L71 L71
    have hg : p.comp g = IsScalarTower.toAlgHom ℂ Base71 L71 := by
      ext t
      simp [g, p, a]
      split_ifs <;> simp
    have hu : IsUnit (g discr71) := by
      rw [isUnit_iff_isUnit_fst]
      change IsUnit ((p.comp g) discr71)
      rw [hg]
      exact IsLocalization.Away.algebraMap_isUnit discr71
    let h : L71 →ₐ[ℂ] TrivSqZeroExt L71 L71 := IsLocalization.Away.liftAlgHom discr71 hu
    have hl (x : Base71) : h (a x) = g x := IsLocalization.Away.lift_eq discr71 hu x
    have hp : p.comp h = AlgHom.id ℂ L71 := by
      apply IsLocalization.algHom_ext (Submonoid.powers discr71)
      apply AlgHom.ext
      intro x
      change p (h (a x)) = a x
      rw [hl]
      exact DFunLike.congr_fun hg x
    have hf (x : L71) : (h x).fst = x := DFunLike.congr_fun hp x
    let L := ((sndHom L71 L71).restrictScalars ℂ).comp h.toLinearMap
    have hd (x y : L71) : L (x * y) = x • L y + y • L x := by
      change (h (x * y)).snd = x • (h y).snd + y • (h x).snd
      rw [map_mul, snd_mul, hf, hf, op_smul_eq_smul]
    refine ⟨Derivation.mk' L hd, fun t => ?_⟩
    change (h (a (X t))).snd = _
    rw [hl]
    simp only [g, aeval_X, snd_add, snd_inl, zero_add]
    split_ifs <;> simp
  choose D_L hD_L using hex
  exact ⟨D_L, hD_L⟩

theorem isUnit_ev0_discr71 : IsUnit ((aeval w0 : Base71 →ₐ[ℂ] ℂ) discr71) :=
  isUnit_iff_ne_zero.mpr (aeval_w0_discr71.trans_ne one_ne_zero)

def ev0 : L71 →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom discr71 isUnit_ev0_discr71

theorem ev0_algebraMap (x : Base71) :
    ev0 (algebraMap Base71 L71 x) = aeval w0 x :=
  IsLocalization.Away.lift_eq discr71 (g := (aeval w0 : Base71 →ₐ[ℂ] ℂ).toRingHom)
    isUnit_ev0_discr71 x

theorem isUnit_evDual_discr71 (s : Fin 71) :
    IsUnit ((aeval (fun t => (inl (w0 t) : DualC) + if s = t then inr 1 else 0) :
      Base71 →ₐ[ℂ] DualC) discr71) := by
  let g : Base71 →ₐ[ℂ] DualC :=
    aeval fun t => inl (w0 t) + if s = t then inr 1 else 0
  rw [isUnit_iff_isUnit_fst]
  have hfg : (fstHom ℂ ℂ ℂ).comp g = aeval w0 := by
    apply MvPolynomial.algHom_ext
    intro t
    simp [g]
    split_ifs <;> simp
  change IsUnit (((fstHom ℂ ℂ ℂ).comp g) discr71)
  rw [hfg, aeval_w0_discr71]
  exact isUnit_one

def evDual (s : Fin 71) : L71 →ₐ[ℂ] DualC :=
  IsLocalization.Away.liftAlgHom discr71 (isUnit_evDual_discr71 s)

theorem evDual_algebraMap (s : Fin 71) (x : Base71) :
    evDual s (algebraMap Base71 L71 x) =
      aeval (fun t => (inl (w0 t) : DualC) + if s = t then inr 1 else 0) x :=
  IsLocalization.Away.lift_eq discr71
    (g := (aeval (fun t => (inl (w0 t) : DualC) + if s = t then inr 1 else 0) :
      Base71 →ₐ[ℂ] DualC).toRingHom)
    (isUnit_evDual_discr71 s) x

theorem ev0_DL_eq_evDual_snd (D_L : Fin 71 → Derivation ℂ L71 L71)
    (hDL : ∀ s t, D_L s (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0)
    (s : Fin 71) (x : L71) :
    ev0 (D_L s x) = (evDual s x).snd := by
  let u : L71 →ₐ[ℂ] DualC :=
    { toFun := fun y => inl (ev0 y) + inr (ev0 (D_L s y))
      map_one' := by simp [map_one]
      map_mul' := fun y z => by
        ext
        · simp [map_mul]
        · simp [map_mul, (D_L s).leibniz, snd_mul, smul_eq_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun y z => by ext <;> simp
      commutes' := fun c => by
        have hD : D_L s (algebraMap ℂ L71 c) = 0 := (D_L s).map_algebraMap c
        have ha : algebraMap ℂ DualC c = inl c := rfl
        rw [hD, map_zero, inr_zero, add_zero, ev0.commutes c, ha, Algebra.algebraMap_self_apply] }
  have heq : u = evDual s := by
    apply IsLocalization.algHom_ext (Submonoid.powers discr71)
    apply MvPolynomial.algHom_ext
    intro t
    change inl (ev0 (algebraMap Base71 L71 (X t))) + inr (ev0 (D_L s (algebraMap Base71 L71 (X t)))) =
      evDual s (algebraMap Base71 L71 (X t))
    rw [ev0_algebraMap, aeval_X, hDL s t, evDual_algebraMap, aeval_X]
    split_ifs <;> simp
  have hx := congrArg (fun f : L71 →ₐ[ℂ] DualC => (f x).snd) heq
  simpa [u] using hx

theorem ι71_DL_eq_D_ι71 (D_L : Fin 71 → Derivation ℂ L71 L71)
    (hDL : ∀ s t, D_L s (algebraMap Base71 L71 (X t)) = if s = t then 1 else 0)
    (D : Fin 71 → Derivation ℂ K71 K71)
    (hD : ∀ s t, D s (algebraMap Base71 K71 (X t)) = if s = t then 1 else 0)
    (s : Fin 71) (x : L71) :
    ι71 (D_L s x) = D s (ι71 x) := by
  let u₁ : L71 →ₐ[ℂ] TrivSqZeroExt K71 K71 :=
    { toFun := fun y => inl (ι71 y) + inr (ι71 (D_L s y))
      map_one' := by simp
      map_mul' := fun y z => by
        ext
        · simp [map_mul]
        · simp [map_mul, (D_L s).leibniz, snd_mul, smul_eq_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun y z => by ext <;> simp
      commutes' := fun c => by
        have hD0 : D_L s (algebraMap ℂ L71 c) = 0 := (D_L s).map_algebraMap c
        have ha : algebraMap ℂ (TrivSqZeroExt K71 K71) c = inl (algebraMap ℂ K71 c) := rfl
        rw [hD0, map_zero, inr_zero, add_zero, ι71.commutes c, ha] }
  let u₂ : L71 →ₐ[ℂ] TrivSqZeroExt K71 K71 :=
    { toFun := fun y => inl (ι71 y) + inr (D s (ι71 y))
      map_one' := by simp
      map_mul' := fun y z => by
        ext
        · simp [map_mul]
        · simp [map_mul, (D s).leibniz, snd_mul, smul_eq_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun y z => by ext <;> simp
      commutes' := fun c => by
        have hD0 : D s (algebraMap ℂ K71 c) = 0 := (D s).map_algebraMap c
        have ha : algebraMap ℂ (TrivSqZeroExt K71 K71) c = inl (algebraMap ℂ K71 c) := rfl
        rw [ι71.commutes c, hD0, inr_zero, add_zero, ha] }
  have heq : u₁ = u₂ := by
    apply IsLocalization.algHom_ext (Submonoid.powers discr71)
    apply MvPolynomial.algHom_ext
    intro t
    change inl (ι71 (algebraMap Base71 L71 (X t))) + inr (ι71 (D_L s (algebraMap Base71 L71 (X t)))) =
      inl (ι71 (algebraMap Base71 L71 (X t))) + inr (D s (ι71 (algebraMap Base71 L71 (X t))))
    rw [hDL s t, ι71_algebraMap, hD s t]
    split_ifs <;> simp
  have hx := congrArg (fun f : L71 →ₐ[ℂ] TrivSqZeroExt K71 K71 => (f x).snd) heq
  simpa [u₁, u₂] using hx

def col70 (j : Fin 70) : Fin 71 :=
  if h : j.val < 63 then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem evDual_PhiL_snd_left (s : Fin 63) :
    (fun r => (evDual (col70 (Fin.castAdd 7 s)) (PhiL r)).snd) =
      fun r => (densityMatrixZ r (Fin.castAdd 7 s) : ℂ) := by
  let t0 : Fin 71 := col70 (Fin.castAdd 7 s)
  have ht0_eq : t0 = Fin.castAdd 7 (Fin.castAdd 1 s) := by
    ext; simp [t0, col70, s.isLt]
  let ab := index8.symm (Fin.castAdd 1 s)
  let a := ab.1
  let b := ab.2
  have hab_idx : index8 (a, b) = Fin.castAdd 1 s := index8.apply_symm_apply _
  have hgen : generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71)) =
      frameC (Matrix.single a b 1) := by
    apply Matrix.ext
    intro i j
    have hiff : t0 = Fin.castAdd 7 (index8 (i, j)) ↔ a = i ∧ b = j := by
      rw [ht0_eq, Fin.castAdd_inj, ← hab_idx, index8.injective.eq_iff, Prod.mk.injEq]
    apply TrivSqZeroExt.ext
    · rw [(frameC_val _ _ _).1]
      change (evDual t0 (algebraMap Base71 L71 (X (Fin.castAdd 7 (index8 (i, j)))))).fst = _
      rw [evDual_algebraMap, aeval_X, w0_left]
      by_cases h : t0 = Fin.castAdd 7 (index8 (i, j)) <;> simp [h]
    · rw [(frameC_val _ _ _).2]
      change (evDual t0 (algebraMap Base71 L71 (X (Fin.castAdd 7 (index8 (i, j)))))).snd = _
      rw [evDual_algebraMap, aeval_X, Matrix.single_apply]
      by_cases hmatch : a = i ∧ b = j
      · rw [ite_eq_left (hiff.mpr hmatch), ite_eq_left hmatch]; simp
      · rw [ite_eq_right (hiff.not.mpr hmatch), ite_eq_right hmatch]; simp
  let δ : ℂ := if a = b then 1 else 0
  have hdiscr_ev : evDual t0 (algebraMap Base71 L71 discr71) = 1 + inr δ := by
    have h1 : evDual t0 (algebraMap Base71 L71 discr71) =
        (generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71))).det := by
      unfold discr71
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h1, hgen, det_frameC]
    congr 2
    by_cases hab : a = b
    · simp only [δ, ite_eq_left hab, hab, trace_single_eq_same]
    · simp only [δ, ite_eq_right hab, trace_single_eq_of_ne _ _ _ hab]
  have hinv_ev : evDual t0 (IsLocalization.Away.invSelf discr71) = 1 - inr δ := by
    have hmul : evDual t0 (algebraMap Base71 L71 discr71) *
        evDual t0 (IsLocalization.Away.invSelf discr71) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have hmul2 : (1 + inr δ : DualC) * (1 - inr δ : DualC) = 1 := by
      apply TrivSqZeroExt.ext <;> simp [snd_mul]
    rw [hdiscr_ev] at hmul
    have hu : IsUnit (1 + inr δ : DualC) := isUnit_iff_exists_inv.mpr ⟨1 - inr δ, hmul2⟩
    exact hu.mul_left_cancel (hmul.trans hmul2.symm)
  have hscale_frame : (scaleLast (IsLocalization.Away.invSelf discr71)).map (evDual t0).toRingHom =
      frameC (-(δ • Matrix.single (7 : Fin 8) (7 : Fin 8) (1 : ℂ))) := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · rw [(frameC_val _ _ _).1]
      change ((evDual t0) (scaleLast (IsLocalization.Away.invSelf discr71) i j)).fst = _
      by_cases hij : i = j
      · subst hij
        by_cases hi7 : i = 7
        · subst hi7; simp [scaleLast, hinv_ev]
        · simp [scaleLast, hi7]
      · simp [scaleLast, hij]
    · rw [(frameC_val _ _ _).2]
      change ((evDual t0) (scaleLast (IsLocalization.Away.invSelf discr71) i j)).snd = _
      by_cases hij : i = j
      · subst hij
        by_cases hi7 : i = 7
        · subst hi7; simp [scaleLast, hinv_ev]
        · simp [scaleLast, hi7, Ne.symm hi7]
      · simp [scaleLast, hij, show ¬((7 : Fin 8) = i ∧ (7 : Fin 8) = j) from
          fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)]
  have hG_ev : G71.map (evDual t0).toRingHom = frameC (basisDir (R := ℂ) a b) := by
    unfold G71
    rw [Matrix.map_mul, hscale_frame,
      show (generic71.map (algebraMap Base71 L71)).map (evDual t0).toRingHom =
        frameC (Matrix.single a b 1) by rw [Matrix.map_map]; exact hgen,
      frameC_mul_add]
    congr 1
    by_cases hab : a = b
    · simp only [δ, basisDir, ite_eq_left hab, one_smul]
      abel
    · simp only [δ, basisDir, ite_eq_right hab, zero_smul, neg_zero, zero_add]
  have htr : (basisDir (R := ℂ) a b).trace = 0 := by
    unfold basisDir
    split
    · rename_i h; rw [h, trace_sub, trace_single_eq_same, trace_single_eq_same, sub_self]
    · rename_i h; exact trace_single_eq_of_ne _ _ _ h
  have hc_ev : (evDual t0).toRingHom ∘
      (fun j => algebraMap Base71 L71 (X (Fin.natAdd 64 j))) =
      inlHom ℂ ℂ ∘ cartanWitness := by
    funext j
    have hne : t0 ≠ Fin.natAdd 64 j := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [ht0_eq, Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    have hge : ¬(64 + j.val < 64) := by omega
    simp [evDual_algebraMap, hne, w0, hge]
  have hPhi_ev : (evDual t0).toRingHom ∘ PhiL =
      pull4 (frameC (-basisDir (R := ℂ) a b)) (inlHom ℂ ℂ ∘ cartanEmbed cartanWitness) := by
    unfold PhiL
    have hadj : G71.adjugate.map (evDual t0).toRingHom = (G71.map (evDual t0).toRingHom).adjugate :=
      (evDual t0).toRingHom.map_adjugate G71
    rw [map_pull_ring, hadj, hG_ev, adjugate_frameC _ htr,
      map_cartanEmbed, hc_ev, ← map_cartanEmbed (inlHom ℂ ℂ)]
  have hsnd := congrArg (TrivSqZeroExt.snd ∘ ·) hPhi_ev
  rw [snd_pull_frameC] at hsnd
  funext r
  have hr := congrFun hsnd r
  rw [densityMatrixZ_left_cast]
  exact hr

theorem evDual_PhiL_snd_right (k : Fin 7) :
    (fun r => (evDual (col70 (Fin.natAdd 63 k)) (PhiL r)).snd) =
      fun r => (densityMatrixZ r (Fin.natAdd 63 k) : ℂ) := by
  let t0 : Fin 71 := col70 (Fin.natAdd 63 k)
  have ht0_eq : t0 = Fin.natAdd 64 k := by
    ext
    have hge : ¬(63 + k.val < 63) := by omega
    simp [t0, col70, hge]
    omega
  have hgen : generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71)) = 1 := by
    apply Matrix.ext
    intro i j
    have hne : t0 ≠ Fin.castAdd 7 (index8 (i, j)) := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [ht0_eq, Fin.val_natAdd, Fin.val_castAdd] at h1
      have := (index8 (i, j)).isLt
      omega
    change evDual t0 (algebraMap Base71 L71 (X (Fin.castAdd 7 (index8 (i, j))))) = (1 : Mat8 DualC) i j
    rw [evDual_algebraMap, aeval_X, ite_eq_right hne, add_zero, w0_left]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdiscr_ev : evDual t0 (algebraMap Base71 L71 discr71) = 1 := by
    have h1 : evDual t0 (algebraMap Base71 L71 discr71) =
        (generic71.map ((evDual t0).toRingHom.comp (algebraMap Base71 L71))).det := by
      unfold discr71
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h1, hgen, det_one]
  have hinv_ev : evDual t0 (IsLocalization.Away.invSelf discr71) = 1 := by
    have hmul : evDual t0 (algebraMap Base71 L71 discr71) *
        evDual t0 (IsLocalization.Away.invSelf discr71) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rwa [hdiscr_ev, one_mul] at hmul
  have hG_ev : G71.map (evDual t0).toRingHom = 1 := by
    unfold G71
    rw [Matrix.map_mul]
    have hgen' : (generic71.map (algebraMap Base71 L71)).map (evDual t0).toRingHom = 1 := by
      rw [Matrix.map_map]; exact hgen
    rw [hgen', Matrix.mul_one]
    apply Matrix.ext
    intro i j
    change evDual t0 (scaleLast (IsLocalization.Away.invSelf discr71) i j) = (1 : Mat8 DualC) i j
    by_cases hij : i = j
    · subst hij
      by_cases hi7 : i = 7
      · subst hi7; simp [scaleLast, hinv_ev]
      · simp [scaleLast, hi7]
    · simp [scaleLast, hij]
  have hPhi_ev : (evDual t0).toRingHom ∘ PhiL =
      pull4 (1 : Mat8 DualC) (cartanEmbed fun j =>
        evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j)))) := by
    unfold PhiL
    have hadj : G71.adjugate.map (evDual t0).toRingHom = (G71.map (evDual t0).toRingHom).adjugate :=
      (evDual t0).toRingHom.map_adjugate G71
    rw [map_pull_ring, hadj, hG_ev, Matrix.adjugate_one, map_cartanEmbed]
    rfl
  have hsnd := congrArg (TrivSqZeroExt.snd ∘ ·) hPhi_ev
  rw [snd_pull_one_dual] at hsnd
  funext r
  rw [densityMatrixZ_right_cast]
  have hr := congrFun hsnd r
  change (evDual t0 (PhiL r)).snd = (cartanEmbed (fun j =>
    evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j)))) r).snd at hr
  rw [hr]
  simp only [cartanEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change sndHom ℂ ℂ (∑ j : Fin 7,
    evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j))) * (cartanBasis j r : DualC)) = _
  rw [map_sum, Finset.sum_eq_single k]
  · have hge : ¬(64 + k.val < 64) := by omega
    have hev : evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 k))) =
        inl (cartanWitness k) + inr 1 := by
      simp [evDual_algebraMap, ht0_eq, w0, hge]
    rw [hev]
    change ((inl (cartanWitness k) + inr 1) * inlHom ℂ ℂ (cartanBasis k r : ℂ)).snd = _
    simp [snd_mul, mul_comm]
  · intro j _ hjk
    have hne : t0 ≠ Fin.natAdd 64 j := by
      intro heq
      apply hjk
      have h1 := congrArg Fin.val heq
      simp only [ht0_eq, Fin.val_natAdd] at h1
      exact Fin.ext (by omega)
    have hge : ¬(64 + j.val < 64) := by omega
    have hev : evDual t0 (algebraMap Base71 L71 (X (Fin.natAdd 64 j))) = inl (cartanWitness j) := by
      simp [evDual_algebraMap, hne, w0, hge]
    rw [hev]
    change (inl (cartanWitness j) * inlHom ℂ ℂ (cartanBasis j r : ℂ)).snd = 0
    simp [snd_mul]
  · simp

end DualJets

end
end FormalChemResearch.CoupledCluster.Exterior.Reflection
