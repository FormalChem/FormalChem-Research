module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearFiniteHartree
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRotationHaar

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Slater
open MeasureTheory OAI.CoulombAtom Rotation
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 450000
variable {ι : Type} [Fintype ι] {M : ℕ}

def rotOrb (R : G) (u : Orbital) : Orbital where
  f x := u.f (act R x)
  df a x := ∑ b, act R (spaceDirections a) b * u.df b (act R x)

theorem weak_direction {u : Orbital} (h : Regular u) (v : Space) :
    IsWeakDerivative v (fun x => (u.f x : ℂ))
      (fun x => ((∑ b, v b * u.df b x : ℝ) : ℂ)) := by
  intro φ hφ hc
  have hv : ∑ b, v b • spaceDirections b = v := by
    ext a
    simp [spaceDirections,Pi.single_apply]
  have he (x) : lineDeriv ℝ φ x v = ∑ b, v b * lineDeriv ℝ φ x (spaceDirections b) := by
    have hφ' := hφ.differentiable (by simp) x
    simp only [hφ'.lineDeriv_eq_fderiv]
    exact (congrArg (fderiv ℝ φ x) hv).symm.trans (by simp [map_sum])
  have hi (b) : Integrable (fun x => (v b : ℂ) *
      (u.f x * Complex.ofReal (lineDeriv ℝ φ x (spaceDirections b)))) :=
    (h.1.integrable_mul (test_deriv_memLp hφ hc (spaceDirections b))).const_mul _
  have hj (b) : Integrable (fun x => (v b : ℂ) * (u.df b x * (φ x : ℂ))) :=
    ((h.2.1 b).integrable_mul (test_memLp hφ hc)).const_mul _
  simp only [he,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum,
    mul_assoc,mul_left_comm (Complex.ofReal (u.f _)) (Complex.ofReal (v _))]
  rw [integral_finsetSum _ (fun b _ => hi b),integral_finsetSum _ (fun b _ => hj b),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hd : IsWeakDerivative (spaceDirections b) _ _ := h.2.2 b
  rw [integral_const_mul,integral_const_mul,hd φ hφ hc,mul_neg]

theorem Regular.rot {u : Orbital} (h : Regular u) (R : G) : Regular (rotOrb R u) := by
  refine ⟨h.1.comp_measurePreserving (mp R),fun a => ?_,fun a => ?_⟩
  · simp only [rotOrb,Complex.ofReal_sum,Complex.ofReal_mul]
    exact memLp_finsetSum _ fun b _ =>
      ((h.2.1 b).comp_measurePreserving (mp R)).const_mul _
  exact (weak_direction h (act R (spaceDirections a))).pullback
    (Unitary.linearIsometryEquiv R).toContinuousLinearEquiv (mp R) rfl

theorem rot_sq (R : G) (g : Fin 3 → ℝ) :
    ∑ a, (∑ b, act R (spaceDirections a) b * g b)^2 = ∑ b, g b ^ 2 := by
  let v : Space := WithLp.toLp 2 g
  let O := Unitary.linearIsometryEquiv R
  have he (a : Fin 3) : (∑ b, act R (spaceDirections a) b * g b) = O.symm v a := by
    calc
      _ = ⟪act R (spaceDirections a),v⟫_ℝ := by simp [PiLp.inner_apply,v,mul_comm]
      _ = ⟪spaceDirections a,O.symm v⟫_ℝ := by
        rw [← O.inner_map_map (spaceDirections a) (O.symm v), O.apply_symm_apply]
        rfl
      _ = _ := by rw [spaceDirections,EuclideanSpace.inner_single_left,map_one,one_mul]
  simp_rw [he]
  rw [← EuclideanSpace.real_norm_sq_eq,O.symm.norm_map,EuclideanSpace.real_norm_sq_eq]

theorem act_integral (R : G) (f : Space → ℝ) : (∫ x, f (act R x)) = ∫ x, f x :=
  (mp R).integral_comp (Unitary.linearIsometryEquiv R).toHomeomorph.measurableEmbedding f

theorem rot_kinetic {u : Orbital} (hu : Regular u) (R : G) :
    kinetic (rotOrb R u) = kinetic u := by
  unfold kinetic
  rw [← integral_finsetSum _ (fun a _ => ((hu.rot R).dmem a).integrable_sq),
    ← integral_finsetSum _ (fun a _ => (hu.dmem a).integrable_sq),
    ← act_integral R (fun x => ∑ a, u.df a x ^ 2)]
  exact integral_congr_ae (ae_of_all _ fun x => rot_sq R (fun b => u.df b (act R x)))

theorem rot_nuclear (u : Orbital) (R : G) : nuclear (rotOrb R u) = nuclear u := by
  unfold nuclear
  rw [← act_integral R (fun x => u.f x ^ 2 / ‖x‖)]
  simp only [rotOrb,norm_act]

theorem Contractive.rot {u : ι → Orbital} (h : Contractive u) (R : G) :
    Contractive (fun i => rotOrb R (u i)) := by
  intro f hf
  let O := Unitary.linearIsometryEquiv R
  let g := f ∘ O.symm
  have he (x) : g (act R x) = f x := congrArg f (O.symm_apply_apply x)
  have hm : mass g = mass f := by
    unfold mass
    rw [← act_integral R (fun x => g x ^ 2)]
    simp only [he]
  have ht (i) : overlap g (u i).f = overlap f (rotOrb R (u i)).f := by
    unfold overlap
    rw [← act_integral R (fun x => g x * (u i).f x)]
    simp only [he,rotOrb]
  have hh := h g (hf.comp_measurePreserving O.symm.measurePreserving)
  simpa only [ht,hm] using hh

def rotTrial (R : Fin M → G) (u : Fin 2 → ι → Orbital) (s : Fin 2)
    (j : Fin M × ι) :=
  scaleOrb (Real.sqrt (M : ℝ))⁻¹ (rotOrb (R j.1) (u s j.2))

omit [Fintype ι] in
theorem rotTrial_reg {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i))
    (R : Fin M → G) (s j) : Regular (rotTrial R u s j) :=
  ((hu _ _).rot _).scale _

theorem rotTrial_contractive {u : Fin 2 → ι → Orbital} (hp : ∀ s, Contractive (u s))
    (R : Fin M → G) (hM : 0 < M) (s) : Contractive (rotTrial R u s) := by
  intro f hf
  have eq (r : Fin M) (i : ι) :
      overlap f (rotTrial R u s (r,i)).f =
        (Real.sqrt (M : ℝ))⁻¹ * overlap f (rotOrb (R r) (u s i)).f := by
    simp only [overlap,rotTrial,scaleOrb,mul_left_comm (f _),integral_const_mul]
  rw [Fintype.sum_prod_type]
  simp only [eq,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg M),← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun r _ => (hp s).rot (R r) f hf) (by positivity))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

def averageDensity (R : Fin M → G) (ρ : Space → ℝ) (x : Space) :=
  (M : ℝ)⁻¹ * ∑ r, ρ (act (R r) x)

theorem rotTrial_density (u : Fin 2 → ι → Orbital) (R : Fin M → G) :
    frameDensity (rotTrial R u) = averageDensity R (frameDensity u) := by
  funext x
  simp only [frameDensity,rotTrial,scaleOrb,rotOrb,Fintype.sum_prod_type,mul_pow,
    inv_pow,Real.sq_sqrt (Nat.cast_nonneg M),← Finset.mul_sum,averageDensity]
  rw [Finset.sum_comm]

theorem frameT_eq {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i)) :
    frameT u = (∑ s, ∑ i, kinetic (u s i)) / 2 := by
  have hi a s := integrable_finsetSum Finset.univ (fun i _ => ((hu s i).dmem a).integrable_sq)
  simp only [frameT,frameGradient,kinetic,integral_finsetSum _ (fun s _ => hi _ s),
    integral_finsetSum _ (fun i _ => ((hu _ i).dmem _).integrable_sq)]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem rotTrial_kinetic {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i))
    (R : Fin M → G) (hM : 0 < M) : frameT (rotTrial R u) = frameT u := by
  have hs (v : Orbital) : kinetic (scaleOrb (Real.sqrt (M : ℝ))⁻¹ v) = (M : ℝ)⁻¹ * kinetic v := by
    simp only [kinetic,scaleOrb,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg M),
      integral_const_mul,Finset.mul_sum]
  rw [frameT_eq (rotTrial_reg hu R),frameT_eq hu]
  simp only [Fintype.sum_prod_type,rotTrial,hs,rot_kinetic (hu _ _),← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ (by positivity : (M : ℝ) ≠ 0),one_mul]


open Occupation Filter
open scoped Topology

variable {n : ℕ} {α : Type} {p : Space → ℝ} {L : NNReal}

def graphOrb (F : fermionGraph (n+1)) (B : HilbertBasis α ℂ (TailL2 n)) (p : Space → ℝ)
    (i : Fin (n+1)) (m : α) (s : Fin 2) (b : Bool) :=
  localize p (splitOrb (sliceFn i (graphFormVector F).value (B m) s)
    (fun a => sliceFn i (fun σ => (graphFormVector F).gradient σ i a) (B m) s) b)

def graphTrial (F : fermionGraph (n+1)) (B : HilbertBasis α ℂ (TailL2 n)) (p : Space → ℝ)
    (S : Finset α) (s : Fin 2) (j : Fin (n+1) × ↥S × Bool) :=
  graphOrb F B p j.1 j.2.1 s j.2.2

theorem graphTrial_reg (F : fermionGraph (n+1)) (B : HilbertBasis α ℂ (TailL2 n))
    (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) (S : Finset α) :
    ∀ s j, Regular (graphTrial F B p S s j) := by
  have hu := graphFormVector_sobolev F
  intro s j
  exact (split_regular (sliceFn_mem hu.1 j.1 (B j.2.1) s)
    (fun a => sliceFn_mem (fun σ => hu.2.1 σ j.1 a) j.1 (B j.2.1) s)
    (fun a => graph_slice_weak F j.1 a (B j.2.1) s) j.2.2).localize hp hb

theorem graphTrial_contractive (F : fermionGraph (n+1)) (hm : formMass (graphFormVector F) = 1)
    (B : HilbertBasis α ℂ (TailL2 n)) (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1)
    (S : Finset α) (s : Fin 2) : Contractive (graphTrial F B p S s) := by
  intro f hf
  let N := ((n+1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have he (i : Fin (n+1)) (j : ↥S × Bool) :
      overlap f (localize p (frameOrb i (graphFormVector F) (B j.1) s j.2)).f =
      Real.sqrt N * overlap f (graphTrial F B p S s (i,j)).f := by
    unfold overlap
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [graphTrial,graphOrb,localize,frameOrb,scaleOrb,N]; ring)
  have hi (i : Fin (n+1)) :
      N * (∑ j : ↥S × Bool, overlap f (graphTrial F B p S s (i,j)).f ^ 2) ≤ mass f := by
    have ht := (graph_spin_frame F hm i B S s hp hb).2 f hf
    simpa only [he,mul_pow,Real.sq_sqrt hN.le,← Finset.mul_sum] using ht
  rw [Fintype.sum_prod_type]
  apply le_of_mul_le_mul_left _ hN
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

def graphDensity (F : fermionGraph (n+1)) (x : Space) :=
  ∑ s, ∑ i, rowDensity i (graphFormVector F).value s x

theorem graphTrial_density (F : fermionGraph (n+1)) (B : HilbertBasis α ℂ (TailL2 n))
    (p : Space → ℝ) (S : Finset α) (x : Space) :
    frameDensity (graphTrial F B p S) x =
      (p x)^2 * ∑ s, ∑ i, ∑ m ∈ S, ‖sliceFn i (graphFormVector F).value (B m) s x‖^2 := by
  simp only [frameDensity,graphTrial,graphOrb,localize,splitOrb,Fintype.sum_prod_type,mul_pow,
    ← Finset.mul_sum,split_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subtype S (fun _ => Iff.rfl)
    (fun m => ‖sliceFn i (graphFormVector F).value (B m) s x‖^2)).symm

theorem graphTrial_density_limit (F : fermionGraph (n+1)) (B : HilbertBasis α ℂ (TailL2 n))
    (p : Space → ℝ) :
    ∀ᵐ x, Tendsto (fun S : Finset α => frameDensity (graphTrial F B p S) x)
      atTop (𝓝 ((p x)^2 * graphDensity F x)) := by
  have hu := graphFormVector_sobolev F
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun s =>
    slice_parseval hu.1 i B s] with x hx
  simp only [graphTrial_density,graphDensity]
  exact (tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun i _ =>
    (show Tendsto _ _ _ from hx i s)).const_mul _

theorem graphTrial_density_le (F : fermionGraph (n+1)) (B : HilbertBasis α ℂ (TailL2 n))
    (p : Space → ℝ) (S : Finset α) :
    frameDensity (graphTrial F B p S) ≤ᵐ[volume] fun x => (p x)^2 * graphDensity F x := by
  filter_upwards [graphTrial_density_limit F B p] with x hx
  apply ge_of_tendsto hx
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [graphTrial_density,graphTrial_density]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _) (sq_nonneg _)

def localKinetic (F : fermionGraph (n+1)) (p : Space → ℝ) :=
  (∑ i, ∑ a, ∑ σ, ∫ x, ‖localField i p (fun y => lineDeriv ℝ p y (spaceDirections a))
    (fun s => (graphFormVector F).gradient s i a) (graphFormVector F).value σ x‖^2) / 2

theorem graphTrial_kinetic [Countable α] (F : fermionGraph (n+1))
    (B : HilbertBasis α ℂ (TailL2 n)) (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun S => frameT (graphTrial F B p S)) atTop (𝓝 (localKinetic F p)) := by
  let g := fun i a s => (graphFormVector F).gradient s i a
  let f := (graphFormVector F).value
  let q := fun a y => lineDeriv ℝ p y (spaceDirections a)
  let W := fun i a m s x =>
    (p x : ℂ)*sliceFn i (g i a) (B m) s x + (q a x : ℂ)*sliceFn i f (B m) s x
  have hsum (i a) : HasSum (fun m => ∑ s, ∫ x, ‖W i a m s x‖^2)
      (∑ σ, ∫ x, ‖localField i p (q a) (g i a) f σ x‖^2) :=
    localized_gradient_series F i a B hp hb
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun a _ => hsum i a
  have hv (i a m s x) :
      ∑ b, (graphOrb F B p i m s b).df a x ^ 2 = ‖W i a m s x‖^2 := by
    rw [← split_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases b <;> simp [graphOrb,localize,splitOrb,part,W,g,f,q]
  have ht : Tendsto (fun S : Finset α => ∑ m ∈ S, ∑ i, ∑ a, ∑ s, ∫ x, ‖W i a m s x‖^2)
      atTop (𝓝 (∑ i, ∑ a, ∑ σ, ∫ x, ‖localField i p (q a) (g i a) f σ x‖^2)) := hs
  refine (ht.div_const 2).congr fun S => ?_
  rw [frameT_eq (graphTrial_reg F B hp hb S)]
  congr 1
  rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
  simp only [Fintype.sum_prod_type,kinetic,graphTrial]
  have hi (i a) (m : ↥S) s b :
      Integrable (fun x => (graphOrb F B p i m s b).df a x ^ 2) :=
    ((graphTrial_reg F B hp hb S s (i,m,b)).dmem a).integrable_sq
  have he (i a) (m : ↥S) s : (∫ x, ‖W i a m s x‖^2) =
      ∑ b, ∫ x, (graphOrb F B p i m s b).df a x ^ 2 := by
    rw [← integral_finsetSum _ (fun b _ => hi i a m s b)]
    exact integral_congr_ae (ae_of_all _ fun x => (hv i a m s x).symm)
  simp_rw [he]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm


theorem localKinetic_one (F : fermionGraph (n+1)) :
    localKinetic F (fun _ => 1) = formKinetic (graphFormVector F) := by
  have he (x v : Space) : lineDeriv ℝ (fun _ : Space => (1:ℝ)) x v = 0 := by
    rw [(differentiableAt_const (c := (1:ℝ))).lineDeriv_eq_fderiv]
    simp
  simp only [localKinetic,localField,he,Complex.ofReal_zero,Complex.ofReal_one,
    zero_mul,one_mul,add_zero,formKinetic,div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end
end AtomicIonization.Unconditional.Slater
