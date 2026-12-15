import Conjectures.CoupledCluster.Stage12CCdeg.Evaluation
import Conjectures.CoupledCluster.Stage12CCdeg.Incidence
import Conjectures.CoupledCluster.Stage12CCdeg.Polarization

/-! A sufficient slice criterion. The geometric input is restriction of cycles
of codimension at most three to the plane in the full-rank bundle chart.
The ambient projective space has dimension 89, whereas the base has dimension 74. -/

noncomputable section
namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD CCInfiniteFamiliesAndPfaffian MvPolynomial

variable {K : Type} [Field K]

def base410 (K : Type) [Field K] := {x : Fin 90 → K | ∀ r, z410Quadric x r = 0}

theorem base_dimension_lower (K : Type) [Field K] [IsAlgClosed K] :
    75 ≤ krullDim (base410 K) := by
  let f : Fin 15 → MvPolynomial (Fin 90) K := z410Quadric X
  have he (x : Fin 90 → K) (r) : eval x (f r) = z410Quadric x r := by
    simp [f,z410Quadric,localCoords,crossPf,coord]
  have hz (r) : eval 0 (f r) = 0 := by
    rw [he]; simp [z410Quadric,localCoords,crossPf,coord]
  have hb := krullDim_zeroLocus_lower f hz
  rw [Fintype.card_fin,Fintype.card_fin,show zeroLocus K (Ideal.span (Set.range f)) =
      base410 K by
    ext x
    rw [zeroLocus_span]
    simp only [base410, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval, he]] at hb
  omega

theorem D8_conical (x : Fin 90 → K) (hx : x ∈ D8 K) (c : K) : c • x ∈ D8 K := by
  constructor
  · intro r
    have hu : uHalf (c • x) = c • uHalf x := rfl
    have hw : wHalf (c • x) = c • wHalf x := rfl
    rw [z410_bilinear,hu,hw,map_smul,map_smul,LinearMap.smul_apply,← z410_bilinear,
      hx.1 r,smul_zero,smul_zero]
  · have he : z511FiberMatrix (c • x) = c • z511FiberMatrix x := by
      have hd (w : Fin 6 → K) (a b : Fin 4) :
          dualSkew (c • w) a b = c • dualSkew w a b := by
        fin_cases a <;> fin_cases b <;> simp [dualSkew]
      ext i j
      let e : Fin 4 × Fin 15 ≃ Fin 60 := finProdFinEquiv
      obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective i
      obtain ⟨⟨b,v⟩,rfl⟩ := e.surjective j
      unfold e
      rw [Matrix.smul_apply, block_entry, block_entry, smul_comm c]
      exact congrArg (vSign u v • ·) (hd _ a b)
    rw [he]
    by_cases h : c = 0
    · simp [h]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr h)]
    exact hx.2

theorem D8_closure_rank (x : Fin 90 → K) (hx : x ∈ zeroLocus K (vanishingIdeal K (D8 K))) :
    (z511FiberMatrix x).rank ≤ 52 := by
  by_contra! hn
  obtain ⟨p,hp⟩ := Pivot.exists_of_rank (z511FiberMatrix x) rfl
  let m : MvPolynomial (Fin 90) K := (p.block (CCInfiniteFamiliesAndPfaffian.z511FiberMatrix (X (R := K)))).det
  have he (z : Fin 90 → K) : aeval z m = (p.block (z511FiberMatrix z)).det := by
    rw [aeval_eq_eval]
    unfold m
    rw [RingHom.map_det]
    have hh : (eval z).mapMatrix (CCInfiniteFamiliesAndPfaffian.z511FiberMatrix (X (R := K))) = z511FiberMatrix z := by
      rw [map_fibre]; simp [Function.comp_def]
    rw [← hh]
    rfl
  apply hp
  rw [← he]
  apply hx
  intro y hy
  rw [he]
  exact not_ne_iff.mp fun h => hn.not_ge ((p.rank_le _ h).trans hy.2)

/-- Explicit geometric hypothesis, separated from the finite evaluation certificate.
On the rank-30 bundle chart the pullback of each positive multiple of H^c
to the linear three-space is nonzero for c ≤ 3. -/
def SliceRestriction (K : Type) [Field K] : Prop :=
  ∀ L : (Fin 4 → K) →ₗ[K] (Fin 90 → K), Function.Injective L →
    (∀ t, L t ∈ base410 K) → (∀ t, t ≠ 0 → fullChart (L t)) →
    ∀ S : Set (Fin 90 → K), S ⊆ base410 K → (∀ x ∈ S, ∀ c : K, c • x ∈ S) →
    72 ≤ krullDim S → ∃ t : Fin 4 → K, t ≠ 0 ∧ L t ∈ zeroLocus K (vanishingIdeal K S)

theorem b8_criterion [CharZero K] (hgeom : SliceRestriction K) (hpolar : polarSurjective K)
    (havoid : ∀ x : Fin 4 → K, x ≠ 0 → 54 ≤ (z511FiberMatrix (plane x)).rank) :
    krullDim (D8 K) ≤ 71 := by
  by_contra! h
  obtain ⟨t,ht,hm⟩ := hgeom (planeMap K) (plane_injective (by norm_num))
    z410_L_containment (fullChart_of_polar hpolar) (D8 K) (fun _ hx => hx.1) D8_conical h
  exact (show ¬54 ≤ 52 by decide) ((havoid t ht).trans (D8_closure_rank _ hm))

theorem b8_codim_D8_ge_four [CharZero K] [IsAlgClosed K] {p : ℕ}
    (T : Exponents → Fin 4 → ℤ) (P : PfaffianData) (hs : P.squareIdentity K)
    (hd : ((evalMatrix T P).det : ZMod p) ≠ 0) (hgeom : SliceRestriction K)
    (hpolar : polarSurjective K) :
    krullDim (D8 K) + 4 ≤ krullDim (base410 K) ∧ krullDim (incidence8 K) < 80 := by
  have hb := b8_criterion hgeom hpolar (rank54_charZero_of_evaluation T P hs hd)
  exact ⟨by have := base_dimension_lower K; omega, z511_no_excess_over_D8 hb⟩

end W4_CoupledCluster.Stage12CCdeg
