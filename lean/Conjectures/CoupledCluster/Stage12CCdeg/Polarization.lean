import Conjectures.CoupledCluster.Stage12CCdeg.Plane

/-! The bundle chart is detected by the polar map in the W variables.
A right inverse for diagonal quadratic targets already suffices. -/
noncomputable section
namespace W4_CoupledCluster.Stage12CCdeg

variable {K : Type} [Field K]

def planeMap (K : Type) [Field K] : (Fin 4 → K) →ₗ[K] (Fin 90 → K) where
  toFun := plane
  map_add' x y := by ext i; simp [plane,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [plane,Finset.mul_sum,mul_assoc]

theorem plane_dimension (K : Type) [Field K] [CharZero K] :
    Module.finrank K (planeMap K).range = 4 := by
  have hi : Function.Injective (planeMap K) := plane_injective (by norm_num)
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin]

def fullChart (x : Fin 90 → K) : Prop :=
  Function.Surjective (fun w : Half K => fun r => phi r (uHalf x) w)

def uVector (K : Type) [Field K] (i : Fin 4) :=
  uHalf (fun a => (planeBasis i a : K))

/-- The symmetric targets include just the ten unordered index pairs.
Off-diagonal equations are symmetric, and diagonal equations carry a factor two. -/
def polarSurjective (K : Type) [Field K] : Prop :=
  ∀ b : Fin 4 → Fin 4 → Fin 15 → K, (∀ i j, b i j = b j i) →
    ∃ w : Fin 4 → Half K, ∀ i j r,
      phi r (uVector K i) (w j) + phi r (uVector K j) (w i) = b i j r

theorem fullChart_of_polar [CharZero K] (hp : polarSurjective K) (t : Fin 4 → K) (ht : t ≠ 0) :
    fullChart (plane t) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ht
  change t k ≠ 0 at hk
  intro y
  let b (i j : Fin 4) (r : Fin 15) := if i = k ∧ j = k then 2 * y r / (t k * t k) else 0
  obtain ⟨w,hw⟩ := hp b (by intro i j; simp [b, and_comm])
  refine ⟨∑ i, t i • w i,?_⟩
  funext r
  have hu : uHalf (plane t) = ∑ i, t i • uVector K i := by
    funext v h; simp [Finset.sum_apply, uVector, plane, uHalf, coord]
  change phi r (uHalf (plane t)) _ = _
  rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  let f (i j : Fin 4) := t i * (t j * phi r (uVector K j) (w i))
  change ∑ i, ∑ j, f i j = _
  have he (i j) : f i j + f j i = t i * t j * b i j r := by
    rw [← hw]
    unfold f
    ring
  apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib,he]
  rw [Finset.sum_eq_single k]
  · simp [b, mul_ite]
    field_simp
  · intro i _ hi; simp [b,hi]
  · simp

end W4_CoupledCluster.Stage12CCdeg
