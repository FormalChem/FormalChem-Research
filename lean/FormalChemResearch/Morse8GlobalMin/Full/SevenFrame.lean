module

public import FormalChemResearch.Morse8GlobalMin.Full.SevenNewton

@[expose] public section


/-! Reconstruct the triangular chart from the three independent anchor
vectors at vertices 1, 2, 5. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness Matrix
set_option maxHeartbeats 2700000

abbrev Vertex7 := Fin 7
abbrev Table7 := Vertex7 → Vertex7 → ℝ

noncomputable def based (X : Septet) : Points 3 7 :=
  Matrix.of fun i a => X i a-X 0 a

noncomputable def inner7 (X : Septet) (i j : Vertex7) :=
  (sqDist X 0 i + sqDist X 0 j - sqDist X i j)/2

theorem inner7_eq (X : Septet) (i j : Vertex7) :
    inner7 X i j = ∑ a, based X i a * based X j a := by
  simp only [inner7,sqDist,based,of_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem inner7_symm (X : Septet) (i j : Vertex7) : inner7 X i j = inner7 X j i := by
  rw [inner7_eq,inner7_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def pivots : Fin 3 → Vertex7 := ![1,2,5]

private theorem place (X : Septet) (Y : Points 3 7)
    (eq : ∀ i j, inner7 X i (pivots j) = ∑ a, Y i a * Y (pivots j) a)
    (hu : IsUnit (Matrix.of fun i a => Y (pivots i) a).det) : congruent X Y := by
  let A := based X
  let B : OrthogonalMatrix 3 := Matrix.of fun i a => A (pivots i) a
  let C : OrthogonalMatrix 3 := Matrix.of fun i a => Y (pivots i) a
  have hb : A * Bᵀ = Y * Cᵀ := by
    ext i j
    exact (inner7_eq X i _).symm.trans (eq i j)
  have hc : B * Bᵀ = C * Cᵀ := by
    ext i j
    exact congrFun (congrFun hb (pivots i)) j
  have hv : IsUnit Cᵀ.det := by rw [det_transpose]; exact hu
  let Q := Bᵀ * Cᵀ⁻¹
  have hq : Q ∈ orthogonalGroup (Fin 3) ℝ := by
    apply (mem_orthogonalGroup_iff' _ _).mpr
    dsimp only [Q]
    rw [transpose_mul,transpose_transpose,transpose_nonsing_inv,transpose_transpose,
      Matrix.mul_assoc,← Matrix.mul_assoc B,hc,Matrix.mul_assoc C,mul_nonsing_inv _ hv,
      Matrix.mul_one,nonsing_inv_mul _ hu]
  have hy : A * Q = Y := by
    unfold Q
    rw [← Matrix.mul_assoc,hb,mul_nonsing_inv_cancel_right _ _ hv]
  refine ⟨Equiv.refl _,⟨⟨Q,hq⟩,fun a => -∑ j, X 0 j * Q j a⟩,?_⟩
  refine Eq.trans ?_ hy
  ext i a
  change (∑ j, X i j * Q j a) + -(∑ j, X 0 j * Q j a) =
    ∑ j, (X i j-X 0 j)*Q j a
  simp only [sub_mul,Finset.sum_sub_distrib]
  rfl

noncomputable section

def axisA (g : Table7) := Real.sqrt (g 1 1)
def colA (g : Table7) (i : Vertex7) := g i 1 / axisA g
def remA (g : Table7) (i j : Vertex7) := g i j - colA g i * colA g j
def axisB (g : Table7) := Real.sqrt (remA g 2 2)
def colB (g : Table7) (i : Vertex7) := remA g i 2 / axisB g
def remB (g : Table7) (i j : Vertex7) := remA g i j - colB g i * colB g j
def axisC (g : Table7) := Real.sqrt (remB g 5 5)
def colC (g : Table7) (i : Vertex7) := remB g i 5 / axisC g
def chartPoint (g : Table7) : Points 3 7 :=
  Matrix.of fun i => ![colA g i,colB g i,colC g i]

end

private theorem sqrt_div {r : ℝ} (hp : 0 < Real.sqrt r) : r/Real.sqrt r = Real.sqrt r := by
  rw [div_eq_iff hp.ne',← pow_two,Real.sq_sqrt (Real.sqrt_pos.mp hp).le]

theorem place_chart (X : Septet) {g : Table7} (hg : g = inner7 X)
    (ha : 0 < axisA g) (hb : 0 < axisB g) (hc : 0 < axisC g) :
    congruent X (chartPoint g) ∧
    ∀ i j, i.val ≤ j.val → chartPoint g i j = 0 := by
  have hs (i j) : g i j = g j i := hg ▸ inner7_symm X i j
  have h₁ : colA g 1 = axisA g := sqrt_div ha
  have h₂ : colB g 2 = axisB g := sqrt_div hb
  have h₅ : colC g 5 = axisC g := sqrt_div hc
  have he₁ (i) : colA g i*axisA g = g i 1 := div_mul_cancel₀ _ ha.ne'
  have he₂ (i) : colB g i*axisB g = remA g i 2 := div_mul_cancel₀ _ hb.ne'
  have he₅ (i) : colC g i*axisC g = remB g i 5 := div_mul_cancel₀ _ hc.ne'
  have h1 (i) : remA g 1 i = 0 := by rw [remA,h₁,mul_comm,he₁,hs,sub_self]
  have h12 : colB g 1 = 0 := by rw [colB,h1,zero_div]
  have h13 : colC g 1 = 0 := by rw [colC,remB,h1,h12,zero_mul,sub_self,zero_div]
  have h23 : colC g 2 = 0 := by
    have hr : remA g 2 5 = remA g 5 2 := by rw [remA,remA,hs,mul_comm]
    rw [colC,remB,h₂,mul_comm,he₂,hr,sub_self,zero_div]
  constructor
  · apply place
    · intro i j
      rw [← hg]
      fin_cases j <;> simp [chartPoint,pivots,Fin.sum_univ_succ,h₁,h₂,h₅,h12,h13,h23,he₁,he₂,he₅]
      · unfold remA
        ring
      · unfold remB remA
        ring
    · rw [det_fin_three]
      simp [chartPoint,pivots,h₁,h₂,h₅,h12,h13,h23,ha.ne',hb.ne',hc.ne']
  · have h0 (i) : g 0 i = 0 := by simp [hg,inner7,sqDist]
    have hA : colA g 0 = 0 := by rw [colA,h0,zero_div]
    have hB : colB g 0 = 0 := by simp [colB,remA,h0,hA]
    have hC : colC g 0 = 0 := by simp [colC,remB,remA,h0,hA,hB]
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals simp [chartPoint,hA,hB,hC,h12,h13,h23]

end Morse8
