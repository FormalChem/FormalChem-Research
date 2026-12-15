import Conjectures.CoupledCluster.Stage12CCdeg.Graph
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCGeneralCCDBreakdown

noncomputable section

namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD Stage11CCSD.Four CCGeneralCCDBreakdown MvPolynomial

variable {K : Type} [Field K]

def q44 (x : Doubles K) := (2:K)⁻¹ * pairing K x x

def quadric44 (K : Type) [Field K] : MvPolynomial B K :=
  C (2:K)⁻¹ * wedge rfl X X top4

theorem eval_quadric44 (x : Doubles K) : eval x (quadric44 K) = q44 x := by
  rw [quadric44, map_mul, eval_C, map_wedge, show eval x ∘ X = x by funext; simp]
  rfl

variable [CharZero K]

theorem q44_nonzero (K : Type) [Field K] [CharZero K] : ∃ y : Doubles K, q44 y ≠ 0 := by
  obtain ⟨z,_,w,_,hne⟩ := exists_pair (0 : Singles K)
  by_contra! hz
  have h (x : Doubles K) : pairing K x x = 0 :=
    (mul_eq_zero.mp (hz x)).resolve_left (by norm_num)
  have e := h (z+w)
  simp only [map_add, LinearMap.add_apply, h, pairing_symm w z] at e
  exact hne (by linear_combination e / 2)

theorem ccsd_44_singles_off_degree_two (K : Type) [Field K] [CharZero K] :
    (quadric44 K).totalDegree = 2 ∧
    ∀ d : Doubles K, pt 0 d ∈ ccsdZeroLocus K 4 4 ↔ eval d (quadric44 K) = 0 := by
  constructor
  · have hh : IsHomogeneous (quadric44 K) 2 := by
      unfold quadric44
      apply IsHomogeneous.mul (m := 0) (n := 2) (isHomogeneous_C _ _)
      apply IsHomogeneous.sum
      intro a _
      split
      · have he : (-1 : MvPolynomial B K) ^ crossings a (rest a top4 (by assumption) (show 4=2+2 from rfl)) =
            C ((-1:K) ^ crossings a (rest a top4 (by assumption) (show 4=2+2 from rfl))) := by
          rw [map_pow, map_neg, map_one]
        dsimp only
        rw [he]
        exact (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
      · exact isHomogeneous_zero _ _ _
    apply hh.totalDegree
    obtain ⟨y,hy⟩ := q44_nonzero K
    exact fun h => hy (by rw [← eval_quadric44, h, map_zero])
  · intro d
    have h : pt (0 : Singles K) d ∈ singlesOff K 4 4 := fun _ => rfl
    rw [← show pt 0 d ∈ singlesOff K 4 4 ∩ ccsdZeroLocus K 4 4 ↔
        pt 0 d ∈ ccsdZeroLocus K 4 4 from and_iff_right h, ccsd_singles_off_eq_ccd, eval_quadric44]
    change (_ ∧ ∀ z : Exc 4 4 4, wedge rfl d d z = 0) ↔ (2:K)⁻¹ * wedge rfl d d top4 = 0
    rw [and_iff_right h, mul_eq_zero, or_iff_right (by norm_num : (2:K)⁻¹ ≠ 0)]
    exact ⟨fun h => h _, fun h z => by rw [quad_unique z]; exact h⟩

def good44 (x y : Doubles K) :=
  q44 y * discrim (q44 y) (pairing K x y - 1) (q44 x) ≠ 0

theorem good44_nonempty (K : Type) [Field K] [CharZero K] :
    ∃ x y : Doubles K, good44 x y := by
  obtain ⟨y,hy⟩ := q44_nonzero K
  exact ⟨0,y,by simp [good44, discrim, show q44 (0 : Doubles K) = 0 by simp [q44], hy]⟩

theorem naiveFultonCICCdeg_not_CCdeg [IsAlgClosed K]
    (A : Doubles K ≃ₗ[K] Doubles K) (B : K →ₗ[K] Doubles K) (b : Doubles K)
    (h : good44 (A.symm b) (-A.symm (B 1))) :
    (graphSolutions A B b q44).ncard = 2 ∧ naiveFultonCICCdeg 36 1 = 73 ∧
      (graphSolutions A B b q44).ncard ≠ naiveFultonCICCdeg 36 1 := by
  let x := A.symm b
  let y := -A.symm (B 1)
  let m := pairing K x y - 1
  obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp (show q44 y * discrim (q44 y) m (q44 x) ≠ 0 from h)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (q44 y) m (q44 x)) zero_lt_two
  have hn : s ≠ 0 := fun e => hd (by rw [← hs,e]; simp)
  have he : {z : K | q44 (x + z • y) = z} =
      {(-m+s)/(2*q44 y), (-m-s)/(2*q44 y)} := by
    ext z
    rw [Set.mem_ofPred_eq, ← sub_eq_zero,
      show q44 (x + z • y) - z = q44 y * (z*z) + m*z + q44 x by
        simp only [q44, m, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, pairing_symm y x]; ring,
      quadratic_eq_zero_iff ha (by rw [← hs, sq] : discrim (q44 y) m (q44 x) = s*s)]
    simp
  have hne : (-m+s)/(2*q44 y) ≠ (-m-s)/(2*q44 y) := by
    intro e
    have h' := (div_left_inj₀ (show (2:K)*q44 y ≠ 0 by exact mul_ne_zero (by norm_num) ha)).mp e
    exact hn (by linear_combination h' / 2)
  rw [graph_scalar, he, Set.ncard_pair hne]
  decide

end W4_CoupledCluster.Stage12CCdeg
