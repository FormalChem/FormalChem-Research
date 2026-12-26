module

public import FormalChemResearch.CoupledCluster.SD.Jets

@[expose] public section


noncomputable section
open MvPolynomial Matrix

namespace FormalChemResearch.CCSD
namespace Four

variable (K : Type) [Field K] [CharZero K]

def point0 : Pt K := pt 0 (Function.comp (Int.castRingHom K) D0)
def point4 : Pt K := pt (Function.comp (Int.castRingHom K) S4) (Function.comp (Int.castRingHom K) D4)

theorem zero_smooth : point0 K ∈ ccsdZeroLocus K 4 4 ∧ (jacobian (point0 K)).rank = 17 := by
  let d := Int.castRingHom K ∘ D0
  let w := Int.castRingHom K ∘ dir0
  have hh : halfSquare (0 : Singles K) = 0 := by ext; simp [halfSquare,wedge]
  have h0 (y : Doubles K) : multiplySingle 0 y = 0 := by
    funext z; exact wedge_zero_left rfl (0 : Singles K) y z (fun _ => rfl)
  have hp : pairing K d d = 0 := by
    have he := congrArg (Int.castRingHom K) zeroD0
    rw [map_wedge,map_zero] at he
    exact he
  have hw : pairing K w d = -2 := by
    have he := congrArg (Int.castRingHom K) dQ0
    rw [map_wedge,map_neg,map_ofNat] at he
    exact he
  have h3 (z : T) : eval (pt 0 d) (exterior K 4 4 3 z) = 0 := by rw [ev3,h0]; rfl
  constructor
  · apply mem44 _ h3
    rw [ev4 0 d h3,hh,zero_sub d,map_neg,hp]
    ring
  · apply jacobian_full
    · intro y
      obtain ⟨u,hu⟩ := tangent0_surjective K (-y)
      refine ⟨dir u 0, fun z => ?_⟩
      rw [show point0 K = pt 0 d from rfl,d3_zero,show wedge rfl u d = -y from hu]
      simp
    · refine ⟨dir 0 w,fun z => ?_,?_⟩
      · rw [show point0 K = pt 0 d from rfl,d3,h0]; simp
      · rw [show point0 K = pt 0 d from rfl,d4 0 d w (h0 w),hh,zero_sub d,map_neg,hw]
        norm_num

theorem full_smooth : point4 K ∈ ccsdZeroLocus K 4 4 ∧ (jacobian (point4 K)).rank = 17 := by
  let c := Int.castRingHom K
  let s := c ∘ S4
  let d := c ∘ D4
  let w := c ∘ dir4
  let a := halfSquare s
  have hsq (b : B) : c (sq4 b) = 2 * a b := by
    rw [← S4_square b,map_wedge]
    change wedge rfl s s b = 2 * ((2:K)⁻¹ * wedge rfl s s b)
    rw [mul_inv_cancel_left₀ (by norm_num)]
  have h3 (z : T) : eval (pt s d) (exterior K 4 4 3 z) = 0 := by
    have hi := congrArg c (zeroT4 z)
    rw [map_wedge,map_zero] at hi
    have he : c ∘ (fun b => sq4 b - 6 * D4 b) = (6:K) • ((3:K)⁻¹ • a - d) := by
      funext b
      rw [Function.comp_apply,map_sub,map_mul,map_ofNat,hsq]
      change 2 * a b - 6 * d b = 6 * (3⁻¹ * a b - d b)
      field_simp
      ring
    rw [he] at hi
    change multiplySingle s ((6:K) • ((3:K)⁻¹ • a - d)) z = 0 at hi
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right (by norm_num : (6:K) ≠ 0)] at hi
    rw [ev3]
    exact hi
  have hq : pairing K d (a-d) = 0 := by
    have hi := congrArg c zeroQ4
    rw [map_wedge,map_zero] at hi
    have he : c ∘ (fun b => 2 * D4 b - sq4 b) = (-2:K) • (a-d) := by
      funext b
      rw [Function.comp_apply,map_sub,map_mul,map_ofNat,hsq]
      change 2 * d b - 2 * a b = -2 * (a b - d b)
      ring
    rw [he] at hi
    change pairing K d ((-2:K) • (a-d)) = 0 at hi
    simpa using hi
  have hk : multiplySingle s w = 0 := by
    funext z
    have hi := congrArg c (ker4 z)
    rw [map_wedge,map_zero] at hi
    exact hi
  have hw : (-2:K) * (pairing K w (a-d) - pairing K w d) = 72 := by
    have hi := congrArg c dQ4
    rw [map_wedge,map_ofNat] at hi
    have he : c ∘ (fun b => 4 * D4 b - sq4 b) = (-2:K) • ((a-d)-d) := by
      funext b
      rw [Function.comp_apply,map_sub,map_mul,map_ofNat,hsq]
      change 4 * d b - 2 * a b = -2 * ((a b - d b) - d b)
      ring
    rw [he] at hi
    change pairing K w ((-2:K) • ((a-d)-d)) = 72 at hi
    rw [map_smul,smul_eq_mul,map_sub] at hi
    exact hi
  constructor
  · apply mem44 _ h3
    rw [ev4 s d h3,hq]; ring
  · apply jacobian_full
    · intro y
      obtain ⟨u,hu⟩ := tangent4_surjective K (-y)
      refine ⟨dir 0 u, fun z => ?_⟩
      rw [show point4 K = pt s d from rfl,d3,show multiplySingle s u = -y from hu]
      simp
    · refine ⟨dir 0 w,fun z => ?_,?_⟩
      · rw [show point4 K = pt s d from rfl,d3,hk]; simp
      · rw [show point4 K = pt s d from rfl,d4 s d w hk,zero_sub, ← neg_mul, hw]
        norm_num

end Four

open Four

theorem ccsd_44_smooth_witnesses (K : Type) [Field K] [CharZero K] :
    ∃ x y, x ∈ ccsdZeroLocus K 4 4 ∧ y ∈ ccsdZeroLocus K 4 4 ∧
      (singleMatrix (x ∘ Sum.inl)).rank = 0 ∧ (singleMatrix (y ∘ Sum.inl)).rank = 4 ∧
      (jacobian x).rank = 17 ∧ (jacobian y).rank = 17 := by
  refine ⟨point0 K, point4 K, (zero_smooth K).1, (full_smooth K).1, ?_, S4_rank K,
    (zero_smooth K).2, (full_smooth K).2⟩
  change (0 : Matrix (Occ 4 1) (Occ 4 1) K).rank = 0
  exact Matrix.rank_zero

end FormalChemResearch.CCSD
