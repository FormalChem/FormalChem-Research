module

public import FormalChemResearch.RefinedBMV.TraceYoung
public import FormalChemResearch.RefinedBMV.ALT

public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d m : ℕ} {A B P : Mat d}

theorem abs_bounds (h : A.IsHermitian) :
    (CFC.abs A - A).PosSemidef ∧ (CFC.abs A + A).PosSemidef := by
  let : NormedAlgebra ℝ (Mat d) := NormedAlgebra.restrictScalars ℝ ℂ _
  rw [CFC.abs_eq_cfc_norm A h.isSelfAdjoint]
  have e := cfc_mono (a := A) (f := id) (g := fun x : ℝ => ‖x‖)
    (fun x _ => le_abs_self x)
  have g := cfc_mono (a := A) (f := fun x : ℝ => -x) (g := fun x : ℝ => ‖x‖)
    (fun x _ => neg_le_abs x)
  rw [cfc_id ℝ A h.isSelfAdjoint] at e
  rw [cfc_neg_id A h.isSelfAdjoint] at g
  exact ⟨(sub_nonneg.mpr e).posSemidef,(neg_le_iff_add_nonneg.mp g).posSemidef⟩

theorem abs_power (h : A.IsHermitian) (k : ℕ) : CFC.abs (A^k) = CFC.abs A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := (Commute.refl A).pow_left k
    rw [pow_succ,e.cfcAbs_mul_eq (by rw [h.isSelfAdjoint.star_eq]; exact e),ih,pow_succ]

theorem abs_even_power (h : A.IsHermitian) (hm : Even m) : CFC.abs A ^ m = A^m := by
  obtain ⟨k,hk⟩ := hm
  rw [hk,← two_mul,pow_mul,pow_mul A,CFC.abs_sq,h.isSelfAdjoint.star_eq,sq]

theorem trace_even_comparison (h : A.IsHermitian) (hb : B.PosSemidef)
    (h₁ : (B-A).PosSemidef) (h₂ : (B+A).PosSemidef) (hm : Even m) :
    (A^m).trace.re ≤ (B^m).trace.re := by
  cases m with
  | zero => simp
  | succ r =>
    obtain ⟨l,u⟩ := abs_bounds (h.pow r)
    rw [abs_power h] at l u
    have hl := trace_pair_nonneg h₁ u
    have hu := trace_pair_nonneg h₂ l
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,trace_sub,trace_add,
      Complex.sub_re,Complex.add_re,← pow_succ' A r] at hl hu
    have ht := trace_young hb (CFC.abs_nonneg A).posSemidef r
    rw [abs_even_power h hm] at ht
    have he : (A^(r+1)).trace.re ≤ (B * CFC.abs A ^ r).trace.re := by linarith only [hl,hu]
    nlinarith only [ht,he,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) r)]

theorem trace_sandwich_signed (hp : P.PosSemidef) (hb : B.IsHermitian)
    (h : Even m ∨ B.PosSemidef) (hm : 0 < m) :
    ((P*B*P)^m).trace.re ≤ (P^(2*m)*B^m).trace.re := by
  rcases h with he|hb'
  · have ph := hp.isHermitian
    have hs : (P*B*P).IsHermitian := by
      simpa only [ph.eq] using isHermitian_conjTranspose_mul_mul P hb
    have ha := (CFC.abs_nonneg B).posSemidef
    have ht := trace_even_comparison hs
      (B := P*CFC.abs B*P)
      (by simpa only [ph.eq] using ha.conjTranspose_mul_mul_same P)
      (by simpa only [ph.eq,Matrix.mul_sub,Matrix.sub_mul] using
        (abs_bounds hb).1.conjTranspose_mul_mul_same P)
      (by simpa only [ph.eq,Matrix.mul_add,Matrix.add_mul] using
        (abs_bounds hb).2.conjTranspose_mul_mul_same P) he
    simpa only [abs_even_power hb he] using ht.trans (trace_sandwich_le hp ha hm)
  · exact trace_sandwich_le hp hb' hm

theorem trace_root_mul_pow_signed (ha : A.PosSemidef) (hb : B.IsHermitian)
    (h : Even m ∨ B.PosSemidef) (hm : 0 < m) :
    ((A^(1/(m:ℝ))*B)^m).trace.re ≤ (A*B^m).trace.re := by
  let X := A^(1/(m:ℝ))
  have e : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X CFC.rpow_nonneg
  have t := trace_sandwich_signed (CFC.sqrt_nonneg X).posSemidef hb h hm
  rw [trace_mul_pow_comm (_ * B),← Matrix.mul_assoc,e,pow_mul,sq,e,root_power ha hm] at t
  exact t

end FormalChemResearch.RefinedBMV
