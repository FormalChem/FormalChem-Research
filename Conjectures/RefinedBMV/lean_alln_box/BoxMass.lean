import BoxPositiveAxis
import BoxRawInput

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

theorem box_ceil_upper (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (n:ℚ)/(d:ℚ) ≤ (boxCeilDiv n d:ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℚ) < d)).2
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have H := Int.ediv_mul_le (-n) hd'
  have h : n ≤ boxCeilDiv n d * d := by unfold boxCeilDiv; linarith
  exact_mod_cast h

theorem box_scaled_axis_mass_upper (r : ℤ) (hr : 0 ≤ r) (cap den prec k d u : ℕ) (hden : 0 < den) :
    (2:ℚ)^prec*(3*(cap:ℚ)/den)^k*(boxAxisPositive ((r:ℚ)/3) k d u).eval 1 ≤
      (boxAxisMassUpper r cap den prec k d u:ℚ) := by
  rw [box_axis_mass_exact r hr]
  apply le_trans _ (box_ceil_upper _ (den^k*k.factorial*22^k) (by positivity))
  apply le_of_eq
  push_cast
  rw [show (66:ℚ)^k = 3^k*22^k by rw [← mul_pow]; norm_num,div_pow,mul_pow]
  field_simp <;> ring

theorem box_scaled_weight_upper (a : BoxAtom) (prec : ℕ) :
    (2:ℚ)^prec*|(a.weight:ℚ)| * (1/22:ℚ)^a.epsDegree ≤ (boxWeightUpper a prec:ℚ) := by
  apply le_trans _ (box_ceil_upper _ (22^a.epsDegree) (by positivity))
  push_cast
  rw [div_pow,one_pow]
  exact le_of_eq (by ring)

def BoxAtom.majorPoly (a : BoxAtom) (k l : ℕ) : Polynomial ℚ :=
  C |(a.weight:ℚ)| * (X*C (1/22:ℚ))^a.epsDegree *
    boxAxisPositive (a.betaThirds/3) k a.betaDegree a.betaStep *
    boxAxisPositive (a.qThirds/3) l a.qDegree a.qStep

private theorem eps_majorizes (n : ℕ) :
    BoxMajorizes ((X*C (1/22:ℚ))^n) ((X*C (1/22:ℚ))^n) := by
  have H : BoxMajorizes (C ((1/22:ℚ)^n)*X^n) (C ((1/22:ℚ)^n)*X^n) := by
    have hc := box_majorizes_const ((1/22:ℚ)^n)
    rw [abs_of_nonneg (by positivity)] at hc
    exact box_majorizes_mul hc (box_majorizes_X_pow _)
  have E : (X*C (1/22:ℚ))^n = C ((1/22:ℚ)^n)*X^n := by
    rw [mul_pow,map_pow,mul_comm]
  rw [E]
  exact H

theorem box_atom_majorizes (a : BoxAtom) (k l : ℕ) :
    BoxMajorizes (a.majorPoly k l) (a.powerPoly k l) :=
  box_majorizes_mul (box_majorizes_mul (box_majorizes_mul (box_majorizes_const _) (eps_majorizes _))
    (box_positive_axis_majorizes _ _ _ _)) (box_positive_axis_majorizes _ _ _ _)

def boxAtomsMajor (s : List BoxAtom) (k l : ℕ) := (s.map fun a => a.majorPoly k l).sum

theorem box_atoms_majorizes (s : List BoxAtom) (k l : ℕ) :
    BoxMajorizes (boxAtomsMajor s k l) (boxAtomsPoly s k l) := by
  induction s with
  | nil => intro j; simp [boxAtomsMajor,boxAtomsPoly]
  | cons a t ih => exact box_majorizes_add (box_atom_majorizes a k l) ih

private theorem pos_mass (c : ℚ) (k d u : ℕ) : 0 ≤ (boxAxisPositive c k d u).eval 1 := by
  simp only [boxAxisPositive,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  exact sum_nonneg fun i _ => abs_nonneg (boxAxisEntry c k d u i)

private theorem mass_term (a : BoxAtom) (kb lb prec k l : ℕ) (hb : 0 ≤ a.betaThirds) (hq : 0 ≤ a.qThirds) :
    boxSeedScale kb lb prec k l * (a.majorPoly k l).eval 1 *((2:ℚ)^prec)^2 ≤
      ((boxAxisMassUpper a.betaThirds kb 63 prec k a.betaDegree a.betaStep *
       boxWeightUpper a prec * boxAxisMassUpper a.qThirds lb 12 prec l a.qDegree a.qStep : ℤ):ℚ) := by
  have b := box_scaled_axis_mass_upper a.betaThirds hb kb 63 prec k a.betaDegree a.betaStep (by decide +kernel)
  have q := box_scaled_axis_mass_upper a.qThirds hq lb 12 prec l a.qDegree a.qStep (by decide +kernel)
  have w := box_scaled_weight_upper a prec
  have bp := pos_mass ((a.betaThirds:ℚ)/3) k a.betaDegree a.betaStep
  have qp := pos_mass ((a.qThirds:ℚ)/3) l a.qDegree a.qStep
  have bw := mul_le_mul b w (by positivity) (le_trans (by positivity) b)
  have bwq := mul_le_mul bw q (by positivity) (le_trans (by positivity) bw)
  simp only [Int.cast_mul,BoxAtom.majorPoly,eval_mul,eval_C,eval_pow,eval_X,one_mul]
  convert bwq using 1 <;> first | rfl | skip
  simp only [Nat.cast_ofNat]
  rw [show 3*(kb:ℚ)/63 = kb/21 by ring,show 3*(lb:ℚ)/12 = lb/4 by ring]
  unfold boxSeedScale
  ring

theorem box_major_mass_upper (s : List BoxAtom) (kb lb prec k l : ℕ)
    (hs : ∀ a ∈ s, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) :
    boxSeedScale kb lb prec k l*(boxAtomsMajor s k l).eval 1 ≤ (boxMassUpper s kb lb prec k l:ℚ) := by
  apply le_trans _ (box_ceil_upper _ ((2^prec:ℕ)^2) (by positivity))
  apply (le_div_iff₀ (by positivity)).2
  push_cast
  induction s with
  | nil => simp [boxAtomsMajor]
  | cons a t ih =>
    have ha := hs a (by simp)
    have h := mass_term a kb lb prec k l ha.1 ha.2
    have rest := ih (fun a ha => hs a (by simp [ha]))
    simp only [boxAtomsMajor,List.map_cons,List.sum_cons,eval_add,mul_add,add_mul,
      Int.cast_add,Int.cast_mul] at h rest ⊢
    linarith

end
end RefinedBMV.AllNCubic.Interior
