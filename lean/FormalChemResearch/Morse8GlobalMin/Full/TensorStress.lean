module

public import FormalChemResearch.Morse8GlobalMin.Full.PackedGram
public import FormalChemResearch.Morse8GlobalMin.Full.Stress

@[expose] public section


/-! Write a traceless tensor square directly in squared-distance coordinates.
Each factor W is symmetric with zero row sums. For M = Xᵀ W X the form
below equals 4 (3 ‖M‖² - (tr M)²). -/

namespace Morse8
open GeneralSoundnessKernel
set_option maxHeartbeats 2000000

variable {N : ℕ}

private theorem bilinear_stress (X : Config 3 N) (u v : Fin N → ℝ)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    ∑ p ∈ unorderedPairs N, (u p.1*v p.2+v p.1*u p.2)*sqDist X p.1 p.2 =
      -2*∑ a, (∑ i, u i*X i a)*(∑ i, v i*X i a) := by
  have h := stress_identity X (fun i => u i + v i) (by rw [Finset.sum_add_distrib,hu,hv,zero_add])
  have he (p : EdgePair N) :
      (u p.1+v p.1)*(u p.2+v p.2)*sqDist X p.1 p.2 =
      u p.1*u p.2*sqDist X p.1 p.2 + v p.1*v p.2*sqDist X p.1 p.2 +
      (u p.1*v p.2+v p.1*u p.2)*sqDist X p.1 p.2 := by ring
  simp only [he,Finset.sum_add_distrib,stress_identity X u hu,stress_identity X v hv] at h
  simp only [add_mul,Finset.sum_add_distrib,add_sq,mul_assoc,← Finset.mul_sum] at h
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc]
  linarith only [h]

private theorem tensor_trace (X : Config 3 N) (w : Fin N → Fin N → ℝ)
    (hs : ∀ i j, w i j = w j i) (hz : ∀ i, ∑ j, w i j = 0) :
    (∑ e ∈ unorderedPairs N, w e.1 e.2 * sqDist X e.1 e.2) =
      -∑ a, ∑ i, (∑ j, w i j * X j a)*X i a := by
  let f := fun i j => w i j * sqDist X i j
  let g := fun i j => if i < j then f i j else 0
  have h (i j : Fin N) : f i j = g i j + g j i := by
    have he : sqDist X j i = sqDist X i j := Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
    rcases lt_trichotomy i j with hl|hl|hl
    · simp [g,hl,not_lt_of_gt hl]
    · simp [g,f,hl,sqDist]
    · simp [g,f,hl,not_lt_of_gt hl,he,hs j i]
  have he : (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g i j) := by
    simp only [h,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => g j i)]
  have hn (a : Fin 3) : (∑ i, ∑ j, w i j*(X i a-X j a)^2) =
      -2*∑ i, (∑ j, w i j*X j a)*X i a := by
    have eq (i j : Fin N) : w i j*(X i a-X j a)^2 =
        w i j*(X i a)^2 + w j i*(X j a)^2 - 2*(w i j*X j a)*X i a := by rw [hs j i]; ring
    have z : (∑ i, ∑ j, w j i*(X j a)^2) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hz,zero_mul,Finset.sum_const_zero]
    simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,z,← Finset.sum_mul,
      ← Finset.mul_sum,hz,zero_mul,Finset.sum_const_zero]
    simp only [mul_assoc,neg_mul,zero_add,zero_sub,← Finset.mul_sum]
  have ht : (∑ i, ∑ j, f i j) = ∑ a, -2*∑ i, (∑ j, w i j*X j a)*X i a := by
    unfold f sqDist
    simp only [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by simpa only [Finset.mul_sum] using hn a
  rw [he,← Finset.mul_sum] at ht
  rw [unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type]
  change (∑ i, ∑ j, g i j) = _
  linarith only [ht]

private theorem tensor_square (X : Config 3 N) (w : Fin N → Fin N → ℝ)
    (hs : ∀ i j, w i j = w j i) (hz : ∀ i, ∑ j, w i j = 0) :
    0 ≤ ∑ e ∈ unorderedPairs N, ∑ f ∈ unorderedPairs N,
      (6*(w e.1 f.1*w e.2 f.2 + w e.2 f.1*w e.1 f.2) - 4*w e.1 e.2*w f.1 f.2) *
        sqDist X e.1 e.2 * sqDist X f.1 f.2 := by
  let u := fun a i => ∑ j, w i j * X j a
  let M := fun a b => ∑ i, u a i * X i b
  have hu (a) : ∑ i, u a i = 0 := by
    unfold u
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [fun i => hs i j]
    rw [← Finset.sum_mul,hz,zero_mul]
  have ht : (∑ p ∈ unorderedPairs N, w p.1 p.2 * sqDist X p.1 p.2) = -∑ a, M a a :=
    tensor_trace X w hs hz
  have h (i j : Fin N) : (∑ f ∈ unorderedPairs N,
      (w i f.1*w j f.2 + w j f.1*w i f.2)*sqDist X f.1 f.2) = -2 * ∑ a, u a i*u a j :=
    bilinear_stress X _ _ (hz i) (hz j)
  have hh : (∑ e ∈ unorderedPairs N, (∑ a, u a e.1*u a e.2)*sqDist X e.1 e.2) =
      -∑ a, ∑ b, M a b ^ 2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => stress_identity X (u a) (hu a)
  have hc : (∑ a, M a a)^2 ≤ 3*∑ a, ∑ b, M a b ^ 2 := by
    have hd := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1:ℝ)) (fun a => M a a)
    norm_num at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (f := fun b => M a b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a))
      (by norm_num))
  have row (e : EdgePair N) : (∑ f ∈ unorderedPairs N,
      (6*(w e.1 f.1*w e.2 f.2 + w e.2 f.1*w e.1 f.2) - 4*w e.1 e.2*w f.1 f.2) *
        sqDist X e.1 e.2 * sqDist X f.1 f.2) =
      -12*((∑ a, u a e.1*u a e.2)*sqDist X e.1 e.2) -
        (4*(-∑ a, M a a))*(w e.1 e.2*sqDist X e.1 e.2) := by
    rw [show (-12:ℝ) = 6*(-2) by norm_num,← mul_assoc,← mul_assoc, mul_assoc 6,← h,← ht]
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [row,Finset.sum_sub_distrib,← Finset.mul_sum,hh,ht]
  linarith only [hc]

structure TensorPack (N : ℕ) where
  count : ℕ
  word : Fin N → Fin N → ℕ

def TensorPack.ok (t : TensorPack N) := decide
  (∀ k ∈ Finset.range t.count, ∀ i,
    (∀ j, gramDigit (t.word i j) k = gramDigit (t.word j i) k) ∧
    ∑ j, gramDigit (t.word i j) k = 0)

noncomputable def TensorPack.entry (t : TensorPack N) (e f : EdgePair N) : ℤ :=
  6*(packedDot (t.word e.1 f.1) (t.word e.2 f.2) t.count +
     packedDot (t.word e.2 f.1) (t.word e.1 f.2) t.count) -
  4*packedDot (t.word e.1 e.2) (t.word f.1 f.2) t.count

theorem tensor_nonneg (t : TensorPack N) (ok : t.ok = true) (X : Config 3 N) :
    0 ≤ ∑ e ∈ unorderedPairs N, ∑ f ∈ unorderedPairs N,
      (t.entry e f:ℝ) * sqDist X e.1 e.2 * sqDist X f.1 f.2 := by
  simp only [TensorPack.entry,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    unpack_dot,← Finset.sum_add_distrib, Finset.mul_sum,← Finset.sum_sub_distrib, Finset.sum_mul]
  conv_rhs => arg 2; ext e; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k hk => ?_
  have hw := of_decide_eq_true ok k hk
  simpa only [mul_assoc] using tensor_square X (fun i j => (gramDigit (t.word i j) k:ℝ))
    (fun i j => by exact_mod_cast (hw i).1 j) (fun i => by exact_mod_cast (hw i).2)

end Morse8
