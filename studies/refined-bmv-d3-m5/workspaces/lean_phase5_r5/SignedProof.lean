import SignedWord
import SourceCode

namespace RefinedBMV.Phase5R5
namespace Kronecker
theorem Signed.read_plus (p q : Signed) :
    (p.plus q).read = p.read + q.read := by
  rcases p with ⟨_ | _,a⟩ <;> rcases q with ⟨_ | _,b⟩ <;>
    by_cases h : b ≤ a <;> simp [plus,read,Nat.ble_eq,h] <;> omega

theorem Signed.read_times (p q : Signed) :
    (p.times q).read = p.read * q.read := by
  rcases p with ⟨_ | _,a⟩ <;> rcases q with ⟨_ | _,b⟩ <;> simp [times,read]

theorem Signed.read_power (p : Signed) (n : ℕ) :
    (p.power n).read = p.read ^ n := by
  rcases p with ⟨_ | _,a⟩
  · simp [power,read,Nat.pow_eq]
  · rcases Nat.even_or_odd n with h | h
    · simp [power,read,Nat.pow_eq,Nat.even_iff.mp h,h.neg_pow]
    · simp [power,read,Nat.pow_eq,Nat.odd_iff.mp h,h.neg_pow]

theorem Formula.read_signed (p : Formula) : p.signed.read = p.word := by
  induction p with
  | lit n =>
    simp only [signed,word,Signed.read,decide_eq_true_eq]
    split_ifs <;> omega
  | var e => rfl
  | plus p q hp hq => rw [signed,word,Signed.read_plus,hp,hq]
  | times p q hp hq => rw [signed,word,Signed.read_times,hp,hq]
  | opp p hp =>
    rw [signed,word,← hp]
    cases p.signed with
    | mk s a => cases s <;> simp [Signed.read]
  | power p n hp => rw [signed,word,Signed.read_power,hp]

end Kronecker
namespace Dense
open Kronecker

def toInt (s : Part) := (s.val:ℤ) * (B:ℤ)^s.pos

theorem join_int (l r : Part) : toInt (join l r) = toInt l + toInt r := by
  have hl := Nat.sub_add_cancel (min_le_left l.pos r.pos)
  have hr := Nat.sub_add_cancel (min_le_right l.pos r.pos)
  unfold toInt join
  simp only [show base = B from rfl, Nat.pow_eq, Nat.add_eq,Nat.mul_eq,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,add_mul,mul_assoc,←pow_add,hl,hr]

theorem step_int (l : List Part) :
    ((reduceParts l).map toInt).sum = (l.map toInt).sum := by
  induction l using reduceParts.induct with
  | case1 a b l ih =>
    rw [reduceParts,List.map_cons,List.sum_cons,ih,join_int]; simp [add_assoc]
  | case2 l h =>
    rcases l with _ | ⟨x, _ | ⟨y,ys⟩⟩
    · rfl
    · rfl
    · exact (h x y ys rfl).elim

theorem finish_int (n : ℕ) (l : List Part) : (finish n l : ℤ) = (l.map toInt).sum := by
  induction n generalizing l with
  | zero =>
    rw [finish, Nat.cast_list_sum,List.map_map]
    simp only [Function.comp_def, Nat.pow_eq,Nat.mul_eq, Nat.cast_mul, Nat.cast_pow]
    rfl
  | succ n ih => rw [finish,ih,step_int]

private theorem sum_sub {α : Type} (l : List α) (f g t : α → ℤ) (c : ℤ)
    (ht : ∀ x, f x - c * g x = t x) :
    (l.map f).sum - c * (l.map g).sum = (l.map t).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, ← ht]
    ring

theorem strip_eq (s : AffineSource) (y : Strip) :
    (sparse s.width s.xs y : ℤ) - correction s.width s.xs = (yseg s y).v := by
  simp only [sparse, correction, yseg, Nat.mul_eq,Nat.cast_mul,finish_int,
    finish_eval,List.map_map,Function.comp_def]
  have h := sum_sub s.xs.zipIdx
    (fun p => toInt ⟨posX p.1,extract s.width base
        (Nat.mod (Nat.div y.payload (Nat.pow (Nat.pow 2 (s.width*13)) p.2))
          (Nat.pow 2 (s.width*13)))⟩)
    (fun p => toInt ⟨posX p.1,1⟩) (fun k => evalSeg (xseg s.width y k))
    (offset s.width base 13) (by
      intro k
      simp only [toInt,evalSeg,xseg,posX,show base = B from rfl,Nat.cast_one,one_mul,sub_mul]
      rfl)
  have e : (s.xs.zipIdx.map fun p => toInt ⟨posX p.1,1⟩) =
      (s.xs.map fun p => toInt ⟨posX p,1⟩) := by
    have hh := congrArg (List.map fun k => toInt ⟨posX k,1⟩)
      (show s.xs.zipIdx.map Prod.fst = s.xs by simp)
    rw [List.map_map] at hh; exact hh
  rw [e] at h
  exact h

theorem code_eq (s : AffineSource) : sumCode s = packed s := by
  have eq : packed s = Kronecker.finish 8 (s.ys.map (yseg s)) := rfl
  change (finish 8 (s.ys.map fun y => ⟨posY y,sparse s.width s.xs y⟩) : ℤ) -
      finish 8 (s.ys.map fun y => ⟨posY y,correction s.width s.xs⟩) = _
  rw [finish_int,finish_int,eq,finish_eval,List.map_map,List.map_map,List.map_map]
  generalize s.ys = l
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply] at *
    have he : evalSeg (yseg s y) =
        toInt ⟨posY y,sparse s.width s.xs y⟩ - toInt ⟨posY y,correction s.width s.xs⟩ := by
      rw [evalSeg,←strip_eq,sub_mul]; rfl
    rw [he,←ih]
    ring
end Dense

namespace Kronecker
theorem checkSigned_sound {s : AffineSource} {p : Formula} (h : checkSigned s p = true) :
    identityOK s p = true := by
  simpa only [checkSigned,Dense.code_eq,Formula.read_signed,identityOK] using h
end Kronecker
end RefinedBMV.Phase5R5

namespace RefinedBMV.Phase5R5
open Kronecker
theorem Dense.resumed_eq (s : AffineSource) (n : ℕ) :
    Dense.resumed s n (Dense.initial s n) = Dense.sumCode s := by
  have he (ys : List Strip) :
      ys.zipWith (fun y k => Dense.Part.mk (Dense.posY y) k)
        (ys.map (Dense.sparse s.width s.xs)) =
      ys.map (fun y => Dense.Part.mk (Dense.posY y) (Dense.sparse s.width s.xs y)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.zipWith_cons_cons,ih,List.map_cons]
  simp only [Dense.resumed,Dense.initial,he,← List.map_append,List.take_append_drop]
  rfl

theorem resumed_sound {s : AffineSource} {p : Formula} {n : ℕ} {xs : List ℕ}
    (hx : Dense.initial s n = xs)
    (h : (axesOK s && valid p.degrees && Nat.ble (sourceBound s + p.sizeBound + 1) B &&
      decide (Dense.resumed s n xs = p.signed.read)) = true) :
    identityOK s p = true := by
  apply checkSigned_sound
  rw [← hx,Dense.resumed_eq] at h
  exact h

end RefinedBMV.Phase5R5
