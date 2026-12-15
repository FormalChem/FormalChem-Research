import EnvelopeBounds
import EnvelopeMargins

namespace RefinedBMV.Phase7H.Envelope
noncomputable section
set_option maxHeartbeats 2000000

def Rel (neg : Bool) (p q : ℝ) := if neg then q ≤ p else p ≤ q

/-- The only mixed error is the product of the two one-dimensional
errors. For negative coefficients we bound it by the product of the
interval widths, reversing the direction of comparison. -/
private theorem compare_product (neg : Bool) (d C h x y u v s t : ℝ) (hc : 0 ≤ C)
    (hx : 0 ≤ u - d*x ∧ u - d*x ≤ u-s) (hy : 0 ≤ v - d*y ∧ v - d*y ≤ v-t) :
    Rel neg (d^2*h - C*(if neg then u*v - (u-s)*(v-t) else u*v))
      (d^2*(h - C*(x*y)) - C*d*((u-d*x)*y+x*(v-d*y))) := by
  cases neg
  · have he := mul_nonneg hc (mul_nonneg hx.1 hy.1)
    change d^2*h-C*(u*v) ≤ _
    linarith only [he]
  · have he := mul_le_mul_of_nonneg_left
      (mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)) hc
    change _ ≤ d^2*h-C*(u*v-(u-s)*(v-t))
    linarith only [he]

private theorem complete_eq (f : Format) (j i : Coord)
    (a b c d e A B C D E : Form)
    (ha : A.val f j = (a.val f i)^5) (hb : B.val f j = (b.val f i)^5)
    (hc : C.val f j = (c.val f i)^5) (hd : D.val f j = (d.val f i)^5)
    (he : E.val f j = (e.val f i)^5) (n : ℕ) :
    (complete [A,B,C,D,E] n).val f j = (complete [a^5,b^5,c^5,d^5,e^5] n).val f i := by
  have h := complete_val f j ![A,B,C,D,E] n
  have h' := complete_val f i ![a^5,b^5,c^5,d^5,e^5] n
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h h'
  rw [h,h']
  congr 1
  funext k
  fin_cases k <;> simp [ha,hb,hc,hd,he,val_pow]

def delta (i : Coord) : Coord := ⟨(i.x+1)^5-1,(i.y+1)^5-1⟩

def leftError (f : Format) (i : Coord) (n : ℕ) := error f (delta i) .X n (i.x+1)
def rightError (f : Format) (i : Coord) (n : ℕ) := error f (delta i) .Y n (i.y+1)

def corrected (n : ℕ) (f : Format) (i : Coord) : Weights :=
  adjusted (leftError f i n) (rightError f i n) ((i.x+1)^n) ((i.y+1)^n)
    (chooseCoeff (n+4) 4 * (den:ℝ)) (((finiteWeights n).val f i).mul (den^2:ℝ))

theorem compare_kernel {n : ℕ} (hn : 25 ≤ n) (f : Format) (i : Coord) (hi : i.Valid)
    (a b c d e A B C D E : Form)
    (ha : A.val f (delta i) = (a.val f i)^5) (hb : B.val f (delta i) = (b.val f i)^5)
    (hc : C.val f (delta i) = (c.val f i)^5) (hd : D.val f (delta i) = (d.val f i)^5)
    (he : E.val f (delta i) = (e.val f i)^5) (u v : ℕ)
    (hp : a.val f i*b.val f i*c.val f i*d.val f i*e.val f i = (i.x+1)^u * (i.y+1)^v)
    (neg : Bool) :
    Rel neg ((kernel n [A,B,C,D,E] u v neg).val f (delta i))
      ((den:ℝ)^2 * (kernelForm n a b c d e).val f i -
       chooseCoeff (n+4) 4 * (den:ℝ) *
        (leftError f i n u * ((i.y+1)^n)^v + ((i.x+1)^n)^u * rightError f i n v)) := by
  have hx := error_nonneg hn (show 1 ≤ i.x+1 by linarith [hi.1]) f (delta i) .X rfl u
  have hy := error_nonneg hn (show 1 ≤ i.y+1 by linarith [hi.2]) f (delta i) .Y rfl v
  rw [kernel, val_sub, val_times, val_times, complete_eq f _ _ a b c d e A B C D E ha hb hc hd he,
    Nat.cast_pow, kernelForm, Form.val, Form.val, Form.val]
  change Rel neg _ ((den:ℝ)^2 * (_ + -((chooseCoeff (n+4) 4:ℝ) *
    (a.val f i*b.val f i*c.val f i*d.val f i*e.val f i)^n)) - _)
  rw [hp, mul_pow, ← sub_eq_add_neg, ← pow_mul, ← pow_mul, pow_right_comm _ n v, pow_right_comm _ n u]
  have hm := compare_product neg den (chooseCoeff (n+4) 4)
    ((complete [a^5,b^5,c^5,d^5,e^5] n).val f i) ((i.x+1)^(u*n)) ((i.y+1)^(v*n))
    (upper f (delta i) .X n u) (upper f (delta i) .Y n v)
    ((bounds .X (u*n)).lo.val f (delta i)) ((bounds .Y (v*n)).lo.val f (delta i))
    (by positivity) hx hy
  rw [← pow_mul, ← pow_mul]
  cases neg <;> exact hm

end
end RefinedBMV.Phase7H.Envelope
