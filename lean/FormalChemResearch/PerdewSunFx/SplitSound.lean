module

public import FormalChemResearch.PerdewSunFx.Gather


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def sample (a : Bool) (w j i : ℕ) : ℤ := (read64 w (index a j i):ℤ)-2^62

theorem half_sample {a : Bool} {w i j : ℕ} (hw : Bounded w) (hi : i < degree a)
    (hj : j ≤ degree (!a)) :
    2 * sample a (average (stride a) w) j i ≤ sample a w j i + sample a w j (i+1) := by
  have he : stride a + index a j i = index a j (i+1) := by
    cases a <;> simp [stride,index] <;> omega
  have hk : stride a + index a j i < 3906 := he ▸ index_lt (Nat.succ_le_of_lt hi) hj
  unfold sample
  rw [average_read hw hk,he]
  omega

theorem half_le {x y z a b : ℤ} (h : 2*z ≤ x+y)
    (hx : (unitScale:ℤ)*x ≤ a) (hy : (unitScale:ℤ)*y ≤ b) :
    (unitScale:ℤ)*z ≤ (a+b)/2 := by
  have hc := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg unitScale)
  rw [mul_add,mul_left_comm] at hc
  omega

theorem line_le {a b : Bool} {w i j k : ℕ} {f : ℕ → ℤ}
    (hw : Bounded w) (hj : j ≤ degree (!a)) (hi : i+k ≤ degree a)
    (h : ∀ t ≤ k, (unitScale:ℤ)*sample a w j (if b then i+k-t else i+t) ≤ f t) :
    (unitScale:ℤ)*sample a (layer a k w) j i ≤ west k f := by
  induction k generalizing w f with
  | zero => simpa [layer,west] using h 0 le_rfl
  | succ k ih =>
    rw [layer,west]
    apply ih (average_bound _ _) (by omega)
    intro t ht
    rw [midpoint]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
      exact half_le (half_sample hw (by omega) hj) (h t (by omega)) (by
        simpa only [add_assoc] using h (t+1) (by omega))
    · simp only [↓reduceIte] at h ⊢
      have hs := half_sample (a:=a) (i:=i+k-t) hw (by omega) hj
      rw [add_comm (sample a w j (i+k-t))] at hs
      apply half_le hs
      · rw [show i+k-t+1=i+k.succ-t by omega]
        exact h t (by omega)
      · simpa only [show i+k.succ-(t+1)=i+k-t by omega] using h (t+1) (by omega)

theorem line_bound {a : Bool} {w i j : ℕ} {f : ℕ → ℤ}
    (hw : Bounded w) (hj : j ≤ degree (!a)) (hi : i ≤ degree a)
    (h : ∀ t ≤ degree a, (unitScale:ℤ)*sample a w j t ≤ f t) (b : Bool) :
    (unitScale:ℤ)*sample a (splitWord a b w) j i ≤ restrictRow (degree a) b f i := by
  rw [sample,splitWord,gather_eq hi hj b w _ le_rfl,ite_eq_left (by omega)]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,restrictRow]
    apply line_le (b:=false) hw hj (by omega)
    intro t ht
    simpa using h t (ht.trans hi)
  · simp only [↓reduceIte,restrictRow]
    apply line_le (b:=true) hw hj (by omega)
    intro t ht
    simpa only [↓reduceIte,Nat.add_sub_of_le hi] using h (degree a-t) (Nat.sub_le _ _)

theorem split_below {w : ℕ} {g : Table} (hw : Bounded w) (hg : Below w g) (a b : Bool) :
    Below (splitWord a b w) (branchGrid g a b) := by
  intro i hi j hj
  cases a
  · exact line_bound (a:=false) (f:=fun t => g t j) hw hj hi (fun t ht => hg t ht j hj) b
  · exact line_bound (a:=true) (f:=g i) hw hi hj (hg i hi) b

end Replay

end FormalChemResearch.PerdewSunFx.D128
