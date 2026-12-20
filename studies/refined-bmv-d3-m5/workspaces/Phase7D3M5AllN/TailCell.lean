import TailProjection
import Slot

namespace RefinedBMV.Phase7H.Newton.Sweep
set_option maxHeartbeats 1500000

/-- A block of consecutive powers of M, starting at degree zero. -/
def Poly (B : ℕ) (M : ℝ) (n h : ℕ) (z : ℤ) (v : ℝ) :=
  Expansion B (fun i => M^i) n h z v

variable {B n h k : ℕ} {M v : ℝ} {z : ℤ}

theorem Poly.of_bound {d : ℕ} (p : Bound B M d h z v) (hd : d < n) :
    Poly B M n h z v := by
  have he := (p n).to_expansion hd (show 0 < 1 by decide)
  rw [mul_one] at he
  have aux {t : ℕ} {y : ℤ} {u : ℝ}
      (g : Expansion B (fun i => mon ⟨M,0⟩ (unkey n i)) n t y u) : Poly B M n t y u := by
    induction g with
    | zero => exact .zero
    | mono a i hi =>
      simpa [Poly,mon,unkey,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi] using
        (Expansion.mono (B:=B) (f:=fun j => M^j) a i hi)
    | add _ _ ih jh => exact .add ih jh
    | bound _ hh ih => exact .bound ih hh
  exact aux he

theorem Poly.times (p : Poly B M n h z v) (a : ℕ) :
    Poly B M n (a*h) (a*z) (a*v) := by
  unfold Poly at *
  induction p with
  | zero => simpa using (Expansion.zero (B:=B) (f:=fun i => M^i) (n:=n))
  | mono b i hi =>
    simpa [Int.natAbs_mul,mul_assoc] using
      (Expansion.mono (B:=B) (f:=fun j => M^j) ((a:ℤ)*b) i hi)
  | add _ _ ih jh => rw [mul_add,mul_add,mul_add]; exact .add ih jh
  | bound _ hh ih => exact .bound ih (Nat.mul_le_mul_left _ hh)

private theorem size_bound (p : Poly B M n h z v) (hb : 0 < B) :
    z.natAbs * B ≤ h * B^n := by
  unfold Poly at p
  induction p with
  | zero => simp
  | mono a i hi =>
    rw [Int.natAbs_mul,Int.natAbs_pow, Int.natAbs_natCast, mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hi)
  | add _ _ ih jh =>
    apply (Nat.mul_le_mul_right B (Int.natAbs_add_le _ _)).trans
    rw [add_mul,add_mul]; exact Nat.add_le_add ih jh
  | bound _ hh ih => exact ih.trans (Nat.mul_le_mul_right _ hh)

private theorem divide (p : Poly B M n h z v) (hk : k ≤ n) :
    ∃ x y a b, Poly B M k h x a ∧ Poly B M (n-k) h y b ∧
      z = x + (B:ℤ)^k*y ∧ v = a + M^k*b := by
  unfold Poly at *
  induction p with
  | zero => exact ⟨0,0,0,0,.zero,.zero,by simp,by simp⟩
  | mono a i hi =>
    by_cases he : i < k
    · exact ⟨_,0,_,0,.mono a i he,.bound .zero (Nat.zero_le _),by simp,by simp⟩
    · refine ⟨0,_,0,_,.bound .zero (Nat.zero_le _),.mono a (i-k) (by omega),?_,?_⟩
      all_goals rw [zero_add,mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)]
  | add _ _ ih jh =>
    obtain ⟨x,y,a,b,hx,hy,rfl,rfl⟩ := ih
    obtain ⟨u,w,c,d,hu,hw,rfl,rfl⟩ := jh
    exact ⟨_,_,_,_,.add hx hu,.add hy hw,by ring,by ring⟩
  | bound _ hh ih =>
    obtain ⟨x,y,a,b,hx,hy,he,hv⟩ := ih
    exact ⟨x,y,a,b,.bound hx hh,.bound hy hh,he,hv⟩

theorem Poly.split (p : Poly B M n h z v) (hb : 2*h < B) (hk : k ≤ n) :
    ∃ a b, Poly B M k h (z.bmod (B^k)) a ∧ Poly B M (n-k) h (z.bdiv (B^k)) b ∧
      v = a + M^k*b := by
  obtain ⟨x,y,a,b,hx,hy,he,hv⟩ := divide p hk
  have hp : 0 < B := by omega
  have hp' : 0 < B^k := by positivity
  have lt : 2*x.natAbs < B^k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    rw [mul_assoc,mul_comm (B^k)]
    exact (Nat.mul_le_mul_left _ (size_bound hx hp)).trans_lt
      (by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hb hp')
  have e : z.bmod (B^k) = x := by
    rw [Int.bmod_eq_iff hp']
    refine ⟨by omega,by omega, -y, ?_⟩
    rw [he,Nat.cast_pow]; ring
  have d : z.bdiv (B^k) = y := by
    have ht := Int.bmod_add_bdiv z (B^k)
    rw [e,Nat.cast_pow] at ht
    replace ht := ht.trans he
    exact mul_left_cancel₀ (by positivity : (B:ℤ)^k ≠ 0) (add_left_cancel ht)
  rw [e,d]
  exact ⟨_,_,hx,hy,hv⟩

/-- Positive and negative parts stay separate during subdivision. -/
structure Cell where
  pos : ℕ
  neg : ℕ
  mass : ℕ

namespace Cell
def raw (z : Cell) : ℤ := (z.pos : ℤ) - z.neg
def Valid (f : Format) (M : ℝ) (z : Cell) (v : ℝ) := Poly f.base M f.stride z.mass z.raw v
def zero : Cell := ⟨0,0,0⟩
def add (a b : Cell) : Cell :=
  ⟨Nat.add a.pos b.pos, Nat.add a.neg b.neg, Nat.add a.mass b.mass⟩
def times (n : ℕ) (a : Cell) : Cell :=
  ⟨Nat.mul n a.pos, Nat.mul n a.neg, Nat.mul n a.mass⟩
def ofInt (h : ℕ) (x : ℤ) : Cell := ⟨x.toNat,(-x).toNat,h⟩
def check (f : Format) (z : Cell) :=
  let v := Nat.sub z.pos z.neg
  Nat.ble z.neg z.pos && Nat.ble (Nat.mul 2 z.mass + 1) f.base &&
    Nat.beq (Nat.land v (mask f.base f.stride)) v

variable {f : Format} {x y : Cell} {u : ℝ}

theorem Valid.of_poly (p : Poly f.base M f.stride h z v) : Valid f M (ofInt h z) v := by
  have e : (ofInt h z).raw = z := by simp only [raw,ofInt]; omega
  rw [Valid,e]; exact p

theorem Valid.zero : Valid f M Cell.zero 0 := by
  exact Expansion.zero

theorem Valid.add (hx : Valid f M x v) (hy : Valid f M y u) :
    Valid f M (x.add y) (v+u) := by
  have e : (x.add y).raw = x.raw + y.raw := by
    change ((↑(x.pos+y.pos : ℕ) : ℤ) - ↑(x.neg+y.neg : ℕ)) = _
    simp only [raw,Nat.cast_add]; ring
  rw [Valid,e]
  exact Expansion.add hx hy

theorem Valid.times (a : ℕ) (hx : Valid f M x v) :
    Valid f M (x.times a) (a*v) := by
  have e : (x.times a).raw = a*x.raw := by
    change ((↑(a*x.pos : ℕ) : ℤ) - ↑(a*x.neg : ℕ)) = _
    simp only [raw,Nat.cast_mul]; ring
  rw [Valid,e]
  exact Poly.times hx a

theorem Valid.nonneg (hx : Valid f M x v) (hc : check f x = true) (hm : 0 ≤ M) : 0 ≤ v := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
  obtain ⟨⟨ha,hb⟩,hc⟩ := hc
  have eq : f.base = 2^f.width * 2 := by rw [Format.base,pow_succ]
  have hp : 0 < 2^f.width := by positivity
  have hd : f.base / 2 = 2^f.width := by omega
  let g : Format := ⟨f.stride,1,f.width⟩
  unfold mask at hc
  rw [hd] at hc
  have hg : g.count = f.stride := Nat.mul_one _
  rw [← hg] at hc
  change (x.pos - x.neg) &&& ((2^g.width-1)*g.ones) = x.pos-x.neg at hc
  rw [flat,hg] at hc
  obtain ⟨he,hu⟩ := mask_sound (f.width+1) (2^f.width-1) f.stride (x.pos-x.neg)
    (by change _ < f.base; omega) hc
  apply Expansion.nonneg hx (fun i => pow_nonneg hm i) hb (a:=digit f.base (x.pos-x.neg))
  · rw [raw,← Nat.cast_sub ha]; exact congrArg Nat.cast he
  · intro i hi
    have := hu i hi
    change digit f.base (x.pos-x.neg) i ≤ 2^f.width-1 at this
    omega

end Cell
end RefinedBMV.Phase7H.Newton.Sweep
