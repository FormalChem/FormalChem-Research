import Conjectures.CoupledCluster.CCH4PolyEnvelope
import Conjectures.CoupledCluster.CCBeH2N2TensorCert

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

namespace W4_CoupledCluster.CCBeH2Integrals
open CCH4PolyEnvelope Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise

noncomputable section

def beh2Tube := Icc (2499/1000 : ℝ) (3151/1000)
def neighborhood := Ioo (2498/1000 : ℝ) (3152/1000)
def coord (z : ℝ) := (z - 2825/1000) / (327/1000)

theorem tube_subset : beh2Tube ⊆ neighborhood := by
  rintro z ⟨l,h⟩
  exact ⟨by linarith, by linarith⟩

open CCBeH2N2TensorCert.Insertion in
theorem insertion_subset (i : Fin 30) : patch i ⊆ Ioo (2499/1000 : ℝ) (3151/1000) := by
  have h : ∀ j, 2500000 ≤ mesh j ∧ mesh j ≤ 3150000 := by decide +kernel
  have l : (2500000:ℝ) ≤ mesh i.castSucc := by exact_mod_cast (h i.castSucc).1
  have u : (mesh i.succ:ℝ) ≤ 3150000 := by exact_mod_cast (h i.succ).2
  rintro z ⟨hz,ht⟩
  unfold p at hz ht
  exact ⟨by linarith, by linarith⟩

theorem coord_bound {z : ℝ} (h : z ∈ neighborhood) : |coord z| ≤ 1 := by
  unfold coord
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

def boysF (m : ℕ) (T : ℝ) := moment T m

theorem boysF_zero_arg (m : ℕ) : boysF m 0 = 1 / (2*(m:ℝ)+1) := moment_zero m

theorem boysF_four : boysF 4 0 = 1/9 := by norm_num [boysF_zero_arg]

theorem boysF_smooth (m : ℕ) : ContDiff ℝ 1 (boysF m) := by
  let f := fun x t : ℝ => t^(2*m) * Real.exp (-x*t^2)
  let g := fun x t : ℝ => t^(2*m) * ((-1*t^2) * Real.exp (-x*t^2))
  have hd (x : ℝ) : HasDerivAt (boysF m) (∫ t in (0:ℝ)..1, g x t) x := by
    have cf (u : ℝ) : Continuous (f u) := by unfold f; fun_prop
    have cg (u : ℝ) : Continuous (g u) := by unfold g; fun_prop
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := g) (μ := volume) (bound := fun t => ‖g (x-1) t‖)
      (Ioi_mem_nhds (show x-1 < x by linarith))
      (.of_forall fun u => (cf u).aestronglyMeasurable)
      ((cf x).intervalIntegrable ..) (cg x).aestronglyMeasurable ?_
      ((cg _).norm.intervalIntegrable ..) ?_).2
    · refine .of_forall fun t _ u hu => ?_
      change x - 1 < u at hu
      simp only [g, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      gcongr
    · refine .of_forall fun t _ u _ => ?_
      unfold g
      rw [mul_comm (-1*t^2)]
      exact (((hasDerivAt_id' u).neg.mul_const (t^2)).exp).const_mul _
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv (boysF m) = fun x => ∫ t in (0:ℝ)..1, g x t from funext fun x => (hd x).deriv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := g) (by unfold Function.uncurry g; fun_prop) continuous_const

end

/- Signed, packed monomials. One radix digit is reserved for each coefficient.
The relation keeps its full degree and an upper bound on the coefficient 1-norm. -/
namespace Packed
def D : ℕ := 2^72
def B : ℕ := 2^192
instance : NeZero D := ⟨by decide⟩

def Rep (x : ℝ) : ℕ → ℤ → ℤ → ℝ → Prop
  | 0, c, m, t => c = 0 ∧ 0 ≤ m ∧ t = 0
  | n+1, c, m, t => ∃ a b : ℤ, ∃ v : ℝ,
    c = a + B*b ∧ t = a + x*v ∧ Rep x n b (m-|a|) v

namespace Rep
variable {x u v : ℝ} {n k : ℕ} {c d m r : ℤ}

theorem zero (x : ℝ) (n : ℕ) (hm : 0 ≤ m) : Rep x n 0 m 0 := by
  induction n with
  | zero => exact ⟨rfl,hm,rfl⟩
  | succ n ih => exact ⟨0,0,0,by simp,by simp,by simpa using ih⟩

theorem mono (h : Rep x n c m u) (hm : m ≤ r) : Rep x n c r u := by
  induction n generalizing c m u r with
  | zero => exact ⟨h.1,h.2.1.trans hm,h.2.2⟩
  | succ n ih =>
    obtain ⟨a,b,t,hc,ht,hb⟩ := h
    exact ⟨a,b,t,hc,ht,ih hb (sub_le_sub hm le_rfl)⟩

theorem bound (h : Rep x n c m u) (hx : |x| ≤ 1) : |u| ≤ (m:ℝ) := by
  induction n generalizing c m u with
  | zero => rw [h.2.2,abs_zero]; exact_mod_cast h.2.1
  | succ n ih =>
    obtain ⟨a,b,t,_,rfl,hb⟩ := h
    have hi := ih hb
    push_cast at hi
    apply (abs_add_le ..).trans
    rw [abs_mul]
    linarith only [hi, mul_le_of_le_one_left (abs_nonneg t) hx]

theorem nonneg (h : Rep x n c m u) : 0 ≤ m := by
  induction n generalizing c m u with
  | zero => exact h.2.1
  | succ n ih =>
    obtain ⟨a,b,t,_,_,hb⟩ := h
    exact (abs_nonneg a).trans (sub_nonneg.mp (ih hb))

theorem pad (h : Rep x n c m u) (hn : n ≤ k) : Rep x k c m u := by
  induction n generalizing c m u k with
  | zero => rw [h.1,h.2.2]; exact zero x k h.2.1
  | succ n ih =>
    obtain ⟨a,b,t,hc,ht,hb⟩ := h
    cases k with
    | zero => omega
    | succ k => exact ⟨a,b,t,hc,ht,ih hb (by omega)⟩

theorem add (h : Rep x n c m u) (g : Rep x n d r v) : Rep x n (c+d) (m+r) (u+v) := by
  induction n generalizing c m u d r v with
  | zero => exact ⟨by rw [h.1,g.1,zero_add],add_nonneg h.2.1 g.2.1,by rw [h.2.2,g.2.2,zero_add]⟩
  | succ n ih =>
    obtain ⟨a,b,t,rfl,rfl,hb⟩ := h
    obtain ⟨p,q,w,rfl,rfl,hq⟩ := g
    refine ⟨a+p,b+q,t+w,by ring,by push_cast; ring,(ih hb hq).mono ?_⟩
    linarith [abs_add_le a p]

theorem times (a : ℤ) (h : Rep x n c m u) : Rep x n (a*c) (|a| *m) (a*u) := by
  induction n generalizing c m u with
  | zero =>
    exact ⟨by rw [h.1,mul_zero],mul_nonneg (abs_nonneg _) h.2.1,by rw [h.2.2,mul_zero]⟩
  | succ n ih =>
    obtain ⟨p,q,w,rfl,rfl,hq⟩ := h
    exact ⟨a*p,a*q,a*w,by ring,by push_cast; ring,by rw [abs_mul,← mul_sub]; exact ih hq⟩

theorem mul (h : Rep x n c m u) (g : Rep x k d r v) : Rep x (n+k) (c*d) (m*r) (u*v) := by
  induction n generalizing c m u with
  | zero =>
    rw [h.1,h.2.2,zero_mul,zero_mul]
    exact zero x _ (mul_nonneg h.2.1 g.nonneg)
  | succ n ih =>
    obtain ⟨a,b,t,rfl,rfl,hb⟩ := h
    rw [Nat.succ_add]
    have hh : Rep x (n+k+1) (B*(b*d)) ((m-|a|)*r) (x*(t*v)) :=
      ⟨0,_,_,by rw [zero_add],by rw [Int.cast_zero,zero_add],by simpa using ih hb⟩
    convert! ((g.times a).pad (k := n+k+1) (by omega)).add hh using 1 <;> ring

end Rep

def spread (n : ℕ) := (B^n-1)/(B-1)
def H : ℕ := 2^191
def low (n : ℕ) (c : ℤ) : ℤ :=
  ((c + ↑(H*spread n)).toNat &&& ((D-1)*spread n) : ℕ)
def shrink (n : ℕ) (c : ℤ) := (c - low n c) / (D:ℤ)

private theorem spread_succ (n : ℕ) : spread (n+1) = 1 + B*spread n := by
  have hb : 1 < B := by decide
  have h (k : ℕ) : B^k - 1 = (B-1)*spread k := by
    exact (Nat.mul_div_cancel' (show B-1 ∣ B^k-1 from Nat.sub_one_dvd_pow_sub_one B k)).symm
  apply Nat.eq_of_mul_eq_mul_left (show 0 < B-1 by omega)
  rw [← h, mul_add,mul_one, mul_left_comm, ← h,pow_succ',Nat.mul_sub,mul_one]
  have hh := Nat.le_mul_of_pos_right B (show 0 < B^n by positivity)
  omega

private theorem mask_add {i j : ℕ} (hi : i < B) (hj : j < B) (a b : ℕ) :
    (i+B*a) &&& (j+B*b) = (i &&& j) + B*(a &&& b) := by
  have hp : 0 < B := by decide
  rw [← Nat.mod_add_div ((i+B*a) &&& (j+B*b)) B]
  unfold B
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp only [← show B = 2^192 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hj, zero_add]

private theorem shifted {n : ℕ} {c m : ℤ} {t x : ℝ}
    (h : Rep x n c m t) (hm : m < H) : 0 ≤ c + ↑(H*spread n) := by
  induction n generalizing c m t with
  | zero => rw [h.1]; positivity
  | succ n ih =>
    obtain ⟨a,b,v,rfl,_,hb⟩ := h
    have := abs_nonneg a
    have := neg_le_abs a
    have h₁ := hb.nonneg
    have h₂ := ih hb (by omega)
    rw [spread_succ]
    push_cast at h₂ ⊢
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) h₂, show 0 ≤ a+(H:ℤ) by omega]

private theorem low_step {a b m : ℤ} {x t : ℝ} {n : ℕ}
    (hb : Rep x n b (m-|a|) t) (hm : m < H) :
    low (n+1) (a+B*b) = a % D + B * low n b := by
  have := abs_nonneg a
  have := neg_le_abs a
  have := le_abs_self a
  have ha := hb.nonneg
  have ht := shifted hb (by omega : m - |a| < H)
  have h₀ : 0 ≤ a+H := by omega
  have he : (a+B*b + ↑(H*spread (n+1)) : ℤ).toNat =
      (a+H).toNat + B * (b+↑(H*spread n)).toNat := by
    rw [spread_succ]
    have he : (a+B*b + ↑(H*(1+B*spread n)) : ℤ) =
        a+H+B*(b+↑(H*spread n)) := by push_cast; ring
    rw [he,Int.toNat_add h₀ (by positivity),Int.toNat_mul (by positivity) ht,
      Int.toNat_natCast]
  have hp : (a+H).toNat < B := by
    have : B = 2*H := by decide
    omega
  have hd : (D-1)*spread (n+1) = (D-1)+B*((D-1)*spread n) := by rw [spread_succ]; ring
  unfold low
  rw [he,hd,mask_add hp (by decide),D,Nat.and_two_pow_sub_one_eq_mod]
  push_cast
  rw [Int.toNat_of_nonneg h₀,Int.add_emod,show (H:ℤ) % 4722366482869645213696 = 0 by decide,
    add_zero, Int.emod_emod]

theorem Rep.shrink_sound {n : ℕ} {c m : ℤ} {t x : ℝ}
    (h : Rep x n c m t) (hm : m < H) (hx : |x| ≤ 1) :
    ∃ v, Rep x n (shrink n c) (m/D+n) v ∧ |t-D*v| ≤ (n:ℝ)*D := by
  have hd : (0:ℤ) < D := by decide
  induction n generalizing c m t with
  | zero =>
    refine ⟨0,?_,by simp [h.2.2]⟩
    exact ⟨by rw [h.1]; rfl, by simpa using Int.ediv_nonneg h.2.1 hd.le,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,t,rfl,rfl,hb⟩ := h
    have := abs_nonneg a
    obtain ⟨v,hv,he⟩ := ih hb (by omega)
    have hh : shrink (n+1) (a+B*b) = a/D + (B:ℤ)*shrink n b := by
      have he : (D:ℤ) ∣ b-low n b := by
        cases n with
        | zero => rw [hb.1]; exact dvd_zero _
        | succ n =>
          obtain ⟨p,q,w,rfl,_,hq⟩ := hb
          rw [low_step hq (by omega), add_sub_add_comm]
          exact dvd_add (by rw [← Int.mul_ediv_self]; exact dvd_mul_right ..)
            (by rw [← mul_sub]; exact dvd_mul_of_dvd_left (by decide : (D:ℤ) ∣ B) _)
      unfold shrink
      rw [low_step hb hm,add_sub_add_comm,← mul_sub,← Int.mul_ediv_self,add_comm,
        Int.add_mul_ediv_left _ _ hd.ne', Int.mul_ediv_assoc _ he,add_comm]
    refine ⟨(↑(a/(D:ℤ)) : ℝ)+x*v, ⟨_,_,_,hh,rfl,hv.mono ?_⟩, ?_⟩
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, abs_le]
      norm_num [D]
      constructor <;> cases le_total a 0 <;> simp [abs_of_nonneg, abs_of_nonpos, *] <;> omega
    · have he' : |(a:ℝ)-D*↑(a/(D:ℤ))| ≤ D := by
        have hs : (a:ℝ)-D*↑(a/(D:ℤ)) = ↑(a%(D:ℤ)) := by
          exact_mod_cast (Int.emod_def a D).symm
        rw [hs]
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg a hd.ne')).trans_le
          (Int.emod_lt_of_pos _ hd).le
      rw [show (a:ℝ)+x*t-D*(↑(a/(D:ℤ))+x*v) =
          (a-D*↑(a/(D:ℤ)))+x*(t-D*v) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,Nat.cast_add,Nat.cast_one]
      linarith only [he',he,mul_le_of_le_one_left (abs_nonneg (t-(D:ℝ)*v)) hx]


def digit (c : ℤ) := (c+H)%B-H
def rest (c : ℤ) := (c+H)/B

def weight : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1,c => if c = 0 then 0 else |digit c| + weight n (rest c)

private theorem split {a b : ℤ} (ha : |a| < H) :
    digit (a+B*b) = a ∧ rest (a+B*b) = b := by
  have h : B = 2*H := by decide
  rw [abs_lt] at ha
  have hl : 0 ≤ a+(H:ℤ) := by omega
  have hu : a+(H:ℤ) < B := by omega
  unfold digit rest
  rw [add_right_comm a, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by decide),
    Int.emod_eq_of_lt hl hu, Int.ediv_eq_zero_of_lt hl hu]
  simp

theorem Rep.tight {x u : ℝ} {n : ℕ} {c m : ℤ}
    (h : Rep x n c m u) (hm : m < H) : Rep x n c (weight n c) u := by
  induction n generalizing c m u with
  | zero => exact ⟨h.1,le_rfl,h.2.2⟩
  | succ n ih =>
    obtain ⟨a,b,t,rfl,rfl,hb⟩ := h
    obtain ⟨ha,hr⟩ := split (b := b) ((sub_nonneg.mp hb.nonneg).trans_lt hm)
    refine ⟨a,b,t,rfl,rfl,?_⟩
    have hi := ih hb (lt_of_le_of_lt (sub_le_self _ (abs_nonneg _)) hm)
    rw [weight]
    split
    · rename_i hz
      rw [hz] at ha hr
      rw [← hr] at hi
      rw [← ha,← hr]
      have hzero (j : ℕ) : weight j (rest 0) = 0 := by
        cases j <;> rfl
      rw [hzero] at hi
      rw [show digit 0 = 0 by rfl, abs_zero, sub_zero]
      exact hi
    · rw [ha,hr,add_sub_cancel_left]
      exact hi

structure TM where
  n : ℕ
  c : ℤ
  m : ℤ
  e : ℤ
  ok : Bool
  deriving Repr

abbrev I := IntInterval D

namespace TM
def Mem (p : TM) (x y : ℝ) := p.ok = true → ∃ t, Rep x p.n p.c p.m t ∧ |y*D-t| ≤ p.e

def exact (a : ℤ) : TM := ⟨1,a,|a|,0,true⟩
def fixed (i : I) : TM := ⟨1,i.lo,|i.lo|,i.hi-i.lo,true⟩
def rat (a : ℚ) := fixed (.rat a)
def var : TM := ⟨2,B*D,D,0,true⟩
def add (p q : TM) : TM :=
  ⟨max p.n q.n,p.c+q.c,p.m+q.m,p.e+q.e,p.ok && q.ok⟩
def neg (p : TM) : TM := ⟨p.n,-p.c,p.m,p.e,p.ok⟩
def sub (p q : TM) := p.add q.neg
def mul (p q : TM) : TM :=
  let n := p.n+q.n
  ⟨n,shrink n (p.c*q.c), p.m*q.m/D+n,
    (p.e*(q.m+q.e)+p.m*q.e)/D + 1 + n,
    p.ok && q.ok && decide (p.m*q.m < H)⟩

def tighten (p : TM) : TM :=
  ⟨p.n,p.c,weight p.n p.c,p.e,p.ok && decide (p.m < H)⟩

variable {p q : TM} {x y z : ℝ}

private theorem single (x : ℝ) (a : ℤ) : Rep x 1 a |a| a :=
  ⟨a,0,0,by simp,by simp,by simp [Rep]⟩

theorem mem_exact (x : ℝ) (a : ℤ) : (exact a).Mem x (a/D) := by
  intro _
  exact ⟨a,single x a,by simp [exact]⟩

theorem mem_fixed {i : I} (hi : i.Mem y) (x : ℝ) : (fixed i).Mem x y := by
  intro _
  refine ⟨i.lo,single x i.lo,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  simpa only [fixed,Int.cast_sub] using sub_le_sub hi.2 (le_refl (i.lo:ℝ))

theorem mem_rat (a : ℚ) (x : ℝ) : (rat a).Mem x a := mem_fixed (IntInterval.mem_rat _) _

theorem mem_var (x : ℝ) : var.Mem x x := by
  intro _
  refine ⟨x*D, ⟨0,D,D,by simp [var],by simp,?_⟩,by simp [var]⟩
  simpa [var] using single x (D:ℤ)

theorem mem_add (hp : p.Mem x y) (hq : q.Mem x z) : (p.add q).Mem x (y+z) := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u,hu,he⟩ := hp ha
  obtain ⟨v,hv,hf⟩ := hq hb
  refine ⟨u+v,(hu.pad (le_max_left ..)).add (hv.pad (le_max_right ..)),?_⟩
  rw [add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add he hf).trans_eq (Int.cast_add ..).symm)

theorem mem_neg (hp : p.Mem x y) : p.neg.Mem x (-y) := by
  intro h
  obtain ⟨u,hu,he⟩ := hp h
  exact ⟨-u,by simpa [neg] using hu.times (-1),by rw [neg_mul,neg_sub_neg,abs_sub_comm]; exact he⟩

theorem mem_sub (hp : p.Mem x y) (hq : q.Mem x z) : (p.sub q).Mem x (y-z) := by
  rw [sub_eq_add_neg]
  exact mem_add hp (mem_neg hq)

theorem mem_tighten (hp : p.Mem x y) : p.tighten.Mem x y := by
  intro h
  obtain ⟨hp',hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u,hu,he⟩ := hp hp'
  exact ⟨u,hu.tight (of_decide_eq_true hb),he⟩

private theorem round_up (a : ℤ) : (a:ℝ) ≤ (↑(a/(D:ℤ)) + 1:ℝ) * D := by
  exact_mod_cast (show a ≤ (a/D+1)*(D:ℤ) by norm_num [D]; omega)

theorem mem_mul (hx : |x| ≤ 1) (hp : p.Mem x y) (hq : q.Mem x z) :
    (p.mul q).Mem x (y*z) := by
  simp only [Mem, mul, Bool.and_eq_true_iff, decide_eq_true_eq]
  rintro ⟨⟨ha,hb⟩,hm⟩
  obtain ⟨u,hu,he⟩ := hp ha
  obtain ⟨v,hv,hf⟩ := hq hb
  obtain ⟨w,hw,hw'⟩ := (hu.mul hv).shrink_sound hm hx
  refine ⟨w,hw,?_⟩
  have hv' : |z*D| ≤ (q.m:ℝ)+q.e := by
    simpa [add_comm] using (abs_add_le (z*D-v) v).trans (add_le_add hf (hv.bound hx))
  have h₁ := mul_le_mul he hv' (abs_nonneg _) ((abs_nonneg _).trans he)
  have h₂ := mul_le_mul (hu.bound hx) hf (abs_nonneg _) ((abs_nonneg _).trans (hu.bound hx))
  rw [← abs_mul] at h₁ h₂
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < D by norm_num [D])
  rw [← abs_of_pos (show (0:ℝ) < D by norm_num [D]), ← abs_mul, abs_of_pos (show (0:ℝ) < D by norm_num [D]),
    show (y*z*D-w)*D = ((y*D-u)*(z*D)+u*(z*D-v))+(u*v-D*w) by ring]
  apply (abs_add_le ..).trans
  refine (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) hw').trans ?_
  have h := round_up (p.e*(q.m+q.e)+p.m*q.e)
  push_cast at h ⊢
  linarith only [h]

end TM

namespace Series

noncomputable section
def poly (p : ℕ → ℝ) (N : ℕ) (x : ℝ) := ∑ i ∈ Finset.range N, p i * x^i

def err (a b x : ℝ) (N : ℕ) := Real.exp (-a+b*x) - poly (expCoeff a b) N x

private theorem tail (a b x : ℝ) (N : ℕ) :
    err a b x N = Real.exp (-a) * ∑' i : ℕ, (b*x)^(i+N) / (i+N).factorial := by
  have he : Real.exp (b*x) = ∑' i : ℕ, (b*x)^i / i.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [err, Real.exp_add, he, ← (NormedSpace.expSeries_div_summable (b*x)).sum_add_tsum_nat_add N,
    mul_add, add_sub_right_comm, add_eq_right, sub_eq_zero, poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, expCoeff]
  ring

private theorem tail_bound (a b x : ℝ) (hb : 0 ≤ b) (hx : |x| ≤ 1) (N : ℕ) :
    |err a b x N| ≤ err a b 1 N := by
  have h := (summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable (b*x))
  rw [tail,tail,mul_one,abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h.norm).trans (Summable.tsum_le_tsum ?_ h.norm
    ((summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable b)))
  intro i
  simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg hb, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hb hx) _) (by positivity)

def seed (m : Option ℕ) (a : ℝ) : ℝ :=
  match m with
  | none => Real.exp (-a)
  | some k => moment a k

def term (m : Option ℕ) (a b : ℝ) (i : ℕ) :=
  seed (m.map (·+i)) a * b^i / i.factorial

def integrand (m : ℕ) (a b x : ℝ) (N : ℕ) (t : ℝ) :=
  t^(2*m) * err (a*t^2) (b*t^2) x N

private theorem integrand_cont (m : ℕ) (a b x : ℝ) (N : ℕ) :
    Continuous (integrand m a b x N) := by
  unfold integrand err poly expCoeff
  fun_prop

private theorem integral_err (m : ℕ) (a b x : ℝ) (N : ℕ) :
    (∫ t in (0:ℝ)..1, integrand m a b x N t) =
      moment (a-b*x) m - poly (term (some m) a b) N x := by
  simp only [integrand,err,poly,mul_sub,Finset.mul_sum]
  rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) ..)
    (by exact Continuous.intervalIntegrable (by unfold expCoeff; fun_prop) ..)]
  congr 1
  · unfold moment
    congr 1
    ext t
    congr 2
    ring
  · rw [intervalIntegral.integral_finsetSum
      (fun i _ => Continuous.intervalIntegrable (by unfold expCoeff; fun_prop) ..)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [term, Option.map_some, seed, moment, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_div]
    congr 1
    ext t
    rw [expCoeff, mul_pow, pow_mul, neg_mul, Nat.mul_add, pow_add, pow_mul t 2 i]
    ring

theorem enclosure (m : Option ℕ) (a b x : ℝ) (hb : 0 ≤ b) (hx : |x| ≤ 1) (N : ℕ) :
    |seed m (a-b*x) - poly (term m a b) N x| ≤
      seed m (a-b) - poly (term m a b) N 1 := by
  cases m with
  | none =>
    simpa [seed,err,poly,term,expCoeff,neg_sub,sub_eq_neg_add] using tail_bound a b x hb hx N
  | some k =>
    have h1 := integral_err k a b 1 N
    rw [mul_one] at h1
    simp only [seed, ← integral_err, ← h1]
    have h (t : ℝ) : |integrand k a b x N t| ≤ integrand k a b 1 N t := by
      have ht : 0 ≤ t^(2*k) := by rw [pow_mul]; positivity
      rw [integrand,abs_mul,abs_of_nonneg ht,integrand]
      exact mul_le_mul_of_nonneg_left (tail_bound _ _ _ (by positivity) hx N) ht
    rw [abs_le]
    have hc (u) := (integrand_cont k a b u N).intervalIntegrable (0:ℝ) 1 (μ := volume)
    constructor
    · rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono zero_le_one (hc 1).neg (hc x)
        fun t => (abs_le.mp (h t)).1
    · exact intervalIntegral.integral_mono zero_le_one (hc x) (hc 1)
        fun t => (abs_le.mp (h t)).2

end

def box (m : Option ℕ) (a : ℕ) : Fine :=
  match m with
  | none => expStart a
  | some i => boysMoment a i

theorem box_sound (m : Option ℕ) (a : ℕ) : (box m a).Mem (seed m a) := by
  cases m with
  | none => simpa [box,seed] using expStart_sound (show (0:ℚ) ≤ a by positivity)
  | some i => simpa [box,seed] using boysMoment_sound (show (0:ℚ) ≤ a by positivity) i

def coeff (m : Option ℕ) (a b i : ℕ) : I :=
  (powerWeight (box (m.map (·+i)) a) b i).rescale D

theorem coeff_sound (m : Option ℕ) (a b i : ℕ) :
    (coeff m a b i).Mem (term m a b i) := by
  simpa [coeff,term] using IntInterval.mem_rescale
    (powerWeight_sound (box_sound (m.map (·+i)) a) (show (0:ℚ) ≤ b by positivity) i) D


def horner (u : TM) (f : ℕ → I) : ℕ → TM
  | 0 => TM.exact 0
  | n+1 => (TM.fixed (f 0)).add (u.mul (horner u (fun i => f (i+1)) n))

def minSum (f : ℕ → I) : ℕ → ℤ
  | 0 => 0
  | n+1 => (f 0).lo + minSum (fun i => f (i+1)) n

theorem horner_sound {u : TM} {x t : ℝ} (hx : |x| ≤ 1) (hu : u.Mem x t)
    {f : ℕ → I} {g : ℕ → ℝ} (hf : ∀ i, (f i).Mem (g i)) (n : ℕ) :
    (horner u f n).Mem x (poly g n t) ∧ (minSum f n : ℝ) ≤ poly g n 1*D := by
  induction n generalizing g f with
  | zero => simpa [horner,minSum,poly] using TM.mem_exact x 0
  | succ n ih =>
    have splitP (s : ℝ) : poly g (n+1) s = g 0 + s * poly (fun i => g (i+1)) n s := by
      rw [poly,Finset.sum_range_succ',poly,Finset.mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    obtain ⟨ha,hb⟩ := ih (g := fun i => g (i+1)) (f := fun i => f (i+1)) fun i => hf _
    rw [splitP,splitP,one_mul,add_mul,horner,minSum,Int.cast_add]
    exact ⟨TM.mem_add (TM.mem_fixed (hf 0) x) (TM.mem_mul hx hu ha),add_le_add (hf 0).1 hb⟩


end Series

namespace TM
variable {x y : ℝ} {p : TM}

theorem bound (hx : |x| ≤ 1) (hp : p.Mem x y) (ho : p.ok = true) :
    |y*D| ≤ (p.m:ℝ)+p.e := by
  obtain ⟨u,hu,he⟩ := hp ho
  simpa [add_comm] using (abs_add_le (y*D-u) u).trans (add_le_add he (hu.bound hx))

def pack : List ℤ → ℤ
  | [] => 0
  | a::l => a+B*pack l

def mass : List ℤ → ℤ
  | [] => 0
  | a::l => |a|+mass l

noncomputable def value (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a+x*value x l

def row (l : List ℤ) : TM := ⟨l.length,pack l,mass l,0,true⟩

theorem rep_row (x : ℝ) (l : List ℤ) : Rep x l.length (pack l) (mass l) (value x l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl,rfl⟩
  | cons a l ih =>
    exact ⟨a,pack l,value x l,rfl,rfl,by rw [mass,add_sub_cancel_left]; exact ih⟩

theorem mem_row (x : ℝ) (l : List ℤ) : (row l).Mem x (value x l/D) := by
  intro _
  exact ⟨_,rep_row x l,by simp [row]⟩

def fit (p : TM) (l : List ℤ) : TM :=
  let e := (p.sub (row l)).tighten
  { row l with e := e.m+e.e, ok := e.ok }

theorem mem_fit (hx : |x| ≤ 1) (hp : p.Mem x y) (l : List ℤ) : (p.fit l).Mem x y := by
  intro h
  refine ⟨_,rep_row x l,?_⟩
  have he := bound hx (mem_tighten (mem_sub hp (mem_row x l))) h
  rw [sub_mul,div_mul_cancel₀ _ (by norm_num [D])] at he
  simpa only [fit,Int.cast_add] using he

def quad (p : TM) : TM := p.fit [digit p.c,digit (rest p.c),digit (rest (rest p.c))]

end TM
namespace Series

/-- The centered argument has exactly three slots. During Horner evaluation
only the packed coefficient product is needed at each step. All mass and
rounding bounds below are derived once for the whole series. -/
def validRows (f : ℕ → I) : ℕ → Bool
  | 0 => true
  | n+1 => decide (0 ≤ (f 0).lo ∧ (f 0).hi - (f 0).lo ≤ 3) &&
    validRows (fun i => f (i+1)) n

def code (u : ℤ) (f : ℕ → I) : ℕ → ℤ
  | 0 => 0
  | n+1 => (f 0).lo + shrink (3*(n+1)+1) (u * code u (fun i => f (i+1)) n)

def fast (u : TM) (f : ℕ → I) (n : ℕ) : TM :=
  ⟨3*n+1,code u.c f n,2*(D:ℤ),n*(100+2*u.e),
    validRows f n && u.ok && decide (minSum f n ≤ D ∧ n ≤ 30 ∧ u.n = 3 ∧
      u.m+u.e ≤ D ∧ 0 ≤ u.e ∧ 0 ≤ u.m)⟩

private theorem times_upper {u v : ℤ} (h : u ≤ v*D) : u / D ≤ v := by
  norm_num [D] at h ⊢
  omega

private theorem fast_bounds (u : TM) (f : ℕ → I) (n : ℕ) (hn : n ≤ 30)
    (hv : validRows f n = true) (hs : minSum f n ≤ D)
    (hu : u.ok = true) (hl : u.n = 3)
    (h : u.m+u.e ≤ D) (he : 0 ≤ u.e) (hm : 0 ≤ u.m) :
    let v := horner u f n
    v.ok = true ∧ v.n = 3*n+1 ∧ v.c = code u.c f n ∧
      v.m ≤ minSum f n + n*100 ∧ v.e ≤ n*(100+2*u.e) := by
  induction n generalizing f with
  | zero => simp [horner,TM.exact,code,minSum]
  | succ n ih =>
    simp only [validRows,Bool.and_eq_true_iff,decide_eq_true_eq] at hv
    rw [minSum] at hs
    let g := fun i => f (i+1)
    let v := horner u g n
    have hsub : minSum g n ≤ D := le_trans (le_add_of_nonneg_left hv.1.1) hs
    obtain ⟨hok,hnv,hcv,hmv,hev⟩ := ih g (by omega) hv.2 hsub
    have hm2 : v.m ≤ 2*D := by
      change v.m ≤ minSum g n + n*100 at hmv
      norm_num [D] at hsub ⊢
      omega
    have hu' : u.m ≤ D := by omega
    have hmul : u.m*v.m ≤ v.m*(D:ℤ) := by
      have hn' : 0 ≤ v.m := by
        have hnonneg (j : ℕ) (f : ℕ → I) : 0 ≤ (horner u f j).m := by
          induction j generalizing f with
          | zero => simp [horner,TM.exact]
          | succ j ih =>
            simp only [horner,TM.add,TM.fixed,TM.mul]
            exact add_nonneg (abs_nonneg _) (add_nonneg
              (Int.ediv_nonneg (mul_nonneg hm (ih _)) (by positivity)) (by positivity))
        exact hnonneg _ _
      rw [mul_comm u.m]
      exact mul_le_mul_of_nonneg_left hu' hn'
    have herr : u.e*(v.m+v.e)+u.m*v.e ≤ (2*u.e+n*(100+2*u.e))*(D:ℤ) := by
      have hnonneg : 0 ≤ (n:ℤ)*(100+2*u.e) := by positivity
      calc
        _ = u.e*v.m+(u.e+u.m)*v.e := by ring
        _ ≤ u.e*(2*D)+(D:ℤ)*(n*(100+2*u.e)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hm2 he) ?_
          exact (mul_le_mul_of_nonneg_left hev (add_nonneg he hm)).trans
            (mul_le_mul_of_nonneg_right (by omega) hnonneg)
        _ = _ := by ring
    have hh : u.m*v.m < H := hmul.trans_lt
      ((mul_le_mul_of_nonneg_right hm2 (Nat.cast_nonneg D)).trans_lt (by decide))
    have hlen : u.n+v.n = 3*(n+1)+1 := by
      change v.n = 3*n+1 at hnv
      omega
    have h₁ := times_upper hmul
    have h₂ := times_upper herr
    have h₃ := hv.1.2
    rw [horner]
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hu,hok⟩,decide_eq_true hh⟩
    · change max 1 (u.n+v.n) = _
      omega
    · change (f 0).lo+shrink (u.n+v.n) (u.c*v.c) = _
      change v.c = _ at hcv
      rw [hlen,hcv,code]
    · change |(f 0).lo|+(u.m*v.m/D+↑(u.n+v.n)) ≤ _
      rw [abs_of_nonneg hv.1.1,minSum,hlen]
      change v.m ≤ minSum g n + n*100 at hmv
      change (f 0).lo+(u.m*v.m/D+↑(3*(n+1)+1)) ≤ (f 0).lo + minSum g n + _
      omega
    · change (f 0).hi - (f 0).lo + ((u.e*(v.m+v.e)+u.m*v.e)/D+1+↑(u.n+v.n)) ≤ _
      rw [hlen]
      push_cast
      nlinarith only [h₂,h₃,show (n:ℤ) ≤ 29 by omega]

theorem fast_sound {u : TM} {x t : ℝ} (hx : |x| ≤ 1) (hu : u.Mem x t)
    {f : ℕ → I} {g : ℕ → ℝ} (hf : ∀ i, (f i).Mem (g i)) (n : ℕ) :
    (fast u f n).Mem x (poly g n t) ∧ (minSum f n : ℝ) ≤ poly g n 1*D := by
  obtain ⟨ha,hb⟩ := horner_sound hx hu hf n
  refine ⟨?_,hb⟩
  intro hh
  simp only [fast,Bool.and_eq_true_iff,decide_eq_true_eq] at hh
  obtain ⟨⟨hv,ho⟩,hs,hn,hl,h,he,hm⟩ := hh
  obtain ⟨hok,hnv,hcv,hmv,hev⟩ := fast_bounds u f n hn hv hs ho hl h he hm
  obtain ⟨t,ht,he'⟩ := ha hok
  rw [hnv,hcv] at ht
  exact ⟨_,ht.mono (show _ ≤ 2*(D:ℤ) by norm_num [D] at hs ⊢; omega),
    he'.trans (by exact_mod_cast hev)⟩

def length (a : ℕ) := if a < 4 then 22 else 30

def atCenter (m : Option ℕ) (a b : ℕ) (p : TM) : TM :=
  let u := (((TM.rat a).sub p).mul (TM.rat (1/b))).quad
  let f := coeff m a b
  let v := fast u f (length a)
  let e := ((box m (a-b)).rescale D).hi - minSum f (length a)
  ⟨v.n,v.c,v.m,v.e+e,v.ok && u.ok && decide (u.m+u.e ≤ D)⟩

theorem center_sound (m : Option ℕ) {a b : ℕ} (ha : b ≤ a) (hb : 0 < b)
    {p : TM} {x y : ℝ} (hx : |x| ≤ 1) (hp : p.Mem x y) :
    (atCenter m a b p).Mem x (seed m y) := by
  let u := (((TM.rat a).sub p).mul (TM.rat (1/b))).quad
  let t := ((a:ℝ)-y)*(1/b)
  let f := coeff m a b
  let v := fast u f (length a)
  have hu : u.Mem x t := by
    apply TM.mem_fit hx
    simpa [t] using TM.mem_mul hx (TM.mem_sub (TM.mem_rat a x) hp) (TM.mem_rat (1/b) x)
  intro h
  change (v.ok && u.ok && decide (u.m+u.e ≤ D)) = true at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  have ht : |t| ≤ 1 := by
    have hs := TM.bound hx hu h.1.2
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)] at hs
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < D by norm_num [D])
    rw [one_mul]
    exact hs.trans (by exact_mod_cast h.2)
  obtain ⟨hm,hs⟩ := fast_sound hx hu (coeff_sound m a b) (length a)
  obtain ⟨w,hw,hw'⟩ := hm h.1.1
  have he := enclosure m a b t (by positivity) ht (length a)
  rw [show (a:ℝ)-b*t = y by unfold t; field_simp; ring] at he
  have hc := (IntInterval.mem_rescale (box_sound m (a-b)) D).2
  rw [Nat.cast_sub ha] at hc
  refine ⟨w,hw,?_⟩
  have hh := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) D)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D),sub_mul,sub_mul] at hh
  simp only [atCenter,Int.cast_add,Int.cast_sub]
  have hb' := abs_add_le (seed m y*D-poly (term m a b) (length a) t*D)
    (poly (term m a b) (length a) t*D-w)
  rw [sub_add_sub_cancel] at hb'
  linarith only [hb',hw',hh,hs,hc]

/-- One grid for exponential and Boys arguments. The displacement to the
selected anchor is included in the checked polynomial norm. -/
def anchor (n : ℕ) : {p : ℕ × ℕ // p.2 ≤ p.1 ∧ 0 < p.2} :=
  if n < 3 then ⟨(2,2),by decide⟩ else
  if n < 7 then ⟨(5,4),by decide⟩ else
  if n < 11 then ⟨(9,5),by decide⟩ else
  if n < 16 then ⟨(14,7),by decide⟩ else
  if n < 23 then ⟨(20,9),by decide⟩ else
  if n < 32 then ⟨(28,13),by decide⟩ else
  if n < 44 then ⟨(39,17),by decide⟩ else
  if n < 62 then ⟨(55,24),by decide⟩ else
  if n < 89 then ⟨(78,34),by decide⟩ else
  if n < 125 then ⟨(110,49),by decide⟩ else
  if n < 177 then ⟨(155,69),by decide⟩ else
  if n < 249 then ⟨(219,97),by decide⟩ else
  if n < 349 then ⟨(307,137),by decide⟩ else
  if n < 492 then ⟨(433,191),by decide⟩ else
  ⟨(600,264),by decide⟩

def grid (n : ℕ) := (anchor n).val

theorem grid_bounds (n : ℕ) : (grid n).2 ≤ (grid n).1 ∧ 0 < (grid n).2 :=
  (anchor n).property

def choose (p : TM) := (digit p.c).toNat / D

def bindNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f k.succ

theorem bindNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : bindNat n f = f n := by
  cases n <;> rfl

def bindInt {α : Type} (a : ℤ) (f : ℤ → α) : α :=
  match a with
  | .ofNat n => bindNat n fun k => f (.ofNat k)
  | .negSucc n => bindNat n fun k => f (.negSucc k)

theorem bindInt_eq {α : Type} (a : ℤ) (f : ℤ → α) : bindInt a f = f a := by
  cases a <;> simp only [bindInt,bindNat_eq]

/-- Force the numeric argument before using it as a key. Equal distance
polynomials then share a series independently of shell and Cartesian axis. -/
def memo (p : TM) (f : TM → TM) : TM :=
  bindNat p.n fun n => bindInt p.c fun c => bindInt p.m fun m => bindInt p.e fun e =>
    if p.ok then f ⟨n,c,m,e,true⟩ else f ⟨n,c,m,e,false⟩

theorem memo_eq (p : TM) (f : TM → TM) : memo p f = f p := by
  cases p with
  | mk _ _ _ _ b => cases b <;> simp [memo,bindNat_eq,bindInt_eq]

def model (m : Option ℕ) (p : TM) : TM :=
  if p.c = 0 ∧ p.e = 0 ∧ p.m < H then
    { TM.fixed ((box m 0).rescale D) with ok := p.ok }
  else
    bindNat (grid (choose p)).1 fun a => bindNat (grid (choose p)).2 fun b => atCenter m a b p

theorem model_sound (m : Option ℕ) {p : TM} {x y : ℝ} (hx : |x| ≤ 1) (hp : p.Mem x y) :
    (model m p).Mem x (seed m y) := by
  unfold model
  split
  · rename_i h
    intro ho
    have he := TM.bound hx (TM.mem_tighten hp)
      (Bool.and_eq_true_iff.mpr ⟨ho,decide_eq_true h.2.2⟩)
    have hw : weight p.n 0 = 0 := by cases p.n <;> rfl
    simp only [TM.tighten,h.1,h.2.1,hw,Int.cast_zero,add_zero,abs_nonpos_iff] at he
    have hy := (mul_eq_zero.mp he).resolve_right (by norm_num [D])
    subst y
    simpa only [Nat.cast_zero] using (TM.mem_fixed
      (IntInterval.mem_rescale (box_sound m 0) D) x rfl)
  · simp only [bindNat_eq]
    exact center_sound m (grid_bounds _).1 (grid_bounds _).2 hx hp

end Series
end Packed
open Packed

noncomputable section
/-- Geometry-independent constants. All interval divisions and roots carry
a checked sign condition. -/
structure K where
  val : ℝ
  i : I
  ok : Bool
  valid : ok = true → i.Mem val

namespace K

def rat (q : ℚ) : K := ⟨q,.rat q,true,fun _ => IntInterval.mem_rat q⟩

def pi : K := ⟨Real.pi,.fromRat CCIntervalNorm.RatInterval.pi,true,
  fun _ => IntInterval.mem_fromRat CCIntervalNorm.RatInterval.mem_pi⟩

def add (a b : K) : K := ⟨a.val+b.val,a.i.add b.i,a.ok && b.ok,by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact IntInterval.mem_add (a.valid ha) (b.valid hb)⟩

def mul (a b : K) : K := ⟨a.val*b.val,a.i.mul b.i,a.ok && b.ok,by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact IntInterval.mem_mul (a.valid ha) (b.valid hb)⟩

instance : Add K := ⟨add⟩
instance : Mul K := ⟨mul⟩

def sqrt (a : K) : K := ⟨Real.sqrt a.val,a.i.sqrt,a.ok && decide (0 ≤ a.i.lo),by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact IntInterval.mem_sqrt (of_decide_eq_true hb) (a.valid ha)⟩

def inv (a : K) : K := ⟨a.val⁻¹,a.i.posInv,a.ok && decide (0 < a.i.lo),by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact IntInterval.mem_posInv (of_decide_eq_true hb) (a.valid ha)⟩

end K

/-- One shared real formula, its differentiability and its polynomial interpretation. -/
structure F where
  val : ℝ → ℝ
  tm : TM
  smooth : ContDiff ℝ 1 val
  valid : ∀ {z}, z ∈ neighborhood → tm.Mem (coord z) (val z)

namespace F

def const (a : K) : F :=
  ⟨fun _ => a.val,{ TM.fixed a.i with ok := a.ok },contDiff_const,
    fun _ h => TM.mem_fixed (a.valid h) _ rfl⟩

def rat (q : ℚ) := const (K.rat q)

def add (a b : F) : F :=
  ⟨fun z => a.val z+b.val z, a.tm.add b.tm, a.smooth.add b.smooth,
    fun h => TM.mem_add (a.valid h) (b.valid h)⟩
def sub (a b : F) : F :=
  ⟨fun z => a.val z-b.val z, a.tm.sub b.tm, a.smooth.sub b.smooth,
    fun h => TM.mem_sub (a.valid h) (b.valid h)⟩
def mul (a b : F) : F :=
  ⟨fun z => a.val z*b.val z, a.tm.mul b.tm, a.smooth.mul b.smooth,
    fun h => TM.mem_mul (coord_bound h) (a.valid h) (b.valid h)⟩
def neg (a : F) : F :=
  ⟨fun z => -a.val z,a.tm.neg,a.smooth.neg,fun h => TM.mem_neg (a.valid h)⟩

instance : Add F := ⟨add⟩
instance : Sub F := ⟨sub⟩
instance : Mul F := ⟨mul⟩
instance : Neg F := ⟨neg⟩

def aux (m : Option ℕ) (a : F) : F where
  val z := Series.seed m (a.val z)
  tm := Series.memo a.tm (Series.model m)
  smooth := by
    cases m with
    | none => exact a.smooth.neg.exp
    | some n => exact (boysF_smooth n).comp a.smooth
  valid h := by rw [Series.memo_eq]; exact Series.model_sound m (coord_bound h) (a.valid h)

def z : F where
  val := id
  tm := (TM.rat (2825/1000)).add ((TM.rat (327/1000)).mul TM.var)
  smooth := contDiff_id
  valid {r} h := by
    have hp := TM.mem_add (TM.mem_rat (2825/1000) (coord r))
      (TM.mem_mul (coord_bound h) (TM.mem_rat (327/1000) (coord r)) (TM.mem_var _))
    convert! hp using 1
    norm_num [coord]
    ring

def total (f : Fin 3 → F) := f 0 + f 1 + f 2
end F

abbrev AO := Fin 7
abbrev Prim := Fin 3
abbrev Shell := Fin 4
abbrev Mat := Matrix AO AO ℝ

namespace Atom
open F

/-- PySCF order 1s, 2s, px, py, pz, H1, H2. -/
def shell : AO → Shell := ![0,1,2,2,2,3,3]
def axis : AO → ℕ := ![0,0,1,2,3,0,0]
def exponent : Shell → Prim → ℚ :=
  ![![301678710/10^7,54951153/10^7,14871927/10^7],
    ![13148331/10^7,3055389/10^7,993707/10^7],
    ![13148331/10^7,3055389/10^7,993707/10^7],
    CCH4.exponent]

def coefficient : Shell → Prim → ℚ :=
  ![CCH4.weight,![-9996722919/10^11,3995128261/10^10,7001154689/10^10],
    ![1559162750/10^10,6076837186/10^10,3919573931/10^10],CCH4.weight]

def prim (s t : Shell) (i j : Prim) : K :=
  let a := exponent s i
  let b := exponent t j
  let u := 4*a*b/(a+b)^2
  let k := K.rat (coefficient s i * coefficient t j) * (K.rat (u^3)).sqrt.sqrt
  let l := if s = 2 then k * (K.rat (4*a)).sqrt else k
  if t = 2 then l * (K.rat (4*b)).sqrt else l

def sumK (f : Prim → K) := f 0 + f 1 + f 2

/-- The p,p diagonal includes the variance 1/(2p). -/
def shellNorm (s : Shell) : K :=
  let a := sumK fun i => sumK fun j =>
    let k := prim s s i j
    if s = 2 then k * K.rat (1/(2*(exponent s i+exponent s j))) else k
  a.sqrt.inv

abbrev Site := ℚ × ℚ
def origin : Site := (0,0)
def h1 : Site := (1,1)
def h2 : Site := (-1,1)
def site (a : AO) : Site := if a = 5 then h1 else if a = 6 then h2 else origin
def y : F := rat (254/100) - rat (46/100)*z
def yy := y*y
def zz := z*z

def distance (r : ℚ) (p q : Site) : F :=
  let a := r*(p.1-q.1)^2
  let b := r*(p.2-q.2)^2
  if a = 0 then if b = 0 then rat 0 else rat b * zz
  else if b = 0 then rat a * yy else rat a * yy + rat b * zz

def center (a b : ℚ) (p q : Site) : Site :=
  ((a*p.1+b*q.1)/(a+b),(a*p.2+b*q.2)/(a+b))

def pos (p : Site) (i : ℕ) : F :=
  if i = 2 then rat p.1*y else if i = 3 then rat p.2*z else rat 0

inductive Shape where
  | s
  | p (i : ℕ)
  | pp (i j : ℕ)

def shape (a b : AO) : Shape :=
  match axis a,axis b with
  | 0,0 => .s
  | 0,j => .p j
  | i,0 => .p i
  | i,j => .pp i j

structure Pair where
  w : ℚ
  mu : ℚ
  arg : F
  loc : Site
  radial : F
  ang : Shape

def pair (a b : AO) (i j : Prim) : Pair :=
  let s := shell a
  let t := shell b
  let α := exponent s i
  let β := exponent t j
  let μ := α*β/(α+β)
  let r := distance μ (site a) (site b)
  let k := prim s t i j * shellNorm s * shellNorm t
  ⟨α+β,μ,r,center α β (site a) (site b),const k * aux none r,shape a b⟩

def overlap (a : Pair) : F :=
  match a.ang with
  | .s => a.radial
  | .p i => a.radial * pos a.loc i
  | .pp i j => if i = j then a.radial * rat (1/(2*a.w)) else rat 0

def kinetic (a : Pair) : F :=
  let n := match a.ang with | .s => 3 | _ => (5:ℚ)
  overlap a * rat a.mu * (rat n - rat 2 * a.arg)

def factor (r : ℚ) := const (K.rat 2 * (K.rat r * K.pi.inv).sqrt)

def delta (i j : ℕ) (f : F) := if i = j then f else rat 0

/-- Obara–Saika vertical steps specialized to s,p. On the left, the mean
of a raised coordinate has constant term P and linear term (Q-P)ρ/p
in the Boys variable t². Same-electron pairs contribute (1-ρt²/p)/(2p),
opposite-electron pairs contribute ρt²/(2pq). A pp pair is always on Be. -/
def angular (P Q : Site) (p q r : ℚ) (a b : Shape) : F :=
  let f := fun m => aux (some m) (distance r P Q)
  let u := fun i => pos P i
  let v := fun i => pos Q i
  let d := fun i => rat (r/p)*(v i-u i)
  let e := fun i => rat (r/q)*(u i-v i)
  let s := rat (1/(2*p))
  let t := rat (1/(2*q))
  let k := rat (r/(2*p*q))
  let L := fun i j => delta i j (s * (f 0-rat (r/p)*f 1)) + d i*d j*f 2
  let R := fun i j => delta i j (t * (f 0-rat (r/q)*f 1)) + e i*e j*f 2
  match a,b with
  | .s,.s => f 0
  | .p i,.s => u i*f 0 + d i*f 1
  | .s,.p i => v i*f 0 + e i*f 1
  | .pp i j,.s => L i j
  | .s,.pp i j => R i j
  | .p i,.p j => u i*v j*f 0 + (u i*e j+d i*v j+delta i j k)*f 1 + d i*e j*f 2
  | .pp i j,.p l =>
    v l*L i j + e l*(delta i j (s*(f 1-rat (r/p)*f 2))+d i*d j*f 3) +
      k*(delta i l (d j)+delta j l (d i))*f 2
  | .p l,.pp i j =>
    u l*R i j + d l*(delta i j (t*(f 1-rat (r/q)*f 2))+e i*e j*f 3) +
      k*(delta i l (e j)+delta j l (e i))*f 2
  | .pp i j,.pp l m =>
    delta i j (delta l m (s*t*(f 0-rat (r/p+r/q)*f 1+rat (r*r/(p*q))*f 2))) +
      delta i l (delta j m (k*k*f 2)) + delta i m (delta j l (k*k*f 2))

def nuclear (a : Pair) : F :=
  let f := fun site => angular a.loc site a.w 0 a.w a.ang .s
  F.neg (a.radial * factor a.w * (rat 4*f origin + f h1 + f h2))

def eri (a b : Pair) : F :=
  let r := a.w*b.w/(a.w+b.w)
  a.radial * b.radial * factor r * angular a.loc b.loc a.w b.w r a.ang b.ang

def canon {α : Type} (a : AO) (f : AO → α) :=
  Series.bindNat a.val fun i => f (Fin.ofNat 7 i)

theorem canon_eq {α : Type} (a : AO) (f : AO → α) : canon a f = f a := by
  rw [canon,Series.bindNat_eq,show Fin.ofNat 7 a.val = a from Fin.ext (Nat.mod_eq_of_lt a.isLt)]

def one (f : Pair → F) (a b : AO) :=
  canon a fun u => canon b fun v =>
    total fun i => total fun j => f (pair u v i j)

def two (a b c d : AO) :=
  canon a fun u => canon b fun v => canon c fun s => canon d fun t =>
    total fun i => total fun j => total fun k => total fun l =>
      eri (pair u v i j) (pair s t k l)

end Atom

def beh2AOOverlap (z : ℝ) : Mat := fun i j => (Atom.one Atom.overlap i j).val z
def beh2AOKinetic (z : ℝ) : Mat := fun i j => (Atom.one Atom.kinetic i j).val z
def beh2AONuclear (z : ℝ) : Mat := fun i j => (Atom.one Atom.nuclear i j).val z
def beh2AOERI (z : ℝ) (a b c d : AO) := (Atom.two a b c d).val z

end

noncomputable section
namespace Sym
open Atom F

/-- 1s, 2s, pz, H1+H2, py, H1-H2, px. -/
def irrep : AO → ℕ := ![0,0,0,0,1,1,2]
def hydrogen (i : AO) := i == 3 || i == 5
def select (i : AO) (f : AO → F) : F :=
  if i = 3 then f 5 + f 6 else if i = 5 then f 5 - f 6
  else f (![0,1,4,5,3,5,2] i)

def sort2 (a b : AO) : AO × AO := (min a b,max a b)
abbrev Quartet := (AO × AO) × (AO × AO)
def sort4 (a b c d : AO) : Quartet :=
  let x := sort2 a b
  let y := sort2 c d
  if 7*x.1.val+x.2.val ≤ 7*y.1.val+y.2.val then (x,y) else (y,x)

def allowed (a b c d : AO) : Bool :=
  ((irrep a ^^^ irrep b) == (irrep c ^^^ irrep d)) &&
    (hydrogen a || hydrogen b || hydrogen c || hydrogen d ||
      (([a,b,c,d].count 2) % 2 == 0))

def core (a b : AO) : F :=
  if irrep a = irrep b then
    select (min a b) fun i => select (max a b) fun j =>
      one kinetic (min i j) (max i j) + one nuclear (min i j) (max i j)
  else rat 0

def quartet (x : Quartet) : F :=
  if allowed x.1.1 x.1.2 x.2.1 x.2.2 then
    select x.1.1 fun a => select x.1.2 fun b =>
      select x.2.1 fun c => select x.2.2 fun d =>
        let r := sort4 a b c d
        two r.1.1 r.1.2 r.2.1 r.2.2
  else rat 0

/-- The diagonal on a normalized atomic orbital is one. The only nonzero
off-diagonal one-center overlap is Be(1s,2s). -/
def cross : K :=
  sumK fun i => sumK fun j => prim 0 1 i j * shellNorm 0 * shellNorm 1

def a := const cross
def b := rat 2 * one overlap 0 5
def c := rat 2 * one overlap 1 5
def d := rat 2 * one overlap 4 5
def e := rat 2 * (rat 1 + one overlap 5 6)
def g := rat 2 * one overlap 3 5
def h := rat 2 * (rat 1 - one overlap 5 6)

def metric {α : Type} (o i a b c d e g h : α) : AO → AO → α :=
  ![![i,a,o,b,o,o,o],![a,i,o,c,o,o,o],![o,o,i,d,o,o,o],![b,c,d,e,o,o,o],
    ![o,o,o,o,i,g,o],![o,o,o,o,g,h,o],![o,o,o,o,o,o,i]]

def overlapF : AO → AO → F := metric (rat 0) (rat 1) a b c d e g h

end Sym

def beh2SAOOverlap (z : ℝ) : Mat := fun i j => (Sym.overlapF i j).val z
def beh2SAOCoreH (z : ℝ) : Mat := fun i j => (Sym.core i j).val z
def beh2SAOERI (z : ℝ) (i j k l : AO) := (Sym.quartet (Sym.sort4 i j k l)).val z

theorem beh2SAOOverlap_smooth : ContDiff ℝ 1 beh2SAOOverlap :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (Sym.overlapF i j).smooth

theorem beh2SAOCoreH_smooth : ContDiff ℝ 1 beh2SAOCoreH :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (Sym.core i j).smooth

theorem beh2SAOERI_smooth : ContDiff ℝ 1 beh2SAOERI :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
    contDiff_pi.mpr fun l => (Sym.quartet (Sym.sort4 i j k l)).smooth

namespace Chol
open CCBeH2Integrals.Sym F

def second : K := K.rat 1 + K.rat (-1) * cross * cross
def numer := c-a*b
def gamma := numer * const second.inv
def fourth := e-b*b-gamma*numer-d*d
def sixth := h-g*g

def pivot : AO → F := ![rat 1,const second,rat 1,fourth,rat 1,sixth,rat 1]

def triangular {α : Type} (o i a b c d g : α) : AO → AO → α :=
  ![![i,a,o,b,o,o,o],![o,i,o,c,o,o,o],![o,o,i,d,o,o,o],![o,o,o,i,o,o,o],
    ![o,o,o,o,i,g,o],![o,o,o,o,o,i,o],![o,o,o,o,o,o,i]]

def unit : AO → AO → F := triangular (rat 0) (rat 1) (-a) (a*gamma-b) (-gamma) (-d) (-g)

def U (z : ℝ) : Mat := fun i j => (unit i j).val z
def scaleCol (z : ℝ) (i : AO) : ℝ := (Real.sqrt ((pivot i).val z))⁻¹

def safe (u : TM) : Bool :=
  let p := (u.sub (TM.rat (3/2))).tighten
  p.ok && decide (p.m+p.e ≤ D)

theorem safe_lower {u : TM} {x y : ℝ} (hx : |x| ≤ 1) (hu : u.Mem x y)
    (hs : safe u = true) : 1/2 ≤ y := by
  obtain ⟨ho,hm⟩ := Bool.and_eq_true_iff.mp hs
  have bound := TM.bound hx (TM.mem_tighten (TM.mem_sub hu (TM.mem_rat (3/2) x))) ho
  have h := bound.trans (show _ ≤ (D:ℝ) by exact_mod_cast of_decide_eq_true hm)
  norm_num [D] at h
  linarith [(abs_le.mp h).1]

def positive := safe fourth.tm && safe sixth.tm && safe (const second).tm

set_option maxHeartbeats 5000000 in
theorem checked : positive = true := by decide +kernel

theorem pivot_lower {z : ℝ} (hz : z ∈ neighborhood) (i : AO) :
    1/2 ≤ (pivot i).val z := by
  have h := checked
  simp only [positive,Bool.and_eq_true_iff] at h
  have hl (f : F) (hs : safe f.tm = true) := safe_lower (coord_bound hz) (f.valid hz) hs
  have h1 : 1/2 ≤ (rat 1).val z := by norm_num [rat,const,K.rat]
  fin_cases i
  · exact h1
  · exact hl (const second) h.2
  · exact h1
  · exact hl fourth h.1.1
  · exact h1
  · exact hl sixth h.1.2
  · exact h1

theorem pivot_pos {z : ℝ} (hz : z ∈ neighborhood) (i : AO) : 0 < (pivot i).val z :=
  lt_of_lt_of_le (by norm_num) (pivot_lower hz i)

open Matrix

private theorem reduce (a b c d e g h w : ℝ) (hw : w*(1-a*a) = c-a*b) :
    let V : Mat := Matrix.of (triangular 0 1 (-a) (a*w-b) (-w) (-d) (-g))
    let S : Mat := Matrix.of (metric 0 1 a b c d e g h)
    Vᵀ * S * V =
      diagonal ![1,1-a*a,1,e-b*b-w*(c-a*b)-d*d,1,h-g*g,1] := by
  intro V S
  let R : Mat := Matrix.of ![![1,a,0,b,0,0,0],![0,1-a*a,0,c-a*b,0,0,0],
    ![0,0,1,d,0,0,0],![0,0,0,e-b*b-w*(c-a*b)-d*d,0,0,0],
    ![0,0,0,0,1,g,0],![0,0,0,0,0,h-g*g,0],![0,0,0,0,0,0,1]]
  have hr : Vᵀ * S = R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [AO,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [V, S, R, metric, triangular] <;>
      first | ring1 | linear_combination -hw
  rw [hr]
  ext i j
  rw [Matrix.mul_apply]
  simp only [AO,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  fin_cases i <;> fin_cases j <;> simp [V, R, triangular]
  linear_combination -hw

theorem unit_metric {z : ℝ} (hz : z ∈ neighborhood) :
    (U z)ᵀ * beh2SAOOverlap z * U z = diagonal (fun i => (pivot i).val z) := by
  have h0 : (rat 0).val z = 0 := by simp [rat,const,K.rat]
  have h1 : (rat 1).val z = 1 := by simp [rat,const,K.rat]
  have he : second.val = 1-a.val z*a.val z := by
    change ((1:ℚ):ℝ) + ((-1:ℚ):ℝ)*cross.val*cross.val = 1-cross.val*cross.val
    push_cast
    ring
  have hp : 0 < second.val := pivot_pos hz 1
  have hw : gamma.val z * (1-a.val z*a.val z) = c.val z-a.val z*b.val z := by
    rw [← he]
    exact inv_mul_cancel_right₀ hp.ne' (numer.val z)
  have hU : U z = Matrix.of (triangular 0 1 (-a.val z) (a.val z*gamma.val z-b.val z)
      (-gamma.val z) (-d.val z) (-g.val z)) := by
    rw [← h0,← h1]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hS : beh2SAOOverlap z =
      Matrix.of (metric 0 1 (a.val z) (b.val z) (c.val z) (d.val z) (e.val z) (g.val z) (h.val z)) := by
    rw [← h0,← h1]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hU,hS,reduce _ _ _ _ _ _ _ _ hw]
  congr 1
  rw [← he,← h1]
  funext i
  fin_cases i <;> rfl

end Chol

def beh2CholeskyInvT (z : ℝ) : Mat := Chol.U z * Matrix.diagonal (Chol.scaleCol z)

open Chol Matrix

theorem beh2Cholesky_pivots {z : ℝ} (hz : z ∈ beh2Tube) (i : AO) :
    0 < (Chol.pivot i).val z := pivot_pos (tube_subset hz) i

theorem beh2CholeskyInvT_smooth : ContDiffOn ℝ 1 beh2CholeskyInvT neighborhood := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [beh2CholeskyInvT,Matrix.mul_diagonal]
  exact (unit i j).smooth.contDiffOn.mul
    (((pivot j).smooth.contDiffOn.sqrt (fun _ h => (pivot_pos h j).ne')).inv
      (fun _ h => (Real.sqrt_pos.mpr (pivot_pos h j)).ne'))

theorem beh2CholeskyInvT_metric {z : ℝ} (hz : z ∈ neighborhood) :
    (beh2CholeskyInvT z)ᵀ * beh2SAOOverlap z * beh2CholeskyInvT z = 1 := by
  rw [beh2CholeskyInvT, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (U z)ᵀ, Matrix.mul_assoc _ ((U z)ᵀ * beh2SAOOverlap z), unit_metric hz,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq,one_apply_eq,scaleCol,mul_comm,← mul_assoc,← sq,inv_pow,
      Real.sq_sqrt (pivot_pos hz i).le,inv_mul_cancel₀ (pivot_pos hz i).ne']
  · simp [h]


namespace Packed.TM

def eps : ℤ := D/10000000

def rad (p : TM) := p.tighten.m + p.e

theorem rad_bound {p : TM} {x y : ℝ} (hx : |x| ≤ 1) (hp : p.Mem x y)
    (h : p.tighten.ok = true) : |y*D| ≤ (p.rad:ℝ) := by
  simpa only [rad,Int.cast_add, tighten] using bound hx (mem_tighten hp) h

def invRoot (p : TM) (l : List ℤ) : TM :=
  let q := row l
  let r := (rat 1).sub ((p.mul q).mul q)
  { q with e := 4*r.rad, ok := Chol.safe q && r.tighten.ok }

theorem invRoot_sound {x y : ℝ} {p : TM} {l : List ℤ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) (hy : 1/2 ≤ y) :
    (p.invRoot l).Mem x (Real.sqrt y)⁻¹ := by
  intro h
  let q := row l
  let r := (rat 1).sub ((p.mul q).mul q)
  let u := value x l / D
  have hq : q.Mem x u := mem_row x l
  have h' : Chol.safe q = true ∧ r.tighten.ok = true := Bool.and_eq_true_iff.mp h
  have hu : 1/2 ≤ u := Chol.safe_lower hx hq h'.1
  have hr := rad_bound hx (mem_sub (mem_rat 1 x) (mem_mul hx (mem_mul hx hp hq) hq)) h'.2
  rw [Rat.cast_one] at hr
  have hy' : 0 < y := by linarith
  have hi : y * (Real.sqrt y)⁻¹ * (Real.sqrt y)⁻¹ = 1 := by
    rw [mul_assoc,← sq, inv_pow,Real.sq_sqrt hy'.le,mul_inv_cancel₀ hy'.ne']
  have hv : (1:ℝ)/4 ≤ y*((Real.sqrt y)⁻¹+u) := by
    have hh : 1/2 ≤ (Real.sqrt y)⁻¹+u := hu.trans (le_add_of_nonneg_left (by positivity))
    exact (show (1:ℝ)/4 = 1/2*(1/2) by norm_num).trans_le
      (mul_le_mul hy hh (by norm_num) hy'.le)
  have hv' := mul_le_mul_of_nonneg_right hv (abs_nonneg (((Real.sqrt y)⁻¹-u)*D))
  rw [← abs_of_pos (show 0 < y*((Real.sqrt y)⁻¹+u) by linarith),← abs_mul,
    show y*((Real.sqrt y)⁻¹+u)*(((Real.sqrt y)⁻¹-u)*D) =
        (1-y*u*u)*D by linear_combination (D:ℝ) * hi] at hv'
  have hd : u*D = value x l := div_mul_cancel₀ _ (by norm_num [D])
  refine ⟨_,rep_row x l,?_⟩
  change |(Real.sqrt y)⁻¹ * D - value x l| ≤ ((4*r.rad:ℤ):ℝ)
  rw [← hd,← sub_mul,Int.cast_mul,Int.cast_ofNat]
  change |(1-y*u*u)*D| ≤ (r.rad:ℝ) at hr
  linarith only [hr,hv']

end Packed.TM

/-- Low-to-high monomial coefficients with denominator 2^72. The quotient
by T₈ witnesses the discarded oscillation on the whole coordinate interval. -/
structure PolyEnv where
  coeff : List ℤ
  quotient : List ℤ

namespace PolyEnv

def eval (p : PolyEnv) (z : ℝ) := TM.value (coord z) p.coeff / (D:ℝ)

def t8 : List ℤ := [D,0,-32*D,0,160*D,0,-256*D,0,128*D]

def residual (p : PolyEnv) (u : TM) :=
  (u.sub (TM.row p.coeff)).sub ((TM.row p.quotient).mul (TM.row t8))

def check (p : PolyEnv) (u : TM) : Bool :=
  let r := p.residual u
  r.tighten.ok && decide (p.coeff.length ≤ 8 ∧ r.rad + TM.mass p.quotient ≤ TM.eps)

theorem t8_le {x : ℝ} (hx : |x| ≤ 1) : |TM.value x t8 / (D:ℝ)| ≤ 1 := by
  have step {u : ℝ} (h : |u| ≤ 1) : |2*u^2-1| ≤ 1 := by
    rw [abs_le] at h ⊢
    constructor <;> nlinarith [h.1,h.2]
  convert! step (step (step hx)) using 2
  norm_num [TM.value,t8,D]
  ring

theorem sound {p : PolyEnv} {u : TM} {z y : ℝ} (hz : z ∈ neighborhood)
    (hu : u.Mem (coord z) y) (hc : p.check u = true) :
    p.coeff.length ≤ 8 ∧ |y-p.eval z| ≤ 1/10000000 := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  refine ⟨hc.2.1,?_⟩
  have hx := coord_bound hz
  have h := TM.rad_bound hx (TM.mem_sub (TM.mem_sub hu (TM.mem_row _ p.coeff))
    (TM.mem_mul hx (TM.mem_row _ p.quotient) (TM.mem_row _ t8))) hc.1
  have hg := (TM.rep_row (coord z) p.quotient).bound hx
  have hh := (mul_le_of_le_one_right (abs_nonneg _) (t8_le hx)).trans hg
  rw [← abs_mul] at hh
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [sub_mul,mul_right_comm (_ / (D:ℝ)), div_mul_cancel₀ _ hd.ne'] at h
  let q := TM.value (coord z) p.quotient * (TM.value (coord z) t8 / (D:ℝ))
  have he := (abs_add_le ((y-p.eval z)*D-q) q).trans (add_le_add h hh)
  rw [sub_add_cancel, abs_mul,abs_of_pos hd] at he
  apply le_of_mul_le_mul_right _ hd
  refine he.trans ?_
  have hh' : ((p.residual u).rad:ℝ)+TM.mass p.quotient ≤ TM.eps := by exact_mod_cast hc.2.2
  exact hh'.trans (by norm_num [TM.eps,D])

end PolyEnv

namespace Bank

def readRow (code : ℕ) := (List.range 8).map fun i =>
  (((code >>> (80*i)) % 2^80 : ℕ) : ℤ) - 2^79

def unpack (p q : ℕ) : PolyEnv := ⟨readRow p,readRow q⟩
def zeroEnv : PolyEnv := ⟨[],[]⟩

-- BEGIN MODEL DATA
def overlapEnv : AO → AO → PolyEnv := ![
  ![
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ffffffffffffffffce 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080426fb930a28210c4ce 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  zeroEnv,
  unpack 0x7ffffffed0514a86d9a67ffffffe494fb7b45a6a8000005280942ad0a02f7ffffda3761af1b841268000046457068ac40255800072ffc9a6788e8df57ffacfe74436d5ade3618012b6f08ee30a5bd7e8 0x80000000000000001a2e800000000000000056c27fffffffffffffce7097800000000000015276cc80000000000010892ff17ffffffffffef729445d800000000000da33d77b800000000050c40c4162,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080426fb930a28210c4ce 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ffffffffffffffffd2 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  zeroEnv,
  unpack 0x8000000013f53a37fec7800000066729ec21df017fffffc9705d496f896a7ffffdad18003604b6e38000342424195b0f3b6b7fffb8066dbbf285afa77fe8f874a29d7ef7bbcf80b22db9bcb0e4882604 0x800000000000000015197fffffffffffffffe07b8000000000000000fe187fffffffffffffeadbdf7ffffffffffffdd40d8b80000000000024e0b7098000000000009889e6cf7fffffffffe79c2f17cc,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ffffffffffffffff68 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x80000000e7a03c46b4c6800000122a39fff73add7ffffeee2a845d8c7e3c80000083359d0a0b3fbf80006d8688a8a39d52e67ffcbc00283066c0a9337ff3c09b42035fe01d4c80caed61dc4d8c6d82d2 0x7fffffffffffffff5bc48000000000000005dac7800000000000000ebec47ffffffffffffeee19c97ffffffffffff9792b9e8000000000007c0fdb7b80000000000256422d507fffffffffa02e9ad474,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  unpack 0x7ffffffed0514a86d9a67ffffffe494fb7b45a6a8000005280942ad0a02f7ffffda3761af1b841268000046457068ac40255800072ffc9a6788e8df57ffacfe74436d5ade3618012b6f08ee30a5bd7e8 0x80000000000000001a2e800000000000000056c27fffffffffffffce7097800000000000015276cc80000000000010892ff17ffffffffffef729445d800000000000da33d77b800000000050c40c4162,
  unpack 0x8000000013f53a37fec7800000066729ec21df017fffffc9705d496f896a7ffffdad18003604b6e38000342424195b0f3b6b7fffb8066dbbf285afa77fe8f874a29d7ef7bbcf80b22db9bcb0e4882604 0x800000000000000015197fffffffffffffffe07b8000000000000000fe187fffffffffffffeadbdf7ffffffffffffdd40d8b80000000000024e0b7098000000000009889e6cf7fffffffffe79c2f17cc,
  unpack 0x80000000e7a03c46b4c6800000122a39fff73add7ffffeee2a845d8c7e3c80000083359d0a0b3fbf80006d8688a8a39d52e67ffcbc00283066c0a9337ff3c09b42035fe01d4c80caed61dc4d8c6d82d2 0x7fffffffffffffff5bc48000000000000005dac7800000000000000ebec47ffffffffffffeee19c97ffffffffffff9792b9e8000000000007c0fdb7b80000000000256422d507fffffffffa02e9ad474,
  unpack 0x8000000131d430cce31c7ffffff743f9800d91c67fffff41c0961e8ca0c77ffffac5dc533b6c07ac800009174fb54e2a18d08002fc4055ba2f5c98a88024ba4950d48237282382aa9bcbf56dc6e0d811 0x8000000000000008ed5080000000000000366114800000000000001d82b77ffffffffffff64f2cd27fffffffffffa4f68dae7ffffffffffebc0fb2e680000000000743943409800000000082cd29b32d,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ffffffffffffffff68 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x7ffffffe74461a21786a800000086e526d1ebeed8000007c4bfb5fad26f57ffff78303f0300e66b1800018e3579122ed47f38002490ab668a20bd7f57fe58097b8c4af48508f80591bc15aa1c1df6b2e 0x7fffffffffffffff82337fffffffffffffff1e54800000000000001578407ffffffffffffffc73547fffffffffffff0e06687fffffffffffb6567fec8000000000033fceac66800000000018def5879b,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x7ffffffe74461a21786a800000086e526d1ebeed8000007c4bfb5fad26f57ffff78303f0300e66b1800018e3579122ed47f38002490ab668a20bd7f57fe58097b8c4af48508f80591bc15aa1c1df6b2e 0x7fffffffffffffff82337fffffffffffffff1e54800000000000001578407ffffffffffffffc73547fffffffffffff0e06687fffffffffffb6567fec8000000000033fceac66800000000018def5879b,
  unpack 0x7ffffffece2bcf331ce480000008bc067ff26e3a800000be3f69e1735f398000053a23acc493f8547ffff6e8b04ab1d5e7307ffd03bfaa45d0a367587fdb45b6af2b7dc8d7dd815564340a92391f272b 0x7ffffffffffffff712b07fffffffffffffc99eec7fffffffffffffe27d4980000000000009b0d32e8000000000005b09725280000000000143f04d1a7ffffffffff8bc6bcbf77fffffffff7d32d64cd3,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ffffffffffffffff68 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000]]

def coreEnv : AO → AO → PolyEnv := ![
  ![
  unpack 0x80000000cde60c860a817ffffffffd7b9230cceb7fffffb98dfa2efe1a2d8000035e2482a417d6f47fffee2988e499fc6ab37fffa2f1c582902bb499800cd9c23b22eac372ee777c12bc7eb861531ca6 0x8000000000000000d5287ffffffffffffffc96f37fffffffffffffe84e1b8000000000000232bbb67fffffffffffed52c5488000000000002e06d8c3800000000003bfc9adf47fffffffffc44b3b5731,
  unpack 0x80000000356332ce23f2800000000042efea68b57fffffedb3354f944ac7800000dfcb8cd3e40be67ffffb5ed01e7d588b6e7fffe7d9df5bce5ee960800355bfa95b2f6250fc7de646c4540777132b0c 0x800000000000000043987fffffffffffffff31e97ffffffffffffff7d6b7800000000000009cb6817ffffffffffffb2007d38000000000000aff6728800000000000ff8aa0d97ffffffffff06f85a4b9,
  unpack 0x800000004bbcbe1b345f7fffffff046b643c69577ffffff6e896dd70840480000096eb998f04f1707ffffc2fa8cad6af62e480000363ea4dbca56a348000a99c42e126b08edf7ffa50ec8aed35ea7265 0x8000000000000000a2df7ffffffffffffffca2147ffffffffffffffecd6680000000000000e433ab7ffffffffffff69060528000000000002d39a68980000000000080c501e27fffffffffeedd518bd7,
  unpack 0x80000009b4cc3a6b79c480000014c0daf10d5eb97ffffd27b06505ac62e18000143e221a55a924317fffded40bcd8f74f9bf7ffc0da6165a25504321802bb89bc6304d691afa7f6574571a8b080d15fa 0x7ffffffffffffffbb0a67fffffffffffffc5378580000000000003219a617ffffffffffff9d5c8457fffffffffff14736e738000000000093ca7600d800000000008359b21f07ffffffffd00035d71ac,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  unpack 0x80000000356332ce23f2800000000042efea68b57fffffedb3354f944ac7800000dfcb8cd3e40be67ffffb5ed01e7d588b6e7fffe7d9df5bce5ee960800355bfa95b2f6250fc7de646c4540777132b0c 0x800000000000000043987fffffffffffffff31e97ffffffffffffff7d6b7800000000000009cb6817ffffffffffffb2007d38000000000000aff6728800000000000ff8aa0d97ffffffffff06f85a4b9,
  unpack 0x8000000060ebe33eef087ffffffb7a65beced2578000000109fe10a51dfe800001f8f687cdf892247fffeaa9f7929e606d1b80000012c35863d16584800abb5243dd43154d607d44896c1f9e68bcc67e 0x7fffffffffffffffcb2f8000000000000000e4c18000000000000008efca7fffffffffffff54347e80000000000002e7aa0f800000000000263473cf7ffffffffffda30130868000000000054e3fbe01,
  unpack 0x800000009bebbfd600437ffffff303a07ea455898000003b04c6c35c7ba6800002260ebfdd3ce1617fffdc2ff509ca3c730d800095b0823c42b385768003fbfc98b619c1993e7fc9e42760ba6f799177 0x80000000000000002c178000000000000001c4f77ffffffffffffff683617ffffffffffffefa27fc8000000000000c14413e8000000000002737dc457ffffffffff91b3e2f6780000000002af64eb718,
  unpack 0x80000002374ead013e717fffffe4505cedb1cd8e8000001d052a2f91161480000e5d382967517c0c7fff54bf9d75449107af7fff8e789f94a0472a2d804a2134e4488ebd53677e1100d7cfdbaa913535 0x7fffffffffffffff91c180000000000000094114800000000000002bacf27ffffffffffffc85bf3a80000000000001572f418000000000014c489ef57ffffffffff6d544f69f7fffffffffebf827f297,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  unpack 0x800000004bbcbe1b345f7fffffff046b643c69577ffffff6e896dd70840480000096eb998f04f1707ffffc2fa8cad6af62e480000363ea4dbca56a348000a99c42e126b08edf7ffa50ec8aed35ea7265 0x8000000000000000a2df7ffffffffffffffca2147ffffffffffffffecd6680000000000000e433ab7ffffffffffff69060528000000000002d39a68980000000000080c501e27fffffffffeedd518bd7,
  unpack 0x800000009bebbfd600437ffffff303a07ea455898000003b04c6c35c7ba6800002260ebfdd3ce1617fffdc2ff509ca3c730d800095b0823c42b385768003fbfc98b619c1993e7fc9e42760ba6f799177 0x80000000000000002c178000000000000001c4f77ffffffffffffff683617ffffffffffffefa27fc8000000000000c14413e8000000000002737dc457ffffffffff91b3e2f6780000000002af64eb718,
  unpack 0x80000000349f9d28b0537fffffe65e3e602f5b9e800000a2c2393f06a5d98000027e4fb98165ac447fffc6696ce178296a2d8000d2b5dea9f022543d800b36bfd88887a90a0c7da66f48c7524dcb8c44 0x80000000000000026cc28000000000000000481b7fffffffffffff8941557fffffffffffffa48aa980000000000030a4f7e47fffffffffff51de31137ffffffffff0ed9b67938000000000a3afe7c7d7,
  unpack 0x80000000afd656d5e3d27fffffb1ff393c4e4f3d800002e85d5ba4b3b573800006126cac835e09d87ffeab252ded3da887e180082d0ff40ebbbbdd4f80289cbaca183531a6637debee9a75dc24bd9f32 0x7ffffffffffffff9dfbc7ffffffffffffff23d5b800000000000018dcb897ffffffffffffadfe3847ffffffffffff85aec558000000000013fd1136b7fffffffffe59319a84b800000000103b57706fc,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  unpack 0x80000009b4cc3a6b79c480000014c0daf10d5eb97ffffd27b06505ac62e18000143e221a55a924317fffded40bcd8f74f9bf7ffc0da6165a25504321802bb89bc6304d691afa7f6574571a8b080d15fa 0x7ffffffffffffffbb0a67fffffffffffffc5378580000000000003219a617ffffffffffff9d5c8457fffffffffff14736e738000000000093ca7600d800000000008359b21f07ffffffffd00035d71ac,
  unpack 0x80000002374ead013e717fffffe4505cedb1cd8e8000001d052a2f91161480000e5d382967517c0c7fff54bf9d75449107af7fff8e789f94a0472a2d804a2134e4488ebd53677e1100d7cfdbaa913535 0x7fffffffffffffff91c180000000000000094114800000000000002bacf27ffffffffffffc85bf3a80000000000001572f418000000000014c489ef57ffffffffff6d544f69f7fffffffffebf827f297,
  unpack 0x80000000afd656d5e3d27fffffb1ff393c4e4f3d800002e85d5ba4b3b573800006126cac835e09d87ffeab252ded3da887e180082d0ff40ebbbbdd4f80289cbaca183531a6637debee9a75dc24bd9f32 0x7ffffffffffffff9dfbc7ffffffffffffff23d5b800000000000018dcb897ffffffffffffadfe3847ffffffffffff85aec558000000000013fd1136b7fffffffffe59319a84b800000000103b57706fc,
  unpack 0x80000000bf256e85289c7ffffff1a2c4a726d73680000027a6f1a25fd494800013c5705167be42387fff4828bb5e44b0614f7ff5fdd0a8125f041ee47fca4e48348a9c4894ab79e520822571ad866299 0x80000000000000c22d167ffffffffffffedcf0287fffffffffffdd9b27e87fffffffffff2eeb1c847ffffffffffeb6c230838000000000161322b8f8800000000094e383c7cd8000000000217648da1d,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x800000003a5ee62a14b18000000b81aa59e204f67fffff7f99b677f89143800002224d769dc74be18000063024b5614be8b67fff28797f47b7a0852a800c7b3e8ff9726aaeec7dc3d485076164b49af9 0x7fffffffffffffff6bd4800000000000000354197ffffffffffffff39721800000000000018f93557fffffffffffecd1913c7ffffffffffff919eb5e80000000000937eaed777fffffffffa40f3d28a9,
  unpack 0x80000005d3313a9b5eac7ffffff7c3ac157f30e47ffffdbaa46a363f00f380001a2769572f688b197fffdb6fce5f46e44ff07ff8da1392a6fe93e8458045891e192888252db37f29fbc807653faaafff 0x8000000000000002132d7fffffffffffffdce545800000000000003ef0f2800000000000063b4ab27fffffffffffbba6ae95800000000001791ea40580000000000384dfbbff7fffffffff03f40fb6e5,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x80000005d3313a9b5eac7ffffff7c3ac157f30e47ffffdbaa46a363f00f380001a2769572f688b197fffdb6fce5f46e44ff07ff8da1392a6fe93e8458045891e192888252db37f29fbc807653faaafff 0x8000000000000002132d7fffffffffffffdce545800000000000003ef0f2800000000000063b4ab27fffffffffffbba6ae95800000000001791ea40580000000000384dfbbff7fffffffff03f40fb6e5,
  unpack 0x800000097a0ac4dfa42a800000136e968060eacd7ffffdeefc8016a820d67ffffde7721edbbb04387fffa63500e02ebdfbdd80029959fc32b4364aa5806b51dd6db2af929e667d7771c281dfc3133cea 0x7fffffffffffff51e91880000000000001444f3d8000000000002350cc92800000000000cb37b39480000000000007d989997fffffffffe8d86720237fffffffff6f5ac9b42a7ffffffffee34b9fa398,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x800000004b3da85c9a777ffffffd7a0936f65b377ffffff9e2b0ead09e678000017f82af6ad1a2977ffff062ff3b5a7bfc79800003f98c21a5b9c11b8008a9137a52390663fe7dcada2dd6b0331ec3fd 0x80000000000000000ce27fffffffffffffff83a5800000000000000316d87ffffffffffffffcb9217ffffffffffffe8c6d918000000000001a6e540f7fffffffffff49b945da7ffffffffffb7dab0e7a]]

def inverseEnv : AO → AO → PolyEnv := ![
  ![
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081000000000000000000 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000007fbb34e4a2e5c62293a2 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  zeroEnv,
  unpack 0x7ffffff9b74ba36039f1800000117a72a7cacb3580000041898ed12e44b27ffffc0740358199d95e8000171d0a751434815a7fffe436c4e67436138a7ffca7ff4f5a059f40d28017c5de455d4b8bc99a 0x7ffffffffffffe695781800000000000035a4bc58000000000000e52cb567fffffffffff3116ae4e80000000000451ab396e7ffffffffff603ff92637fffffffffd765a03b8e800000000236027ecd7d,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081091505c5fff355d91d 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  zeroEnv,
  unpack 0x80000011aae7ce5fec30800000a87c0ddeb2e7d57ffff9079ef017cecc6e80001ed9a52b6ebb6d847fffe5122e8fda4689337ffc91f4ab515a2f9d3180237e1807c147b1de927f6a4f1b62b577359f35 0x80000000000005b9bb8f80000000000022703c6d7ffffffffffe7fc4073c800000000007c2a43a267ffffffffff06011eb5b7fffffffffa178c5e87180000000044ebf8207ff7fffffffead16d890d78,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081000000000000000000 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x8000002ee562749e850b7ffffff8f16ec5d7697c7ffffa92b3d936b2bf47800028bbc17d58b7511d7fff5b787dea006642a47fffb20958669657ceea801c2c3fe951497f62c57f5c8b2c0de20727d4d4 0x8000000000000c2333147ffffffffffffaa413a67ffffffffffeff54a2c18000000000086223857f7fffffffffde8a0c295f800000000011b34a95d38000000003097aa35d8d7fffffffe7d4c255a063,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x7fffffe88d01ff43acb37fffff9bdc4282e7518f800005ab21a78b8e59817fffe45131d1fb0e7e1f800024c9a7e9acf0c70280024f028b423f9ecf177fe8e78aec48019072f880ce34be831166d55781 0x7ffffffffffff8e9086a7fffffffffffed8a27f78000000000012eac7c697ffffffffff8ed6c740b80000000001328e4451b800000000032b6bd45137ffffffffc92def19beb80000000135f87f85364,
  zeroEnv,
  zeroEnv,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081000000000000000000 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
  unpack 0x7ffffffddb51b83109d680000009144119aba3587fffffe7a67fb7fb2ea97fffffc8108345b7fa2180001fd7a5e029217fb07ffd92e0f79a6a7befb18015ae7f5764848ca25c7faf12952dacdb221c8c 0x800000000000000300397fffffffffffffe5ff56800000000000008d58007ffffffffffffe2bdd647ffffffffffffaeb48dc800000000001026fac547ffffffffff20ff1595c80000000009301a21dca,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x80000004c5f3e782d52180000013b383703d2000800000f902b67b08b417800009e49e6ba5c93e1880001e55ab1337dcda3580030b326d1cdc0f131c8006d8d6f675cb22429280e87f2a94f6458e15d6 0x8000000000000003505380000000000000348aad80000000000000d534f08000000000000dea6c9b8000000000007b6c961e8000000000032d43604b80000000002acfa23c86800000000093f83d1ddc,
  zeroEnv],
  ![
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  zeroEnv,
  unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081000000000000000000 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000]]

def rootHints : AO → List ℤ := ![
  [4722366482869645213696],
  [4889902014085801040157],
  [4722366482869645213696],
  [3803829919731501869797, -426037453972714680605, 42586072728065910698, 2650955111754469053, -1991357218606911926, 407851807930557802, -33604034562965498, -5622942198370851, 2665920315533006, -502456895828203, 35607032592663, 9214169409154, -3808896610640, 680437074543, -39643251835, -15225047849, 5660091720, -957012321],
  [4722366482869645213696],
  [4288807925913429423026, 126305411569117593368, 56147039151945856999, 2185835411350347667, 712970073819204307, 70119605266348295, 5384882895350317, 1296810857518132, 77891499011700, 23007760167074, 1687252776598, 261509108478, 29002277024, 1732912361, 440751783, 27797839, 8739549, 740261],
  [4722366482869645213696]]
-- END MODEL DATA

def orthogonalizer (i j : AO) : TM :=
  (Chol.unit i j).tm.mul ((Chol.pivot j).tm.invRoot (rootHints j))

def oneCheck (i j : AO) := (coreEnv i j).check (Sym.core i j).tm
def basisCheck (i j : AO) := (overlapEnv i j).check (Sym.overlapF i j).tm &&
    (inverseEnv i j).check (orthogonalizer i j)

set_option maxHeartbeats 5000000 in
theorem basis_ok : ∀ i j, basisCheck i j = true := by decide +kernel

set_option maxHeartbeats 120000000 in
theorem upper_core_ok : ∀ i j, i ≤ j → oneCheck i j = true := by decide +kernel

theorem one_ok (i j : AO) : oneCheck i j = true := by
  rcases le_total i j with h|h
  · exact upper_core_ok i j h
  have henv : coreEnv i j = coreEnv j i := by fin_cases i <;> fin_cases j <;> rfl
  have hc : Sym.core i j = Sym.core j i := by
    rw [Sym.core, Sym.core, min_comm i j, max_comm i j]
    split <;> rename_i hij
    · rw [ite_eq_left hij.symm]
    · rw [ite_eq_right (Ne.symm hij)]
  rw [oneCheck,henv,hc]
  exact upper_core_ok j i h

theorem overlap_sound {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    (overlapEnv i j).coeff.length ≤ 8 ∧
    |beh2SAOOverlap z i j - (overlapEnv i j).eval z| ≤ 1/10000000 :=
  PolyEnv.sound hz ((Sym.overlapF i j).valid hz)
    (Bool.and_eq_true_iff.mp (basis_ok i j)).1

theorem core_sound {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    (coreEnv i j).coeff.length ≤ 8 ∧
    |beh2SAOCoreH z i j - (coreEnv i j).eval z| ≤ 1/10000000 :=
  PolyEnv.sound hz ((Sym.core i j).valid hz) (one_ok i j)

theorem inverse_sound {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    (inverseEnv i j).coeff.length ≤ 8 ∧
    |beh2CholeskyInvT z i j - (inverseEnv i j).eval z| ≤ 1/10000000 := by
  rw [beh2CholeskyInvT,Matrix.mul_diagonal]
  exact PolyEnv.sound hz (TM.mem_mul (coord_bound hz) ((Chol.unit i j).valid hz)
    (TM.invRoot_sound (l := rootHints j) (coord_bound hz)
      ((Chol.pivot j).valid hz) (Chol.pivot_lower hz j)))
    (Bool.and_eq_true_iff.mp (basis_ok i j)).2

end Bank

end
end W4_CoupledCluster.CCBeH2Integrals
