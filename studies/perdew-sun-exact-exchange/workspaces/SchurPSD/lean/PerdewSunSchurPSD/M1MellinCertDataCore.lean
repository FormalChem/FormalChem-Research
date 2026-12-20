import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace PerdewSunSchurPSD.MellinInterval

def Q : ℕ := 2^160

structure NBox where
  lo : ℕ
  hi : ℕ

structure SBox where
  p : NBox
  n : NBox

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def point (n : ℕ) : NBox := ⟨n, n⟩
def whole (n : ℕ) : NBox := point (n * Q)
def rat (a b : ℕ) : NBox := ⟨a * Q / b, ceilDiv (a * Q) b⟩
def NBox.add (a b : NBox) : NBox := ⟨a.lo + b.lo, a.hi + b.hi⟩
def NBox.sub (a b : NBox) : NBox := ⟨a.lo - b.hi, a.hi - b.lo⟩
def NBox.mul (a b : NBox) : NBox := ⟨a.lo * b.lo / Q, ceilDiv (a.hi * b.hi) Q⟩
def NBox.div (a b : NBox) : NBox := ⟨a.lo * Q / b.hi, ceilDiv (a.hi * Q) b.lo⟩
def NBox.scale (a : NBox) (k : ℕ) : NBox := ⟨k * a.lo, k * a.hi⟩
def NBox.divNat (a : NBox) (k : ℕ) : NBox := ⟨a.lo / k, ceilDiv a.hi k⟩
def NBox.pow (a : NBox) : ℕ → NBox
  | 0 => whole 1
  | n+1 => (a.pow n).mul a

/-- Newton iteration is only a hint. Both square inequalities are checked. -/
def floorRoot (n : ℕ) : ℕ :=
  let s := Nat.rec (1 <<< ((n.log2+2)/2)) (fun _ x => (x+n/x)/2) 9
  if s*s ≤ n ∧ n < (s+1)*(s+1) then s else Nat.sqrt n

def ceilRoot (n : ℕ) : ℕ :=
  let s := floorRoot n
  if s*s = n then s else s+1

def NBox.sqrt (a : NBox) : NBox := ⟨floorRoot (a.lo*Q), ceilRoot (a.hi*Q)⟩
def NBox.signed (a : NBox) : SBox := ⟨a, point 0⟩
def SBox.norm (a : SBox) : SBox := ⟨a.p.sub a.n, a.n.sub a.p⟩
def SBox.neg (a : SBox) : SBox := ⟨a.n, a.p⟩
def SBox.add (a b : SBox) : SBox := ⟨a.p.add b.p, a.n.add b.n⟩
def SBox.sub (a b : SBox) : SBox := a.add b.neg
def SBox.mulN (a : SBox) (b : NBox) : SBox := ⟨a.p.mul b, a.n.mul b⟩
def SBox.mul (a b : SBox) : SBox :=
  (a.mulN b.norm.p).sub (a.mulN b.norm.n)
def SBox.div (a : SBox) (b : NBox) : SBox := ⟨a.p.div b, a.n.div b⟩
def SBox.pow (a : SBox) : ℕ → SBox
  | 0 => (whole 1).signed
  | n+1 => ((a.pow n).mul a).norm

noncomputable def R (k : ℕ) : ℝ := k / (Q : ℝ)
def NHas (a : NBox) (x : ℝ) : Prop := R a.lo ≤ x ∧ x ≤ R a.hi
def SHas (a : SBox) (x : ℝ) : Prop := R a.p.lo - R a.n.hi ≤ x ∧ x ≤ R a.p.hi - R a.n.lo

theorem Qpos : 0 < Q := by decide
theorem QRpos : (0 : ℝ) < Q := by exact_mod_cast Qpos
theorem R_nonneg (n : ℕ) : 0 ≤ R n := div_nonneg (Nat.cast_nonneg _) QRpos.le
theorem R_pos {n : ℕ} (h : 0 < n) : 0 < R n := div_pos (by exact_mod_cast h) QRpos
theorem R_le {n m : ℕ} (h : n ≤ m) : R n ≤ R m :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) QRpos.le
@[simp] theorem R_zero : R 0 = 0 := by simp [R]
@[simp] theorem R_add (n m : ℕ) : R (n+m) = R n + R m := by simp [R, add_div]
theorem R_sub (n m : ℕ) : R (n-m) = max (R n - R m) 0 := by
  rcases le_total m n with h | h
  · rw [max_eq_left (sub_nonneg.mpr (R_le h))]
    simp [R, Nat.cast_sub h, sub_div]
  · rw [Nat.sub_eq_zero_of_le h, R_zero, max_eq_right (sub_nonpos.mpr (R_le h))]

theorem div_down (a b : ℕ) (hb : 0 < b) : R (a/b) ≤ R a / b := by
  have h : ((a/b : ℕ) : ℝ) * (b : ℝ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  unfold R
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h QRpos.le

theorem div_up (a b : ℕ) (hb : 0 < b) : R a / b ≤ R (ceilDiv a b) := by
  have h : a ≤ b * ceilDiv a b := by
    unfold ceilDiv
    have := Nat.div_add_mod (a+b-1) b
    have := Nat.mod_lt (a+b-1) hb
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  unfold R
  rw [div_mul_eq_mul_div, mul_comm _ (b : ℝ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) QRpos.le

variable {a b : NBox} {x y : ℝ}

theorem NHas.nonneg (h : NHas a x) : 0 ≤ x := (R_nonneg _).trans h.1
theorem NHas.pos (h : NHas a x) (ha : 0 < a.lo) : 0 < x := (R_pos ha).trans_le h.1
theorem point_has (n : ℕ) : NHas (point n) (R n) := ⟨le_rfl,le_rfl⟩
theorem whole_has (n : ℕ) : NHas (whole n) (n : ℝ) := by
  have he : R (n*Q) = n := by simp [R, QRpos.ne']
  exact he ▸ point_has (n*Q)
theorem zero_has : NHas (point 0) 0 := R_zero ▸ point_has 0
theorem one_has : NHas (whole 1) 1 := by simpa using whole_has 1
theorem NHas.add (h : NHas a x) (g : NHas b y) : NHas (a.add b) (x+y) := by
  simpa only [NHas, NBox.add, R_add] using And.intro (add_le_add h.1 g.1) (add_le_add h.2 g.2)
theorem NHas.sub (h : NHas a x) (g : NHas b y) : NHas (a.sub b) (max (x-y) 0) := by
  simp only [NHas,NBox.sub,R_sub]
  exact ⟨max_le_max (sub_le_sub h.1 g.2) le_rfl, max_le_max (sub_le_sub h.2 g.1) le_rfl⟩
theorem NHas.sub_of_le (h : NHas a x) (g : NHas b y) (hy : y ≤ x) : NHas (a.sub b) (x-y) := by
  simpa only [max_eq_left (sub_nonneg.mpr hy)] using h.sub g

theorem NHas.mul (h : NHas a x) (g : NHas b y) : NHas (a.mul b) (x*y) := by
  have he (n m : ℕ) : R (n*m) / Q = R n * R m := by
    simp only [R, Nat.cast_mul]; rw [div_mul_div_comm]; ring
  refine ⟨(div_down _ _ Qpos).trans ?_, le_trans ?_ (div_up _ _ Qpos)⟩
  · rw [he]; exact mul_le_mul h.1 g.1 (R_nonneg _) h.nonneg
  · rw [he]; exact mul_le_mul h.2 g.2 g.nonneg (R_nonneg _)

theorem NHas.div (h : NHas a x) (g : NHas b y) (hb : 0 < b.lo) : NHas (a.div b) (x/y) := by
  have hy := g.pos hb
  have hb' : 0 < b.hi := by
    by_contra! hn
    have := hy.trans_le g.2
    rw [Nat.eq_zero_of_le_zero hn, R_zero] at this
    exact lt_irrefl _ this
  have he (n m : ℕ) : R (n*Q) / m = R n / R m := by simp [R, QRpos.ne', div_div_div_cancel_right₀ QRpos.ne']
  refine ⟨(div_down _ _ hb').trans ?_, le_trans ?_ (div_up _ _ hb)⟩
  · rw [he]; exact div_le_div₀ h.nonneg h.1 hy g.2
  · rw [he]; exact div_le_div₀ (R_nonneg _) h.2 (R_pos hb) g.1

theorem NHas.divNat (h : NHas a x) {k : ℕ} (hk : 0 < k) :
    NHas (a.divNat k) (x/k) :=
  ⟨(div_down _ _ hk).trans (div_le_div_of_nonneg_right h.1 (Nat.cast_nonneg _)),
   (div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)).trans (div_up _ _ hk)⟩

theorem rat_has (n : ℕ) {m : ℕ} (hm : 0 < m) : NHas (rat n m) ((n : ℝ)/m) :=
  (whole_has n).divNat hm

theorem NHas.scale (h : NHas a x) (k : ℕ) : NHas (a.scale k) ((k : ℝ)*x) := by
  have he (m : ℕ) : R (k*m) = k * R m := by simp [R, mul_div_assoc]
  simp only [NHas, NBox.scale, he]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩

theorem NHas.pow (h : NHas a x) (n : ℕ) : NHas (a.pow n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_has
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem floorRoot_eq (n : ℕ) : floorRoot n = n.sqrt := by
  unfold floorRoot
  dsimp only
  split
  · exact (Nat.eq_sqrt.mpr (by assumption))
  · rfl

theorem ceilRoot_ge (n : ℕ) : n ≤ ceilRoot n ^ 2 := by
  unfold ceilRoot
  rw [floorRoot_eq]
  dsimp only
  split
  · rw [sq]; exact le_of_eq (by symm; assumption)
  · exact (Nat.lt_succ_sqrt' n).le

theorem NHas.sqrt (h : NHas a x) : NHas a.sqrt (Real.sqrt x) := by
  have he (n k : ℕ) : R k ^ 2 ≤ R n ↔ (k:ℝ)^2 ≤ (n:ℝ) * Q := by
    unfold R
    rw [div_pow,sq (Q:ℝ), div_le_div_iff₀ (mul_pos QRpos QRpos) QRpos, ← mul_assoc (n:ℝ)]
    exact mul_le_mul_iff_of_pos_right QRpos
  have he' (n k : ℕ) : R n ≤ R k ^ 2 ↔ (n:ℝ) * Q ≤ (k:ℝ)^2 := by
    unfold R
    rw [div_pow,sq (Q:ℝ), div_le_div_iff₀ QRpos (mul_pos QRpos QRpos), ← mul_assoc (n:ℝ)]
    exact mul_le_mul_iff_of_pos_right QRpos
  refine ⟨(Real.le_sqrt (R_nonneg _) h.nonneg).mpr (le_trans ?_ h.1),
    Real.sqrt_le_iff.mpr ⟨R_nonneg _,h.2.trans ?_⟩⟩
  · rw [he]; simp only [NBox.sqrt,floorRoot_eq]; exact_mod_cast Nat.sqrt_le' (a.lo*Q)
  · rw [he']; exact_mod_cast ceilRoot_ge (a.hi*Q)

variable {s t : SBox}

theorem NHas.signed (h : NHas a x) : SHas a.signed x := by
  simpa only [SHas,NHas,NBox.signed,point,R_zero,sub_zero] using h

theorem SHas.neg (h : SHas s x) : SHas s.neg (-x) :=
  ⟨by change R s.n.lo - R s.p.hi ≤ -x; linarith [h.2],
   by change -x ≤ R s.n.hi - R s.p.lo; linarith [h.1]⟩
theorem SHas.add (h : SHas s x) (g : SHas t y) : SHas (s.add t) (x+y) := by
  simp only [SHas,SBox.add,NBox.add,R_add]
  constructor <;> linarith [h.1,h.2,g.1,g.2]
theorem SHas.sub (h : SHas s x) (g : SHas t y) : SHas (s.sub t) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem SHas.posPart (h : SHas s x) : NHas s.norm.p (max x 0) := by
  simp only [NHas,SBox.norm,NBox.sub,R_sub]
  exact ⟨max_le_max h.1 le_rfl,max_le_max h.2 le_rfl⟩

theorem SHas.diff (h : NHas a x) (g : NHas b y) : SHas ⟨a,b⟩ (x-y) :=
  ⟨sub_le_sub h.1 g.2,sub_le_sub h.2 g.1⟩

theorem SHas.norm (h : SHas s x) : SHas s.norm x := by
  have e : max x 0 - max (-x) 0 = x := by grind
  exact e ▸ SHas.diff h.posPart h.neg.posPart

theorem SHas.mulN (h : SHas s x) (g : NHas a y) : SHas (s.mulN a) (x*y) := by
  have aux {i j : ℕ} (hx : R i - R j ≤ x) :
      R ((point i).mul a).lo - R ((point j).mul a).hi ≤ x*y :=
    (sub_le_sub ((point_has i).mul g).1 ((point_has j).mul g).2).trans
      (by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hx g.nonneg)
  refine ⟨aux h.1, ?_⟩
  have hu := sub_le_sub ((point_has s.p.hi).mul g).2 ((point_has s.n.lo).mul g).1
  rw [← sub_mul] at hu
  exact (mul_le_mul_of_nonneg_right h.2 g.nonneg).trans hu

theorem SHas.mul (h : SHas s x) (g : SHas t y) : SHas (s.mul t) (x*y) := by
  have e : x * max y 0 - x * max (-y) 0 = x*y := by
    rw [← mul_sub, show max y 0 - max (-y) 0 = y by grind]
  exact e ▸ (h.mulN g.posPart).sub (h.mulN g.neg.posPart)

theorem SHas.div (h : SHas s x) (g : NHas a y) (ha : 0 < a.lo) : SHas (s.div a) (x/y) := by
  have hl := sub_le_sub ((point_has s.p.lo).div g ha).1 ((point_has s.n.hi).div g ha).2
  have hu := sub_le_sub ((point_has s.p.hi).div g ha).2 ((point_has s.n.lo).div g ha).1
  rw [← sub_div] at hl hu
  exact ⟨hl.trans (div_le_div_of_nonneg_right h.1 g.nonneg),
    (div_le_div_of_nonneg_right h.2 g.nonneg).trans hu⟩

theorem SHas.pow (h : SHas s x) (n : ℕ) : SHas (s.pow n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_has.signed
  | succ n ih => rw [pow_succ]; exact (ih.mul h).norm

end PerdewSunSchurPSD.MellinInterval
