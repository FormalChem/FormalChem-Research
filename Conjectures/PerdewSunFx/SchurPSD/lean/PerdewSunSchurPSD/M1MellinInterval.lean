import PerdewSunSchurPSD.M1MellinCertDataRadial

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace PerdewSunSchurPSD.MellinInterval

/-- A dyadic rectangle and a binary partition with shared faces. -/
structure Panel where
  t : NBox
  u : NBox

inductive Cover where
  | leaf
  | splitT (cut : ℕ) (l r : Cover)
  | splitU (cut : ℕ) (l r : Cover)

def Panel.left (b : Panel) (m : ℕ) := {b with t := {b.t with hi := m}}
def Panel.right (b : Panel) (m : ℕ) := {b with t := {b.t with lo := m}}
def Panel.low (b : Panel) (m : ℕ) := {b with u := {b.u with hi := m}}
def Panel.high (b : Panel) (m : ℕ) := {b with u := {b.u with lo := m}}

def Cover.all (test : Panel → Bool) (b : Panel) : Cover → Bool
  | .leaf => test b
  | .splitT m l r => l.all test (b.left m) && r.all test (b.right m)
  | .splitU m l r => l.all test (b.low m) && r.all test (b.high m)

theorem Cover.sound {test : Panel → Bool} {P : ℝ → ℝ → Prop}
    (leaf : ∀ (b : Panel) t u, NHas b.t t → NHas b.u u → test b = true → P t u)
    (tree : Cover) (b : Panel) {t u : ℝ} (ht : NHas b.t t) (hu : NHas b.u u)
    (ok : tree.all test b = true) : P t u := by
  induction tree generalizing b with
  | leaf => exact leaf b t u ht hu ok
  | splitT m _ _ ih jh =>
    rw [Cover.all,Bool.and_eq_true] at ok
    rcases le_total t (R m) with h | h
    · exact ih (b.left m) ⟨ht.1,h⟩ hu ok.1
    · exact jh (b.right m) ⟨h,ht.2⟩ hu ok.2
  | splitU m _ _ ih jh =>
    rw [Cover.all,Bool.and_eq_true] at ok
    rcases le_total u (R m) with h | h
    · exact ih (b.low m) ht ⟨hu.1,h⟩ ok.1
    · exact jh (b.high m) ht ⟨h,hu.2⟩ ok.2

/-- A finite expression for signed radial sums. Arguments to the positive-domain
    functions are explicitly projected to their positive part. -/
inductive Expr where
  | theta | radius | pi | logInv
  | lit (k : ℕ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | div (x y : Expr)
  | minN (x y : Expr)
  | gap (x y : Expr)
  | power (x : Expr) (j : ℕ)
  | root (x : Expr)
  | positive (x : Expr)
  | decay (x : Expr) (j : ℕ)
  | cosine (x : Expr)
  | yukPhi (x : Expr)

noncomputable def Expr.val (t u : ℝ) : Expr → ℝ
  | .theta => t
  | .radius => u
  | .pi => Real.pi
  | .logInv => -Real.log t
  | .lit k => R k
  | .add x y => x.val t u + y.val t u
  | .sub x y => x.val t u - y.val t u
  | .mul x y => x.val t u * y.val t u
  | .div x y => x.val t u / max (y.val t u) 0
  | .minN x y => min (max (x.val t u) 0) (max (y.val t u) 0)
  | .gap x y => |max (x.val t u) 0 - max (y.val t u) 0|
  | .power x j => x.val t u ^ j
  | .root x => Real.sqrt (max (x.val t u) 0)
  | .positive x => max (x.val t u) 0
  | .decay x j => max (x.val t u) 0 ^ j * Real.exp (-max (x.val t u) 0)
  | .cosine x => Real.cos (max (x.val t u) 0)
  | .yukPhi x => phi (max (x.val t u) 0)

def Expr.run (b : Panel) : Expr → SBox
  | .theta => b.t.signed
  | .radius => b.u.signed
  | .pi => piBox.signed
  | .logInv => b.t.negLog.signed
  | .lit k => (point k).signed
  | .add x y => (x.run b).add (y.run b)
  | .sub x y => (x.run b).sub (y.run b)
  | .mul x y => (x.run b).mul (y.run b)
  | .div x y => (x.run b).div (y.run b).norm.p
  | .minN x y => ((x.run b).norm.p.minimum (y.run b).norm.p).signed
  | .gap x y => ((x.run b).norm.p.gap (y.run b).norm.p).signed
  | .power x j => (x.run b).pow j
  | .root x => (x.run b).norm.p.sqrt.signed
  | .positive x => (x.run b).norm.p.signed
  | .decay x j => ((x.run b).norm.p.joint j).signed
  | .cosine x => (x.run b).norm.p.cos
  | .yukPhi x => (x.run b).norm.p.phi.signed

def Expr.valid (b : Panel) : Expr → Bool
  | .theta | .radius | .lit _ | .pi => true
  | .logInv => decide (0 < b.t.lo ∧ b.t.hi ≤ Q)
  | .add x y | .sub x y | .mul x y | .minN x y | .gap x y => x.valid b && y.valid b
  | .div x y => (x.valid b && y.valid b) && decide (0 < (y.run b).norm.p.lo)
  | .power x _ | .positive x | .root x | .yukPhi x => x.valid b
  | .decay x j => x.valid b && decide (j ≤ 4)
  | .cosine x => x.valid b && decide ((x.run b).norm.p.hi ≤ 2^40*Q)

theorem Expr.sound (e : Expr) (b : Panel) {t u : ℝ}
    (ht : NHas b.t t) (hu : NHas b.u u) (ok : e.valid b = true) :
    SHas (e.run b) (e.val t u) := by
  induction e <;> simp only [Expr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  case theta => exact ht.signed
  case radius => exact hu.signed
  case pi => exact piBox_has.signed
  case logInv => exact (ht.negLog ok.1 ok.2).signed
  case lit k => exact (point_has k).signed
  case add i j => exact (i ok.1).add (j ok.2)
  case sub i j => exact (i ok.1).sub (j ok.2)
  case mul i j => exact (i ok.1).mul (j ok.2)
  case div i j => exact (i ok.1.1).div (j ok.1.2).posPart ok.2
  case minN i j => exact ((i ok.1).posPart.minimum (j ok.2).posPart).signed
  case gap i j => exact ((i ok.1).posPart.gap (j ok.2).posPart).signed
  case power n i => exact (i ok).pow n
  case root i => exact (i ok).posPart.sqrt.signed
  case positive i => exact (i ok).posPart.signed
  case decay n i => exact ((i ok.1).posPart.joint n ok.2).signed
  case cosine i =>
    apply (i ok.1).posPart.cos
    refine (i ok.1).posPart.2.trans ((R_le ok.2).trans ?_)
    norm_num [R,Q]
  case yukPhi i => exact (i ok).posPart.phi.signed

def Expr.check (e : Expr) (b : Panel) : Bool :=
  let v := e.run b
  e.valid b && decide (v.p.hi ≤ v.n.lo)

theorem Expr.check_sound (e : Expr) (b : Panel) (t u : ℝ)
    (ht : NHas b.t t) (hu : NHas b.u u) (h : e.check b = true) : e.val t u ≤ 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (e.sound b ht hu h.1).2.trans (sub_nonpos.mpr (R_le h.2))

theorem certified_panel (e : Expr) (tree : Cover) (b : Panel)
    (check : tree.all e.check b = true) {t u : ℝ} (ht : NHas b.t t) (hu : NHas b.u u) :
    e.val t u ≤ 0 :=
  Cover.sound (P := fun v w => e.val v w ≤ 0) e.check_sound tree b ht hu check

/-- The outer power of theta is never rounded before comparing the residual. -/
noncomputable def radialV (α t u A B : ℝ) :=
  t^2 * (t*(1-α*(1+t)*u) + 2*(u*A + B))

theorem relative_small {α t u A B : ℝ} (ht : 0 < t) :
    radialV α t u A B / t^2 = t*(1-α*(1+t)*u) + 2*(u*A + B) :=
  mul_div_cancel_left₀ _ (pow_pos ht 2).ne'

theorem relative_large {α t u A B : ℝ} (ht : 0 < t) (hu : 0 < u) :
    radialV α t u A B / (u*t^3) = 1/u - α*(1+t) + 2*(A/t+B/(u*t)) := by
  unfold radialV
  field_simp

theorem small_tail {α t u A B h H cap δ : ℝ} (ht : 0 < t) (hδ : t ≤ δ)
    (hc : 0 ≤ cap) (hv : t*(1-α*(1+t)*u) + 2*(u*A+B) ≤ cap)
    (hh : δ^2*cap ≤ h) (hH : 0 ≤ H) : radialV α t u A B ≤ h + t^6*H :=
  ((mul_le_mul_of_nonneg_left hv (sq_nonneg t)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hδ 2) hc)).trans
    (hh.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le 6) hH)))

theorem large_tail {α t u A B h H : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hv : 1/u + 2*(A/t+B/(u*t)) ≤ α*(1+t)) (hh : 0 ≤ h) (hH : 0 ≤ H) :
    radialV α t u A B ≤ h + t^6*H := by
  have he : radialV α t u A B / (u*t^3) ≤ 0 := by rw [relative_large ht hu]; linarith
  rw [div_le_iff₀ (by positivity : 0 < u*t^3),zero_mul] at he
  exact he.trans
    (add_nonneg hh (mul_nonneg (pow_nonneg ht.le 6) hH))

end PerdewSunSchurPSD.MellinInterval
