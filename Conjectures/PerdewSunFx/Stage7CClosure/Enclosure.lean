import PerdewSunSchurPSD.M1MellinCertDataRadial
import Stage7CClosure.TailClosure

noncomputable section
namespace Stage7C.Reflect
open PerdewSunSchurPSD.MellinInterval

/-- The real index records the meaning. Only the two data fields are reduced
in the kernel. A failed domain check invalidates the whole computation. -/
structure Encl (x : ℝ) where
  box : SBox
  ok : Bool
  sound : ok = true → SHas box x

namespace Encl
variable {x y : ℝ}

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

def eqv (a : Encl x) (h : x = y) : Encl y :=
  ⟨a.box,a.ok,fun e => h ▸ a.sound e⟩

def ofN {n : NBox} (h : NHas n x) : Encl x := ⟨n.signed,true,fun _ => h.signed⟩

def nat (k : ℕ) : Encl (k : ℝ) := ofN (whole_has k)
def zero : Encl 0 := ofN zero_has
def one : Encl 1 := ofN one_has
def two : Encl 2 := (nat 2).eqv (by norm_num)
def three : Encl 3 := (nat 3).eqv (by norm_num)
def four : Encl 4 := (nat 4).eqv (by norm_num)
def six : Encl 6 := (nat 6).eqv (by norm_num)

def neg (a : Encl x) : Encl (-x) := ⟨a.box.neg,a.ok,fun h => (a.sound h).neg⟩

def add (a : Encl x) (b : Encl y) : Encl (x+y) :=
  ⟨a.box.add b.box,a.ok && b.ok,fun h =>
    (a.sound (both h).1).add (b.sound (both h).2)⟩

def sub (a : Encl x) (b : Encl y) : Encl (x-y) :=
  ⟨a.box.sub b.box,a.ok && b.ok,fun h =>
    (a.sound (both h).1).sub (b.sound (both h).2)⟩

def mul (a : Encl x) (b : Encl y) : Encl (x*y) :=
  ⟨a.box.mul b.box,a.ok && b.ok,fun h =>
    (a.sound (both h).1).mul (b.sound (both h).2)⟩

def pow (a : Encl x) (k : ℕ) : Encl (x^k) :=
  ⟨a.box.pow k,a.ok,fun h => (a.sound h).pow k⟩

def div (a : Encl x) (b : Encl y) : Encl (x/y) :=
  ⟨a.box.div b.box.norm.p,a.ok && b.ok && decide (0 < b.box.norm.p.lo),by
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := (b.sound h.1.2).posPart
    have hy : 0 ≤ y := by have := hb.pos h.2; grind
    rw [max_eq_left hy] at hb
    exact (a.sound h.1.1).div hb h.2⟩

def int (k : ℤ) : Encl (k : ℝ) :=
  ((nat k.toNat).sub (nat (-k).toNat)).eqv (by
    exact_mod_cast (show (k.toNat : ℤ) - (-k).toNat = k by omega))

def ofRat (q : ℚ) : Encl (q : ℝ) :=
  ((int q.num).div (nat q.den)).eqv (Rat.cast_def q).symm

def root (a : Encl x) : Encl (Real.sqrt x) :=
  ⟨a.box.norm.p.sqrt.signed,a.ok,by
    intro h
    have hs := (a.sound h).posPart.sqrt.signed
    rcases le_total 0 x with h0 | h0
    · rwa [max_eq_left h0] at hs
    · rw [max_eq_right h0, Real.sqrt_zero] at hs
      rw [Real.sqrt_eq_zero_of_nonpos h0]
      exact hs⟩

def absVal (a : Encl x) : Encl |x| :=
  ⟨(a.box.norm.p.add a.box.neg.norm.p).signed,a.ok,by
    intro h
    rw [show |x| = max x 0 + max (-x) 0 by rw [abs_eq_max_neg]; grind]
    exact ((a.sound h).posPart.add (a.sound h).neg.posPart).signed⟩

def minVal (a : Encl x) (b : Encl y) : Encl (min x y) :=
  (((a.add b).sub (a.sub b).absVal).div two).eqv (by rw [min_def]; split <;> rw [abs_eq_max_neg] <;> grind)

def maxVal (a : Encl x) (b : Encl y) : Encl (max x y) :=
  (((a.add b).add (a.sub b).absVal).div two).eqv (by rw [max_def]; split <;> rw [abs_eq_max_neg] <;> grind)

def expNeg (a : Encl x) (hx : 0 ≤ x) : Encl (Real.exp (-x)) :=
  ⟨a.box.norm.p.expNeg.signed,a.ok,by
    intro h
    have ha := (a.sound h).posPart
    rw [max_eq_left hx] at ha
    exact ha.expNeg.signed⟩

def log (a : Encl x) (hx : x ≤ 1) : Encl (Real.log x) :=
  let n := a.box.norm.p.minimum (whole 1)
  ⟨n.negLog.signed.neg, a.ok && decide (0 < n.lo), by
    intro h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := ((a.sound h.1).posPart.minimum one_has)
    rw [min_eq_left (max_le hx zero_le_one)] at hh
    have hn : 0 ≤ x := by have := hh.pos h.2; grind
    rw [max_eq_left hn] at hh
    have hq : n.hi ≤ Q := (min_le_right _ _).trans (by simp [whole,point])
    simpa only [neg_neg] using (hh.negLog h.2 hq).signed.neg⟩

def check (a : Encl x) : Bool := a.ok && decide (a.box.p.hi ≤ a.box.n.lo)

theorem le_zero {a : Encl x} (h : a.check = true) : x ≤ 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (a.sound h.1).2.trans (sub_nonpos.mpr (R_le h.2))

def total : {n : ℕ} → {f : Fin n → ℝ} → ((i : Fin n) → Encl (f i)) → Encl (∑ i, f i)
  | 0, f, _ => zero.eqv (by simp)
  | n+1, f, g =>
    let rest := total (n := n) (f := fun i => f i.castSucc) (fun i => g i.castSucc)
    (rest.add (g (Fin.last n))).eqv (Fin.sum_univ_castSucc f).symm

def sumOpt {ι : Type} [Fintype ι]
    (sum : {f : ι → ℝ} → ((i : ι) → Encl (f i)) → Encl (∑ i, f i))
    {f : Option ι → ℝ} (g : (i : Option ι) → Encl (f i)) : Encl (∑ i, f i) :=
  ((g none).add (sum (f := fun i => f (some i)) (fun i => g (some i)))).eqv
    (Fintype.sum_option f).symm

end Encl
end Stage7C.Reflect
