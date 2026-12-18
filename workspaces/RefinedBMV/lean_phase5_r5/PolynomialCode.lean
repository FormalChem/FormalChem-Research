import Kronecker

namespace RefinedBMV.Phase5R5.Kronecker
noncomputable section

def Formula.eval (r : Point) : Formula → ℝ
  | .var e => mon r e
  | .lit k => k
  | .plus p q => p.eval r + q.eval r
  | .times p q => p.eval r * q.eval r
  | .opp p => -p.eval r
  | .power p n => p.eval r ^ n

def origin : Exponents := ⟨0,0,0,0,0⟩

theorem sound_const (r : Point) (c : ℤ) : Sound B r origin c.natAbs c c := by
  simpa [mon,origin,Exponents.key] using (Sound.mono (B:=B) (r:=r) origin c)

theorem sound_one (r : Point) : Sound B r origin 1 1 1 := by
  simpa using sound_const r 1

theorem Sound.pow {r : Point} {e : Exponents} {h : ℕ} {z : ℤ} {t : ℝ}
    (hp : Sound B r e h z t) (n : ℕ) :
    Sound B r (e.times n) (h^n) (z^n) (t^n) := by
  induction n with
  | zero => simpa [Exponents.times,origin] using sound_one r
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,show e.times (n+1) = (e.times n).plus e by
      simp [Exponents.times,Exponents.plus,Nat.mul_succ]]
    exact ih.mul hp

theorem Formula.sound (p : Formula) (r : Point) :
    Sound B r p.degrees p.sizeBound p.word (p.eval r) := by
  induction p with
  | lit k => exact sound_const r k
  | var e =>
    have h := Sound.mono (B:=B) (r:=r) e 1
    simpa [degrees,sizeBound,word,eval,Nat.pow_eq] using h
  | plus p q ih jh => exact ih.sum jh
  | opp p ih => exact ih.neg
  | times p q ih jh => exact ih.mul jh
  | power p n ih => exact ih.pow n

theorem Sound.same {r : Point} {h : ℕ} {z : ℤ} {v : ℝ}
    (p : Sound B r cap h z v) (f : Formula)
    (hc : valid f.degrees = true) (hb : h + f.sizeBound < B) (he : z = f.word) :
    v = f.eval r := by
  apply p.equal (f.sound r) _ hb he
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [Within,cap,Exponents.maxima]; omega

end
end RefinedBMV.Phase5R5.Kronecker
