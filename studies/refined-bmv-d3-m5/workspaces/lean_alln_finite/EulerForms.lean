import FormSound

set_option autoImplicit false
namespace RefinedBMV.AllNCubicFinite
open MvPolynomial AllNCubic

private theorem E_add (i : Fin 3) (a b : CubicPoly) : E i (a+b) = E i a + E i b := by
  simp [E,mul_add]
private theorem E_sub (i : Fin 3) (a b : CubicPoly) : E i (a-b) = E i a - E i b := by
  simp [E,mul_sub]
private theorem E_mul (i : Fin 3) (a b : CubicPoly) : E i (a*b) = E i a*b+a*E i b := by
  simp [E]; ring
private theorem E_scale (i : Fin 3) (k : ℤ) (a : CubicPoly) : E i ((k:CubicPoly)*a) = k*E i a := by
  rw [E_mul]; simp [E]
private theorem E_pow (i : Fin 3) (a : CubicPoly) (n : ℕ) :
    E i (a^n) = n*a^(n-1)*E i a := by
  cases n with
  | zero => simp [E]
  | succ n => simp [E,Derivation.leibniz_pow]; ring

private theorem E_Xpow (i j : Fin 3) (n : ℕ) :
    E i ((X j:CubicPoly)^n) = (if j=i then (n:CubicPoly) else 0)*X j^n := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [pow_succ,E_mul,ih]
    by_cases h : j=i
    · subst j; simp [E]; ring
    · simp [E,pderiv_X_of_ne h,h]

theorem Form.physical_euler (a : Form) (b : Bool) :
    (a.euler b).physical = E (if b then 2 else 1) a.physical := by
  induction a with
  | terms d ts =>
    induction ts with
    | nil => simp [euler,physical,interpret,E]
    | cons e l ih =>
      simp only [euler,physical,interpret,List.map_cons,List.sum_cons] at ih ⊢
      rw [E_add,← ih]
      congr 1
      simp only [E_mul,E_Xpow,Int.cast_mul,Int.cast_natCast]
      have hz (i : Fin 3) : E i (e.weight:CubicPoly) = 0 := by simp [E]
      simp only [hz]
      cases b <;> norm_num <;> ring
  | add a c ia ic => exact (congrArg₂ (·+·) ia ic).trans (E_add ..).symm
  | sub a c ia ic => exact (congrArg₂ (·-·) ia ic).trans (E_sub ..).symm
  | mul a c ia ic => simp only [euler,physical,interpret] at *; rw [E_mul,ia,ic]
  | scale k a ia => simp only [euler,physical,interpret] at *; rw [E_scale,ia]
  | pow a n ia =>
    cases n with
    | zero => simp [euler,physical,interpret,E]
    | succ n =>
      change ((n+1:ℕ):ℤ) * (a.physical^n * (a.euler b).physical) = E _ (a.physical^(n+1))
      rw [E_pow,ia]; push_cast; ring

theorem z_physical (m : ℕ) (d : Form) : (zForm m d).physical = Zpoly m d.physical := by
  change (-4:ℤ) * ((d.euler false).euler true).physical +
    ((2*(m:ℤ)):ℤ) * ((d.euler false).physical + (d.euler true).physical) -
    (((m:ℤ)^2:ℤ):CubicPoly)*d.physical = _
  simp [Form.physical_euler,Zpoly]

theorem p_physical (m : ℕ) (q : Form) : (pForm m q).physical = Ppoly m q.physical := by
  simp only [pForm,Form.physical,Form.interpret,Ppoly]
  change (q.euler false).physical * (q.euler true).physical -
    (2:ℤ)*(q.physical*((q.euler false).euler true).physical) +
    (m:ℤ)*(q.physical*((q.euler false).physical+(q.euler true).physical)) -
    ((m:ℤ)^2:ℤ)*(q.physical^2) = _
  simp [Form.physical_euler]; ring

theorem reducedP_factor (m : ℕ) (g h : Form) :
    Ppoly m (g.physical^2*h.physical) = g.physical^3*(reducedP m g h).physical := by
  unfold reducedP
  simp only [Form.physical,Form.interpret]
  change _ = g.physical^3 * (_ - _)
  simp only [Form.physical_euler,Ppoly,pow_two,E_mul,E_add]
  push_cast
  ring

end RefinedBMV.AllNCubicFinite
