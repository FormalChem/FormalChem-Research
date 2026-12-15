import PackedGapSound

set_option autoImplicit false
namespace RefinedBMV.AllNCubicFinite
open AllNCubic MvPolynomial Finset

namespace Form

def interpret {R : Type*} [CommRing R] (c s t : R) : Form → R
  | .terms _ ts => (ts.map fun e => (e.weight:R)*c^e.c*s^e.s*t^e.t).sum
  | .add a b => a.interpret c s t + b.interpret c s t
  | .sub a b => a.interpret c s t - b.interpret c s t
  | .mul a b => a.interpret c s t * b.interpret c s t
  | .scale k a => k * a.interpret c s t
  | .pow a n => (a.interpret c s t)^n

theorem map_interpret {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c s t : R) (a : Form) :
    f (a.interpret c s t) = a.interpret (f c) (f s) (f t) := by
  induction a <;> simp_all [interpret,map_list_sum,List.map_map,Function.comp_def]

theorem val_eq (a : Form) (c s t : ℤ) : a.interpret c s t = a.val c s t := by
  induction a <;> simp_all [interpret,val]

noncomputable abbrev physical (a : Form) : CubicPoly := a.interpret (X 0) (X 1) (X 2)
noncomputable abbrev gaps (a : Form) : CubicPoly :=
  a.interpret (X 0) (X 0 + X 1) (X 0 + X 1 + X 2)

theorem toGaps_physical (a : Form) : toGaps a.physical = a.gaps := by
  simp [toGaps,physical,gaps,map_interpret]

private theorem hom_list (d : ℕ) (ts : List CubicPoly) (h : ∀ p ∈ ts, p.IsHomogeneous d) :
    ts.sum.IsHomogeneous d := by
  induction ts with
  | nil => exact isHomogeneous_zero _ _ _
  | cons a l ih => exact (h a (by simp)).add (ih fun p hp => h p (by simp [hp]))

theorem homogeneous (a : Form) (h : a.valid = true) : a.gaps.IsHomogeneous a.deg := by
  induction a with
  | terms d ts =>
    apply hom_list
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have hd := (List.all_eq_true.mp h) e he
    change (e.c+e.s+e.t == d) = true at hd
    rw [show (Form.terms d ts).deg = e.c+e.s+e.t from (eq_of_beq hd).symm]
    have h0 := isHomogeneous_X (R := ℤ) (σ := Fin 3) 0
    have h1 := h0.add (isHomogeneous_X _ (1:Fin 3))
    have h2 := h1.add (isHomogeneous_X _ (2:Fin 3))
    simpa [one_mul,map_intCast] using
      ((((h0.pow e.c).C_mul e.weight).mul (h1.pow e.s)).mul (h2.pow e.t))
  | add a b ia ib | sub a b ia ib =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    first | exact (ia h.1.1).add (h.2.symm ▸ ib h.1.2)
          | exact (ia h.1.1).sub (h.2.symm ▸ ib h.1.2)
  | mul a b ia ib =>
    simp only [valid,Bool.and_eq_true] at h
    exact (ia h.1).mul (ib h.2)
  | scale k a ia =>
    simpa [gaps,interpret,deg] using (ia h).C_mul k
  | pow a n ia => exact (ia h).pow n

private abbrev NPoly := MvPolynomial (Fin 3) ℕ
private noncomputable abbrev liftN := MvPolynomial.map (Nat.castRingHom ℤ) (σ := Fin 3)
private noncomputable abbrev massN (a : NPoly) := eval (fun _ => 1) a

private def Major (p : CubicPoly) (n : ℕ) : Prop :=
  ∃ a b : NPoly, p = liftN a - liftN b ∧ massN a + massN b ≤ n

private theorem major_add {p q : CubicPoly} {n m : ℕ} (hp : Major p n) (hq : Major q m) :
    Major (p+q) (n+m) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,k⟩ := hq
  refine ⟨a+c,b+d,by simp only [map_add]; ring,?_⟩
  simp only [massN,map_add] at *; omega

private theorem major_neg {p : CubicPoly} {n : ℕ} (hp : Major p n) : Major (-p) n := by
  obtain ⟨a,b,rfl,h⟩ := hp
  exact ⟨b,a,by abel,by omega⟩

private theorem major_mul {p q : CubicPoly} {n m : ℕ} (hp : Major p n) (hq : Major q m) :
    Major (p*q) (n*m) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,k⟩ := hq
  refine ⟨a*c+b*d,a*d+b*c,by simp only [map_add,map_mul]; ring,?_⟩
  calc _ = (massN a+massN b)*(massN c+massN d) := by simp only [massN,map_add,map_mul]; ring
       _ ≤ _ := Nat.mul_le_mul h k

private theorem major_lift (a : NPoly) : Major (liftN a) (massN a) :=
  ⟨a,0,by simp,by simp⟩

private theorem major_int (z : ℤ) : Major (z:CubicPoly) z.natAbs := by
  cases z with
  | ofNat n => simpa [liftN,massN] using major_lift (n:NPoly)
  | negSucc n => change Major _ (n+1); simpa [liftN,massN,Int.negSucc_eq] using major_neg (major_lift ((n+1:ℕ):NPoly))

private theorem major_pow {a : CubicPoly} {m : ℕ} (h : Major a m) (n : ℕ) : Major (a^n) (m^n) := by
  induction n with
  | zero => simpa [liftN,massN] using major_lift (1:NPoly)
  | succ n ih => simpa [pow_succ] using major_mul ih h

private theorem major_terms (ts : List Term) :
    Major ((Form.terms 0 ts).gaps) ((Form.terms 0 ts).bound) := by
  have h0 : Major (X (0:Fin 3)) 1 := by simpa [liftN,massN] using major_lift (X (0:Fin 3))
  have h1 : Major (X (0:Fin 3)+X 1) 2 := by
    exact major_add h0 (by simpa [liftN,massN] using major_lift (X (1:Fin 3)))
  have h2 : Major (X (0:Fin 3)+X 1+X 2) 3 := by
    exact major_add h1 (by simpa [liftN,massN] using major_lift (X (2:Fin 3)))
  induction ts with
  | nil => simpa [gaps,interpret,bound,liftN,massN] using major_lift (0:NPoly)
  | cons e ts ih =>
    simpa [gaps,interpret,bound] using major_add (major_mul (major_mul (major_mul
      (major_int e.weight) (major_pow h0 e.c)) (major_pow h1 e.s)) (major_pow h2 e.t)) ih

private theorem major_form (a : Form) : Major a.gaps a.bound := by
  induction a with
  | terms d ts => exact major_terms ts
  | add a b ia ib => exact major_add ia ib
  | sub a b ia ib => simpa [gaps,interpret,bound,sub_eq_add_neg] using major_add ia (major_neg ib)
  | mul a b ia ib => exact major_mul ia ib
  | scale k a ia => exact major_mul (major_int k) ia
  | pow a n ia => exact major_pow ia n

theorem coeff_bound (a : Form) (e : Fin 3 →₀ ℕ) : |a.gaps.coeff e| ≤ (a.bound:ℤ) := by
  have coeff_le (p : NPoly) : p.coeff e ≤ massN p := by
    rw [massN,eval_eq']
    simp only [one_pow,Finset.prod_const_one,mul_one]
    by_cases h : e ∈ p.support
    · exact single_le_sum (fun i _ => Nat.zero_le (p.coeff i)) h
    · simp [notMem_support_iff.mp h]
  obtain ⟨p,q,hp,hb⟩ := major_form a
  have h1 := coeff_le p
  have h2 := coeff_le q
  rw [hp]
  simp only [coeff_sub,liftN,coeff_map]
  change |(p.coeff e:ℤ)-(q.coeff e:ℤ)| ≤ _
  rw [abs_le]; omega

theorem packed_sign (a : Form) (w r slots : ℕ) (hv : a.valid = true) (hr : a.deg < r)
    (hs : a.deg*r+a.deg < slots) (hb : a.bound < 2^w)
    (h : let b : ℤ := 2^(w+1)
         signedDigits w slots (a.val 1 (1+b) (1+b+b^r)) = true) :
    ∀ e ∈ a.gaps.support, 0 ≤ a.gaps.coeff e := by
  apply homogeneous_packed_nonneg _ _ r w slots (a.homogeneous hv) hr hs
  · intro e; exact (coeff_bound a e).trans_lt (by exact_mod_cast hb)
  · simpa [gaps,map_interpret,val_eq] using h

/-- At a carry-free radix, a zero packed difference proves equality of the physical
polynomials. The last substitution inverts the change to gap coordinates. -/
theorem packed_zero (a : Form) (w : ℕ) (hv : a.valid = true) (hb : a.bound < 2^w)
    (h : let b : ℤ := 2^(w+1)
         a.val 1 (1+b) (1+b+b^(a.deg+1)) = 0) : a.physical = 0 := by
  let r := a.deg+1
  let slots := a.deg*r+a.deg+1
  have hs : signedDigits w slots 0 = true := by simp [signedDigits]
  have hf := a.packed_sign w r slots hv (by dsimp [r]; omega) (by dsimp [slots]; omega) hb
    (by convert hs using 2)
  let neg := Form.scale (-1) a
  have hn := neg.packed_sign w r slots hv (by change a.deg < a.deg+1; omega)
    (by change a.deg*r+a.deg < a.deg*r+a.deg+1; omega)
    (by simpa [neg,bound] using hb) (by
      change signedDigits w slots ((-1)*a.val 1 _ _) = true
      dsimp only at h; rw [show r=a.deg+1 from rfl,h,mul_zero]; exact hs)
  have hz : a.gaps = 0 := by
    ext k
    by_contra hnz
    have hk : a.gaps.coeff k ≠ 0 := by simpa using hnz
    have he : neg.gaps.coeff k = -a.gaps.coeff k := by simp [neg,gaps,interpret]
    have hle := hn k (mem_support_iff.mpr (by simpa [he] using hk))
    have hge := hf k (mem_support_iff.mpr hk)
    omega
  let f := eval₂Hom (MvPolynomial.C : ℤ →+* CubicPoly) ![X 0,X 1-X 0,X 2-X 1]
  have hh := congrArg f hz
  simpa [f,gaps,map_interpret,physical] using hh

end Form
end RefinedBMV.AllNCubicFinite
