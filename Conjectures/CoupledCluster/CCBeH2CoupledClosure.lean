import Conjectures.CoupledCluster.CCBeH2ActiveBridge

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

noncomputable section
namespace W4_CoupledCluster.CCBeH2CoupledClosure

open Metric CCIntervalNorm CCBeH2N2TensorCert CCBeH2ActiveBridge
open CCMajorant CCLocalTopologyAndBranches
open scoped InnerProductSpace NNReal

variable {m n k : ℕ}

private def unitQ : ℤ := 10000000000
private def grid : ℤ := 100000000000000
private def den : ℤ := 2 * scale * unitQ^3

private structure Shift where
  y : Fin 4 → ℤ
  l : ZMat 4 2
  p : ZMat 4 4

private def vec (d : ℤ) (a : Fin m → ℤ) : E m :=
  WithLp.toLp 2 fun i => (a i : ℝ) / d

private def linMap (d : ℤ) (a : ZMat m n) := matCLM (numMat a d)

private def center (z : Shift) (x : E 2) : E 4 :=
  vec unitQ z.y + linMap unitQ z.l x

private def step (I : BeH2ActiveIntegrals) (z : Shift) (x : E 2) (w : E 4) :=
  w - linMap unitQ z.p (doubles I (x, center z x + w))

private def spin (I : BeH2ActiveIntegrals) (z : Shift) (x : E 2) (w : E 4) :=
  singles I (x, center z x + w)

/- A linear expression in 1, x, w and b = x₀x₁. Products of two such
expressions suffice, since the only nonlinear CI terms entering a singles
row are b and xᵢ y₃. The integer evaluation uses a common scale. -/
private structure Aff where
  c : ℤ
  x : Fin 2 → ℤ
  w : Fin 4 → ℤ
  b : ℤ

private structure Jet where
  c : ℤ
  x : Fin 2 → ℤ
  w : Fin 4 → ℤ
  xx : Fin 2 → Fin 2 → ℤ
  xw : Fin 2 → Fin 4 → ℤ
  ww : Fin 4 → Fin 4 → ℤ
  bx : Fin 2 → ℤ
  bw : Fin 4 → ℤ
  bb : ℤ

private def dot (a : Fin n → ℤ) (x : E n) : ℝ := ∑ i, (a i : ℝ) * x i

private def pairVal (a : Fin n → Fin k → ℤ) (x : E n) (w : E k) : ℝ :=
  ∑ i, ∑ j, (a i j : ℝ) * x i * w j

private def Aff.eval (f : Aff) (x : E 2) (w : E 4) : ℝ :=
  f.c + dot f.x x + dot f.w w + f.b * (x 0 * x 1)

private def Jet.eval (f : Jet) (x : E 2) (w : E 4) : ℝ :=
  f.c + dot f.x x + (dot f.w w + pairVal f.xx x x + pairVal f.xw x w + pairVal f.ww w w +
    x 0 * x 1 * (dot f.bx x + dot f.bw w + x 0 * x 1 * f.bb))

private def Aff.plus (f g : Aff) : Aff := ⟨f.c+g.c, f.x+g.x, f.w+g.w, f.b+g.b⟩
private def Aff.times (a : ℤ) (f : Aff) : Aff :=
  ⟨a*f.c, fun i => a*f.x i, fun i => a*f.w i, a*f.b⟩
private def Jet.plus (f g : Jet) : Jet :=
  ⟨f.c+g.c, f.x+g.x, f.w+g.w, f.xx+g.xx, f.xw+g.xw, f.ww+g.ww,
    f.bx+g.bx, f.bw+g.bw, f.bb+g.bb⟩
private def Jet.times (a : ℤ) (f : Jet) : Jet :=
  ⟨a*f.c, fun i => a*f.x i, fun i => a*f.w i, fun i j => a*f.xx i j,
    fun i j => a*f.xw i j, fun i j => a*f.ww i j,
    fun i => a*f.bx i, fun i => a*f.bw i, a*f.bb⟩

private def twice (f g : Aff) : Jet :=
  ⟨2*f.c*g.c, fun i => 2*(f.c*g.x i + g.c*f.x i), fun i => 2*(f.c*g.w i + g.c*f.w i),
   fun i j => f.x i*g.x j + g.x i*f.x j + if i = j then 0 else f.c*g.b+g.c*f.b,
   fun i j => 2*(f.x i*g.w j + g.x i*f.w j),
   fun i j => f.w i*g.w j + g.w i*f.w j,
   fun i => 2*(f.b*g.x i + g.b*f.x i), fun i => 2*(f.b*g.w i + g.b*f.w i), 2*f.b*g.b⟩

private theorem Aff.plus_eval (f g : Aff) (x w) :
    (f.plus g).eval x w = f.eval x w + g.eval x w := by
  simp [eval, plus, dot, add_mul, Finset.sum_add_distrib]
  ring

private theorem Aff.times_eval (a : ℤ) (f : Aff) (x w) :
    (f.times a).eval x w = a * f.eval x w := by
  simp [eval, times, dot, mul_add, Finset.mul_sum, mul_assoc]

private theorem Jet.plus_eval (f g : Jet) (x w) :
    (f.plus g).eval x w = f.eval x w + g.eval x w := by
  simp [eval, plus, dot, pairVal, add_mul, Finset.sum_add_distrib]
  ring

private theorem Jet.times_eval (a : ℤ) (f : Jet) (x w) :
    (f.times a).eval x w = a * f.eval x w := by
  simp [eval, times, dot, pairVal, mul_add, Finset.mul_sum, mul_assoc]
  ring_nf

private theorem twice_eval (f g : Aff) (x w) :
    (twice f g).eval x w = 2 * f.eval x w * g.eval x w := by
  simp [Jet.eval, Aff.eval, twice, dot, pairVal, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

private def oneA : Aff := ⟨unitQ, 0, 0, 0⟩
private def xA (i : Fin 2) : Aff := ⟨0, fun j => if i = j then unitQ else 0, 0, 0⟩
private def bA : Aff := ⟨0, 0, 0, unitQ⟩
private def yA (z : Shift) (i : Fin 4) : Aff :=
  ⟨z.y i, z.l i, fun j => if i = j then unitQ else 0, 0⟩

private theorem one_eval (x w) : oneA.eval x w = unitQ := by simp [oneA, Aff.eval, dot]
private theorem x_eval (i) (x w) : (xA i).eval x w = unitQ * x i := by
  simp [xA, Aff.eval, dot, ite_mul]
private theorem b_eval (x w) : bA.eval x w = unitQ * (x 0 * x 1) := by
  simp [bA, Aff.eval, dot]
private theorem y_eval (z : Shift) (i) (x w) :
    (yA z i).eval x w = unitQ * (center z x + w) i := by
  have hl : linMap unitQ z.l x i = ∑ j, ((z.l i j : ℝ) / unitQ) * x j := by
    change (∑ j, numMat z.l unitQ i j * x j) = _
    simp [numMat, CCIntervalNorm.PackedInt.realMatrix, div_eq_inv_mul]
  simp [Aff.eval, yA, dot, center, hl, vec, ite_mul, Fin.sum_univ_two]
  unfold unitQ
  push_cast
  ring


private def base (I : BeH2ActiveIntegrals) (z : Shift) (d : Det) : Aff :=
  (oneA.times (entry I d ref)) |>.plus ((xA 0).times (entry I d (sd 0)))
    |>.plus ((xA 1).times (entry I d (sd 1)))
    |>.plus ((yA z 0).times (entry I d (sd 2)))
    |>.plus ((yA z 1).times (entry I d (sd 3)))
    |>.plus ((yA z 2).times (entry I d (sd 4)))
    |>.plus ((yA z 3).times (entry I d (sd 5)))
    |>.plus (bA.times (entry I d (sd 2)))

private def proj (I : BeH2ActiveIntegrals) (z : Shift) (d : Det) : Jet :=
  twice oneA (base I z d)
    |>.plus ((twice (xA 0) (yA z 3)).times (entry I d ta))
    |>.plus ((twice (xA 1) (yA z 3)).times (entry I d tb))
    |>.plus (((twice (yA z 0) (yA z 3)).plus (twice (yA z 1) (yA z 2))
      |>.plus (twice bA (yA z 3))).times (entry I d topDet))

private def singleRow (I : BeH2ActiveIntegrals) (z : Shift) (i : Fin 2) : Jet :=
  ((proj I z (sd (i.castLE (by decide)))).plus
    ((twice (xA i) (base I z ref)).times (-1))).times unitQ

private def corr (I : BeH2ActiveIntegrals) (z : Shift) : Jet :=
  twice bA (base I z ref)
    |>.plus ((twice (xA 0) (base I z (sd 1))).times (-1))
    |>.plus ((twice (xA 1) (base I z (sd 0))).times (-1))
    |>.plus ((twice bA (yA z 3)).times (-(entry I (sd 1) tb + entry I (sd 0) ta)))

private def doubleRow (I : BeH2ActiveIntegrals) (z : Shift) (i : Fin 4) : Jet :=
  (proj I z (sd (di i))).plus ((twice (yA z i) (base I z ref)).times (-1))
    |>.plus ((corr I z).times (if i = 0 then 1 else 0))

private def stepRow (I : BeH2ActiveIntegrals) (z : Shift) (i : Fin 4) : Jet :=
  let u : Aff := ⟨0, 0, fun j => if i = j then unitQ else 0, 0⟩
  (twice oneA u).times (scale*unitQ)
    |>.plus ((doubleRow I z 0).times (-z.p i 0))
    |>.plus ((doubleRow I z 1).times (-z.p i 1))
    |>.plus ((doubleRow I z 2).times (-z.p i 2))
    |>.plus ((doubleRow I z 3).times (-z.p i 3))

variable (I : BeH2ActiveIntegrals) (z : Shift) (x : E 2) (w : E 4)

private def amp := joinAmp (x, center z x + w)

private theorem base_eval (d : Det) :
    (base I z d).eval x w = unitQ * (scale : ℝ) *
      (hop I d ref + (∑ j, hop I d (sd j) * amp z x w j) +
        hop I d (sd 2) * x 0 * x 1) := by
  simp only [base, Aff.plus_eval, Aff.times_eval, one_eval, x_eval, y_eval, b_eval,
    Fin.sum_univ_succ, hop, hartree, amp, joinAmp]
  norm_num [scale]
  ring

private theorem proj_eval (d : Det) :
    (proj I z d).eval x w = 2 * scale * (unitQ : ℝ)^2 * ci I (amp z x w) d := by
  simp only [proj, Jet.plus_eval, Jet.times_eval, twice_eval, base_eval, one_eval, x_eval,
    y_eval, b_eval, ci]
  have ha : amp z x w 0 = x 0 := rfl
  have hb : amp z x w 1 = x 1 := rfl
  have hc : amp z x w 2 = (center z x + w) 0 := rfl
  have hd : amp z x w 3 = (center z x + w) 1 := rfl
  have he : amp z x w 4 = (center z x + w) 2 := rfl
  have hf : amp z x w 5 = (center z x + w) 3 := rfl
  rw [ha,hb,hc,hd,he,hf]
  unfold hop hartree scale
  push_cast
  ring

private theorem ref_eval :
    (base I z ref).eval x w = unitQ * (scale : ℝ) * ci I (amp z x w) ref := by
  have h₁ : hop I ref ta = 0 := by change hartree 0 = 0; simp [hartree]
  have h₂ : hop I ref tb = 0 := by change hartree 0 = 0; simp [hartree]
  have h₃ : hop I ref topDet = 0 := by change hartree 0 = 0; simp [hartree]
  rw [base_eval, ci, h₁, h₂, h₃]
  simp only [zero_mul, add_zero]
  rfl

private theorem corr_eval :
    (corr I z).eval x w = 2 * scale * (unitQ : ℝ)^2 *
      (x 0 * x 1 * ci I (amp z x w) ref - x 0 * ci I (amp z x w) (sd 1) -
        x 1 * ci I (amp z x w) (sd 0)) := by
  have h₁ : entry I (sd 0) topDet = 0 := rfl
  have h₂ : entry I (sd 1) topDet = 0 := rfl
  have h₃ : entry I (sd 1) ta = 0 := rfl
  have h₄ : entry I (sd 0) tb = 0 := rfl
  have ha : amp z x w 0 = x 0 := rfl
  have hb : amp z x w 1 = x 1 := rfl
  have hf : amp z x w 5 = (center z x + w) 3 := rfl
  simp only [corr, Jet.plus_eval, Jet.times_eval, twice_eval, base_eval, x_eval,
    y_eval, b_eval, ci, ha, hb, hf, hop, hartree, h₁, h₂, h₃, h₄, scale,
    show entry I ref ta = 0 from rfl, show entry I ref tb = 0 from rfl,
    show entry I ref topDet = 0 from rfl]
  push_cast
  ring

private theorem single_eval (i : Fin 2) :
    (singleRow I z i).eval x w = den * spin I z x w i := by
  have hi : (i.castLE (show 2 ≤ 6 by decide)) ≠ 2 := by fin_cases i <;> decide
  have hj : amp z x w (i.castLE (by decide)) = x i := by fin_cases i <;> rfl
  change _ = (den : ℝ) * beh2Poly6 I (amp z x w) (i.castLE (by decide))
  simp only [singleRow, Jet.times_eval, Jet.plus_eval, proj_eval, twice_eval, ref_eval,
    x_eval, beh2Poly6, WithLp.ofLp_toLp, hi, hj, ite_false, den]
  push_cast
  ring

private theorem double_eval (i : Fin 4) :
    (doubleRow I z i).eval x w = 2 * scale * (unitQ : ℝ)^2 *
      doubles I (x, center z x + w) i := by
  have hi : di i = 2 ↔ i = 0 := by fin_cases i <;> decide
  have hj : amp z x w (di i) = (center z x + w) i := by fin_cases i <;> rfl
  have ha : amp z x w 0 = x 0 := rfl
  have hb : amp z x w 1 = x 1 := rfl
  change _ = _ * beh2Poly6 I (amp z x w) (di i)
  simp only [doubleRow, Jet.times_eval, Jet.plus_eval, proj_eval, twice_eval, ref_eval,
    corr_eval, y_eval, beh2Poly6, WithLp.ofLp_toLp, hi, hj, ha, hb]
  split <;> push_cast <;> ring

private theorem lin_apply (d : ℤ) (M : ZMat m n) (v : E n) (i) :
    linMap d M v i = ∑ j, (M i j : ℝ) / d * v j := by
  change (∑ j, numMat M d i j * v j) = _
  simp [numMat, CCIntervalNorm.PackedInt.realMatrix, div_eq_inv_mul]

private theorem step_eval (i : Fin 4) :
    (stepRow I z i).eval x w = den * step I z x w i := by
  have hu : Aff.eval ⟨0, 0, fun j => if i = j then unitQ else 0, 0⟩ x w =
      unitQ * w i := by simp [Aff.eval, dot, ite_mul]
  simp only [stepRow, Jet.times_eval, Jet.plus_eval, twice_eval, one_eval, hu, double_eval,
    den, step, PiLp.sub_apply, lin_apply, Fin.sum_univ_four]
  unfold unitQ
  push_cast
  ring


private theorem sum_eq (f : Fin n → ℤ) : sumZ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    exact Fin.foldr_succ ..

private def cap (a : ℕ) : ℝ := a / (grid : ℝ)
private theorem cap_nn (a : ℕ) : 0 ≤ cap a := by unfold cap grid; positivity

private def mass (v : Fin n → ℤ) : ℤ := sumZ fun i => v i * v i
private def mass₂ (A : Fin m → Fin n → ℤ) : ℤ := sumZ fun i => mass (A i)
private def mass₃ (A : Fin m → Fin n → Fin k → ℤ) : ℤ := sumZ fun i => mass₂ (A i)
private def small (d a : ℤ) (c : ℕ) : Prop := a * grid^2 ≤ ((c : ℤ)*d)^2
private instance (d a : ℤ) (c : ℕ) : Decidable (small d a c) := inferInstanceAs
  (Decidable (a * grid^2 ≤ ((c : ℤ)*d)^2))

private theorem small_sq {a d : ℤ} {c : ℕ} (h : small d a c) (hd : 0 < d) :
    (a : ℝ) / d^2 ≤ (cap c)^2 := by
  have ht : (a : ℝ) * (grid : ℝ)^2 ≤ ((c : ℝ)*d)^2 := by
    unfold small at h
    exact_mod_cast h
  rw [cap, div_pow, div_le_div_iff₀ (by positivity) (by unfold grid; positivity)]
  rwa [mul_pow] at ht

private theorem vec_bound {a : Fin m → ℤ} {c : ℕ} {d : ℤ} (h : small d (mass a) c)
    (hd : 0 < d) : ‖vec d a‖ ≤ cap c := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (cap_nn _)
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa [vec, mass, sum_eq, div_pow, Finset.sum_div, ← sq] using small_sq h hd

private theorem lin_bound {A : ZMat m n} {c : ℕ} {d : ℤ} (h : small d (mass₂ A) c)
    (hd : 0 < d) : ‖linMap d A‖ ≤ cap c := by
  apply opNorm_le_of_sum_sq _ (cap_nn _)
  simpa [numMat, CCIntervalNorm.PackedInt.realMatrix, mass₂, mass, sum_eq,
    ← div_eq_inv_mul, div_pow, Finset.sum_div, ← sq] using small_sq h hd

private def bil (A : Fin m → Fin n → Fin k → ℤ) (u : E n) (v : E k) : E m :=
  WithLp.toLp 2 fun i => pairVal (A i) u v / den

private theorem bil_bound {A : Fin m → Fin n → Fin k → ℤ} {c : ℕ}
    (h : small den (mass₃ A) c) (u : E n) (v : E k) :
    ‖bil A u v‖ ≤ cap c * ‖u‖ * ‖v‖ := by
  have hc := cap_nn c
  have hd : 0 < den := by decide
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  have hi (i : Fin m) : (bil A u v i)^2 ≤ (mass₂ (A i) : ℝ) / den^2 * ‖u‖^2 * ‖v‖^2 := by
    have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin n × Fin k => (A i j.1 j.2 : ℝ)) (fun j => u j.1 * v j.2)
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at ht
    simp only [bil, pairVal, WithLp.ofLp_toLp, div_pow, mass₂, mass, sum_eq,
      Int.cast_sum, Int.cast_pow, ← sq, EuclideanSpace.real_norm_sq_eq, mul_assoc]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]
  have hs := small_sq h hd
  rw [mass₃, sum_eq, Int.cast_sum] at hs
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (sq_nonneg _)

private theorem bil_sub (A : Fin m → Fin n → Fin k → ℤ) (u u' : E n) (v v' : E k) :
    bil A u v - bil A u' v' = bil A (u-u') v + bil A u' (v-v') := by
  ext i
  simp only [bil, pairVal, PiLp.sub_apply, PiLp.add_apply, ← sub_div,
    ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private structure Size where
  b : ℝ
  dx : ℝ
  dw : ℝ

private def Size.add (p q : Size) : Size := ⟨p.b+q.b, p.dx+q.dx, p.dw+q.dw⟩
private def Size.scaleBy (a : ℝ) (p : Size) : Size := ⟨a*p.b, a*p.dx, a*p.dw⟩
private def Size.prodBy (a : ℝ) (p q : Size) : Size :=
  ⟨a*p.b*q.b, a*p.dx*q.b + a*p.b*q.dx, a*p.dw*q.b + a*p.b*q.dw⟩

private structure Bound (R W : ℝ) (F : E 2 → E 4 → E m) (p : Size) : Prop where
  val : ∀ {x w}, ‖x‖ ≤ R → ‖w‖ ≤ W → ‖F x w‖ ≤ p.b
  diff : ∀ {x w u v}, ‖x‖ ≤ R → ‖w‖ ≤ W → ‖u‖ ≤ R → ‖v‖ ≤ W →
    ‖F x w - F u v‖ ≤ p.dx*‖x-u‖ + p.dw*‖w-v‖

variable {R W : ℝ} {p q : Size}

private theorem Bound.add {F G : E 2 → E 4 → E m} (f : Bound R W F p) (g : Bound R W G q) :
    Bound R W (fun x w => F x w + G x w) (p.add q) where
  val hx hw := (norm_add_le ..).trans <| add_le_add (f.val hx hw) (g.val hx hw)
  diff hx hw hu hv := by
    rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add (f.diff hx hw hu hv) (g.diff hx hw hu hv)).trans ?_)
    simp only [Size.add]
    exact le_of_eq (by ring)

private theorem con_bound {a : Fin m → ℤ} {c : ℕ} (h : small den (mass a) c) :
    Bound R W (fun _ _ => vec den a) ⟨cap c, 0, 0⟩ where
  val _ _ := vec_bound h (by decide)
  diff _ _ _ _ := by simp

private theorem Bound.lin {F : E 2 → E 4 → E n} {A : ZMat m n} {c : ℕ}
    (f : Bound R W F p) (h : small den (mass₂ A) c) :
    Bound R W (fun x w => linMap den A (F x w)) (p.scaleBy (cap c)) where
  val hx hw := ((linMap den A).le_opNorm _).trans <|
    mul_le_mul (lin_bound h (by decide)) (f.val hx hw) (norm_nonneg _) (cap_nn _)
  diff hx hw hu hv := by
    rw [← map_sub]
    refine ((linMap den A).le_opNorm _).trans ((mul_le_mul (lin_bound h (by decide))
      (f.diff hx hw hu hv) (norm_nonneg _) (cap_nn _)).trans ?_)
    simp only [Size.scaleBy, mul_add, mul_assoc, le_refl]

private theorem Bound.bilin {F : E 2 → E 4 → E n} {G : E 2 → E 4 → E k}
    {A : Fin m → Fin n → Fin k → ℤ} {c : ℕ}
    (f : Bound R W F p) (g : Bound R W G q) (h : small den (mass₃ A) c) :
    Bound R W (fun x w => bil A (F x w) (G x w)) (p.prodBy (cap c) q) where
  val hx hw := (bil_bound h ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (f.val hx hw) (cap_nn _)) (g.val hx hw) (norm_nonneg _)
    (mul_nonneg (cap_nn _) ((norm_nonneg _).trans (f.val hx hw))))
  diff hx hw hu hv := by
    rw [bil_sub]
    have h₁ := f.diff hx hw hu hv
    have h₂ := g.diff hx hw hu hv
    have hp := f.val hu hv
    have hc := cap_nn c
    refine (norm_add_le ..).trans ((add_le_add
      ((bil_bound h ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) (g.val hx hw)
        (norm_nonneg _) (mul_nonneg hc ((norm_nonneg _).trans h₁))))
      ((bil_bound h ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hc) h₂
        (norm_nonneg _) (mul_nonneg hc ((norm_nonneg _).trans hp))))).trans ?_)
    simp only [Size.prodBy]
    exact le_of_eq (by ring)


private def xs (R : ℝ) : Size := ⟨R, 1, 0⟩
private def ws (W : ℝ) : Size := ⟨W, 0, 1⟩
private def bs (R : ℝ) : Size := ⟨R^2/2, 2*R, 0⟩
private theorem bx : Bound R W (fun x _ => x) (xs R) where
  val h _ := h
  diff _ _ _ _ := by simp [xs]
private theorem bw : Bound R W (fun _ w => w) (ws W) where
  val _ h := h
  diff _ _ _ _ := by simp [ws]

private theorem norm2 (x : E 2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem ab_val {x : E 2} (hx : ‖x‖ ≤ R) : |x 0 * x 1| ≤ R^2/2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [norm2] at h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0+x 1)], by nlinarith [sq_nonneg (x 0-x 1)]⟩

private theorem ab_diff {x u : E 2} (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) :
    |x 0*x 1 - u 0*u 1| ≤ 2*R*‖x-u‖ := by
  have hn := (norm_nonneg _).trans hx
  have hc (y : E 2) (i) : |y i| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le y i
  rw [show x 0*x 1 - u 0*u 1 = x 0*(x-u) 1 + u 1*(x-u) 0 by
    simp only [PiLp.sub_apply]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul ((hc x 0).trans hx) (hc (x-u) 1) (abs_nonneg _) hn)
    (mul_le_mul ((hc u 1).trans hu) (hc (x-u) 0) (abs_nonneg _) hn)

private theorem Bound.ab {F : E 2 → E 4 → E m} (f : Bound R W F p) :
    Bound R W (fun x w => (x 0 * x 1) • F x w) ((bs R).prodBy 1 p) where
  val hx hw := by
    rw [norm_smul, Real.norm_eq_abs]
    simp only [Size.prodBy, bs, one_mul]
    exact mul_le_mul (ab_val hx) (f.val hx hw) (norm_nonneg _) (by positivity)
  diff {x w u v} hx hw hu hv := by
    rw [show (x 0*x 1) • F x w - (u 0*u 1) • F u v =
      (x 0*x 1-u 0*u 1) • F x w + (u 0*u 1) • (F x w - F u v) by
        rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := ab_diff hx hu
    refine (add_le_add (mul_le_mul h (f.val hx hw) (norm_nonneg _) ((abs_nonneg _).trans h))
      (mul_le_mul (ab_val hu) (f.diff hx hw hu hv) (norm_nonneg _) (by positivity))).trans ?_
    simp only [Size.prodBy, bs]
    exact le_of_eq (by ring)

private structure Caps where
  c : ℕ
  x : ℕ
  w : ℕ
  xx : ℕ
  xw : ℕ
  ww : ℕ
  bx : ℕ
  bw : ℕ
  bb : ℕ

private def Checked (J : Fin m → Jet) (a : Caps) : Prop :=
  small den (mass fun i => (J i).c) a.c ∧
  small den (mass₂ fun i => (J i).x) a.x ∧
  small den (mass₂ fun i => (J i).w) a.w ∧
  small den (mass₃ fun i => (J i).xx) a.xx ∧
  small den (mass₃ fun i => (J i).xw) a.xw ∧
  small den (mass₃ fun i => (J i).ww) a.ww ∧
  small den (mass₂ fun i => (J i).bx) a.bx ∧
  small den (mass₂ fun i => (J i).bw) a.bw ∧
  small den (mass fun i => (J i).bb) a.bb

private def constSize (a : ℕ) : Size := ⟨cap a, 0, 0⟩
private def remSize (a : Caps) (R W : ℝ) : Size :=
  (ws W).scaleBy (cap a.w)
    |>.add ((xs R).prodBy (cap a.xx) (xs R))
    |>.add ((xs R).prodBy (cap a.xw) (ws W))
    |>.add ((ws W).prodBy (cap a.ww) (ws W))
    |>.add ((bs R).prodBy 1 (((xs R).scaleBy (cap a.bx)).add ((ws W).scaleBy (cap a.bw))
      |>.add ((bs R).prodBy 1 (constSize a.bb))))

private def totalSize (a : Caps) (R W : ℝ) : Size :=
  ((constSize a.c).add ((xs R).scaleBy (cap a.x))).add (remSize a R W)

private def lead (J : Fin m → Jet) (x : E 2) : E m :=
  vec den (fun i => (J i).c) + linMap den (Matrix.of fun i => (J i).x) x

private def tail (J : Fin m → Jet) (x : E 2) (w : E 4) : E m :=
  linMap den (Matrix.of fun i => (J i).w) w +
    bil (fun i => (J i).xx) x x + bil (fun i => (J i).xw) x w + bil (fun i => (J i).ww) w w +
    (x 0*x 1) • (linMap den (Matrix.of fun i => (J i).bx) x + linMap den (Matrix.of fun i => (J i).bw) w +
      (x 0*x 1) • vec den (fun i => (J i).bb))

private theorem checked_bounds {J : Fin m → Jet} {a : Caps} {F : E 2 → E 4 → E m}
    (h : Checked J a) (he : ∀ x w i, (J i).eval x w = den * F x w i) :
    Bound R W F (totalSize a R W) ∧
    Bound R W (fun x w => F x w - lead J x) (remSize a R W) := by
  obtain ⟨hc,hx,hw,hxx,hxw,hww,hbx,hbw,hbb⟩ := h
  have ht : Bound R W (tail J) (remSize a R W) :=
    ((((bw.lin hw).add (bx.bilin bx hxx)).add (bx.bilin bw hxw)).add (bw.bilin bw hww)).add
      (((bx.lin hbx).add (bw.lin hbw) |>.add (con_bound hbb).ab).ab)
  have hid : F = fun x w => lead J x + tail J x w := by
    funext x w
    ext i
    have hd : (den : ℝ) ≠ 0 := by norm_num [den, scale, unitQ]
    apply mul_left_cancel₀ hd
    rw [← he]
    simp only [lead, tail, vec, bil, lin_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.of_apply, smul_eq_mul, Jet.eval, dot, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp
  rw [hid]
  simp only [add_sub_cancel_left]
  exact ⟨((con_bound hc).add (bx.lin hx)).add ht, ht⟩

private def shift270 : Shift :=
  ⟨![37161374, -290760729, -2709513954, 99546026],
   ![
    ![-960329442, -960329442],
    ![-208311235, -208311235],
    ![1078020831, 1078020831],
    ![-168681113, -168681113]],
   ![
    ![11513952909, -803498775, -9096607516, 2260637769],
    ![-877501755, 10025501037, 2263258649, -3895225821],
    ![-9803540508, 2269837295, 88218677577, -20050423801],
    ![2234105928, -3594267733, -18339298200, 39741416392]]⟩
private def T270 : Caps :=
  ⟨6263, 5716, 9221, 48408626465872, 70156493460116, 42507819511261, 14600773504822, 38474902618447, 3752811319006⟩
private theorem T270_ok : Checked (stepRow z270.mo shift270) T270 := by
  unfold Checked
  decide +kernel
private def s270 : Caps :=
  ⟨54476429660, 40717758000092, 12416227179230, 8212078632511, 7182473202028, 0, 3466204998328, 0, 0⟩
private theorem s270_ok : Checked (singleRow z270.mo shift270) s270 := by
  unfold Checked
  decide +kernel
private def shift274 : Shift :=
  ⟨![88518812, -292004944, -3276107479, 222004333],
   ![
    ![-961633676, -961633676],
    ![-195434000, -195434000],
    ![1350868098, 1350868098],
    ![-264008487, -264008487]],
   ![
    ![11461108685, -806570616, -9933338347, 2603823525],
    ![-901891198, 9893944247, 2566598935, -4010453395],
    ![-10919336872, 2571974029, 100239596827, -24357264309],
    ![2564976336, -3616117331, -21769238126, 42256089878]]⟩
private def T274 : Caps :=
  ⟨5317, 11540, 9342, 53458710103116, 78861287730002, 48238359932240, 13853006024049, 42692275230809, 3889444093017⟩
private theorem T274_ok : Checked (stepRow z274.mo shift274) T274 := by
  unfold Checked
  decide +kernel
private def s274 : Caps :=
  ⟨189968639778, 41315626682047, 12391627672914, 8083322729200, 7184409314273, 0, 3424587749020, 0, 0⟩
private theorem s274_ok : Checked (singleRow z274.mo shift274) s274 := by
  unfold Checked
  decide +kernel


/- Four charts of the rational circle. The right endpoint of each chart is
the left endpoint of the next chart, including the final wrap to zero. -/
private def turn (i : Fin 4) (a b : ℝ) : E 2 :=
  WithLp.toLp 2 (![![a,b], ![-b,a], ![-a,-b], ![b,-a]] i)

private def point (R : ℝ) (i : Fin 4) (t : ℝ) : E 2 :=
  turn i (R*(1-t^2)/(1+t^2)) (2*R*t/(1+t^2))

private theorem turn_norm (i : Fin 4) (a b : ℝ) :
    ‖turn i a b‖^2 = a^2 + b^2 := by
  rw [norm2]
  fin_cases i <;> norm_num [turn] <;> ring

private theorem turn_dist (i : Fin 4) (a b c d : ℝ) :
    dist (turn i a b) (turn i c d)^2 = (a-c)^2 + (b-d)^2 := by
  rw [dist_eq_norm, norm2]
  fin_cases i <;> norm_num [turn] <;> ring

private theorem point_mem (hR : 0 < R) (i : Fin 4) (t : ℝ) :
    point R i t ∈ sphere (0 : E 2) R := by
  rw [mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
  rw [point, turn_norm]
  have ht : 0 < 1+t^2 := by positivity
  field_simp
  ring

private theorem chord (hR : 0 < R) (i : Fin 4) (t s : ℝ) :
    dist (point R i t) (point R i s) =
      2*R*|t-s| / Real.sqrt ((1+t^2)*(1+s^2)) := by
  have ht : 0 < 1+t^2 := by positivity
  have hs : 0 < 1+s^2 := by positivity
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [point, point, turn_dist, div_pow, Real.sq_sqrt (by positivity), mul_pow, sq_abs]
  field_simp
  ring

private theorem quarter (x : E 2) :
    ∃ (i : Fin 4) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ x = turn i a b := by
  rcases le_total 0 (x 0) with ha | ha <;> rcases le_total 0 (x 1) with hb | hb
  · refine ⟨0,x 0,x 1,ha,hb,?_⟩
    ext j; fin_cases j <;> rfl
  · refine ⟨3,-x 1,x 0,neg_nonneg.mpr hb,ha,?_⟩
    ext j; fin_cases j <;> simp [turn]
  · refine ⟨1,x 1,-x 0,hb,neg_nonneg.mpr ha,?_⟩
    ext j; fin_cases j <;> simp [turn]
  · refine ⟨2,-x 0,-x 1,neg_nonneg.mpr ha,neg_nonneg.mpr hb,?_⟩
    ext j; fin_cases j <;> simp [turn]

private theorem chart (hR : 0 < R) {x : E 2} (hx : x ∈ sphere (0 : E 2) R) :
    ∃ (i : Fin 4) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ x = point R i t := by
  obtain ⟨i,a,b,ha,hb,rfl⟩ := quarter x
  rw [mem_sphere, dist_zero_right] at hx
  have he := turn_norm i a b
  rw [hx] at he
  have hd : 0 < R+a := by positivity
  refine ⟨i,b/(R+a),by positivity,(div_le_iff₀ hd).mpr ?_,?_⟩
  · nlinarith [sq_nonneg a]
  · have h : 1+(b/(R+a))^2 = 2*R/(R+a) := by
      field_simp
      nlinarith
    have h' : 1-(b/(R+a))^2 = 2*a/(R+a) := by
      field_simp
      nlinarith
    rw [point, h, h']
    congr 1 <;> field_simp

private def nodes (R : ℝ) (j : Fin 4096) : E 2 :=
  let p : Fin 4 × Fin 1024 := finProdFinEquiv.symm j
  point R p.1 (p.2.val / (1024 : ℝ))

private theorem node_at (i : Fin 4) (j : ℕ) (hj : j ≤ 1024) :
    ∃ l, nodes R l = point R i (j / (1024 : ℝ)) := by
  rcases hj.eq_or_lt with rfl | hj
  · refine ⟨finProdFinEquiv ((i+1 : Fin 4),(0 : Fin 1024)),?_⟩
    simp only [nodes, Equiv.symm_apply_apply]
    fin_cases i <;> ext k <;> fin_cases k <;> norm_num [point, turn]
  · exact ⟨finProdFinEquiv (i, (⟨j,hj⟩ : Fin 1024)), by simp [nodes]⟩

private theorem cover (hR : 0 < R) (x : E 2) (hx : x ∈ sphere (0 : E 2) R) :
    ∃ l, dist x (nodes R l) ≤ R/1024 := by
  obtain ⟨i,t,ht,ht',rfl⟩ := chart hR hx
  let j := ⌊1024*t + 1/2⌋₊
  have hj : (j : ℝ) ≤ 1024*t + 1/2 := Nat.floor_le (by positivity)
  have hj' : 1024*t + 1/2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have bound : j < 1025 := by exact_mod_cast (show (j : ℝ) < 1025 by linarith)
  obtain ⟨l,hl⟩ := node_at (R := R) i j (by omega)
  refine ⟨l,?_⟩
  rw [hl, chord hR]
  have hdelta : |t-j/(1024 : ℝ)| ≤ 1/2048 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : 1 ≤ Real.sqrt ((1+t^2)*(1+(j/(1024 : ℝ))^2)) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg t])
      (by nlinarith [sq_nonneg (j/(1024 : ℝ))]))
  refine (div_le_self (by positivity) hs).trans ?_
  exact (mul_le_mul_of_nonneg_left hdelta (by positivity : 0 ≤ 2*R)).trans_eq (by ring)

open CCIntervalNorm.PackedInt in
private theorem invertible (J : ZMat 4 4)
    (h : small (unitQ^2) (mass₂ (fun i j => (if i = j then unitQ^2 else 0) - mm J z.p i j))
      100000000000) : Function.Bijective (linMap unitQ z.p) := by
  have hmul : mm J z.p = J * z.p := by ext i j; exact sum_eq _
  have hdef : 1 - numMat J unitQ * numMat z.p unitQ =
      numMat (Matrix.of fun i j => (if i = j then unitQ^2 else 0) - mm J z.p i j) (unitQ^2) := by
    unfold numMat
    rw [Matrix.smul_mul, Matrix.mul_smul, ← realMatrix_mul, ← hmul]
    ext i j
    by_cases e : i = j <;> simp [realMatrix, e, unitQ] <;> ring
  have hn : ‖matCLM (1 - numMat J unitQ * numMat z.p unitQ)‖ ≤ cap 100000000000 := by
    rw [hdef]
    exact lin_bound h (by decide)
  obtain ⟨e,he,_⟩ := approximate_inverse _ _ hn (by norm_num [cap, grid])
  unfold linMap
  rw [← he]
  exact e.bijective


private def Unique (I : BeH2ActiveIntegrals) (R r : ℝ) : Prop :=
  ∀ x : E 2, ‖x‖ ≤ R → ∀ y v : E 4, ‖y‖ ≤ r → ‖v‖ ≤ r →
    doubles I (x,y) = 0 → doubles I (x,v) = 0 → y = v

private theorem unique_of_inner {R ρ r r' : ℝ} {M : QuarticMajorant}
    (hR : R < ρ) (hr : 0 ≤ r) (hrr : r < r')
    (hp : M.phi r < 0) (hd : M.psiDeriv r < 1) (hq : M.phi r' < 0)
    (hi : ∀ x ∈ ball (0 : E 2) ρ, BoundedAt (fun y => doubles I (x,y)) 0 M) :
    Unique I R r := by
  have hm : UniformMajorantOn (fun x y => doubles I (x,y)) (ball (0 : E 2) ρ) 0 r r' := by
    apply UniformMajorantOn.of_preconditioned hr hrr
    intro u hu
    obtain ⟨A,b,U,V,Z,hb,hu',hv,hz,he⟩ := hi u hu
    exact ⟨PreconditionedCCMap.ofMultilinear M b A U V Z hb hu' hv hz, he, hp, hd, hq⟩
  obtain ⟨b,hb⟩ := exists_dressedDoublesOn_of_majorant (f₂ := doubles I) hrr hm
  intro x hx y v hy hv ey ev
  have hx' : x ∈ ball (0 : E 2) ρ := by simpa using hx.trans_lt hR
  have hy' : y ∈ closedBall (0 : E 4) r' := by simpa using hy.trans hrr.le
  have hv' : v ∈ closedBall (0 : E 4) r' := by simpa using hv.trans hrr.le
  exact (hb.unique x hx' y hy' ey).trans (hb.unique x hx' v hv' ev).symm

private theorem inside {r : ℝ} {a b : ℕ}
    (ha : small unitQ (mass z.y) a) (hb : small unitQ (mass₂ z.l) b)
    (ht : cap a + cap b * R + W ≤ r) (x : E 2) (hx : ‖x‖ ≤ R) :
    closedBall (center z x) W ⊆ closedBall (0 : E 4) r := by
  intro y hy
  have he : ‖y - center z x‖ ≤ W := mem_closedBall_iff_norm.mp hy
  have hl := ((linMap unitQ z.l).le_opNorm x).trans
    (mul_le_mul (lin_bound hb (by decide)) hx (norm_nonneg _) (cap_nn _))
  have hc : ‖center z x‖ ≤ cap a + cap b * R := (norm_add_le ..).trans
    (add_le_add (vec_bound ha (by decide)) hl)
  rw [mem_closedBall, dist_zero_right]
  exact (show ‖y‖ ≤ ‖center z x‖ + ‖y-center z x‖ by
    simpa using norm_add_le (center z x) (y-center z x)).trans ((add_le_add hc he).trans ht)

private theorem fix_iff (hp : Function.Bijective (linMap unitQ z.p)) :
    step I z x w = w ↔ doubles I (x,center z x + w) = 0 := by
  unfold step
  rw [sub_eq_self, ← (linMap unitQ z.p).map_zero, hp.1.eq_iff, map_zero]

private theorem tube {r : ℝ} (un : Unique I R r)
    (hp : Function.Bijective (linMap unitQ z.p))
    (hc : ∀ x : E 2, ‖x‖ ≤ R → closedBall (center z x) W ⊆ closedBall (0 : E 4) r)
    (ht : Bound R W (step I z) p) (hw : 0 ≤ W) (hm : p.b ≤ W)
    (hn : 0 ≤ p.dw) (hk : p.dw < 1)
    {x : E 2} (hx : ‖x‖ ≤ R) {y : E 4} (hy : ‖y‖ ≤ r) (ey : doubles I (x,y) = 0) :
    ∃ w : E 4, ‖w‖ ≤ W ∧ y = center z x + w ∧ step I z x w = w := by
  have maps : Set.MapsTo (step I z x) (closedBall 0 W) (closedBall 0 W) := by
    intro v hv
    have hv' : ‖v‖ ≤ W := by simpa using hv
    simpa using (ht.val hx hv').trans hm
  let K : ℝ≥0 := ⟨p.dw,hn⟩
  have lip : LipschitzOnWith K (step I z x) (closedBall 0 W) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro u hu v hv
    have hu' : ‖u‖ ≤ W := by simpa using hu
    have hv' : ‖v‖ ≤ W := by simpa using hv
    change ‖step I z x u - step I z x v‖ ≤ p.dw * ‖u - v‖
    simpa using ht.diff hx hu' hx hv'
  have con : ContractingWith K (maps.restrict _ _ _) := ⟨hk, lip.mapsToRestrict maps⟩
  obtain ⟨v,hv,ev,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps con (show (0 : E 4) ∈ closedBall 0 W by simpa using hw) (edist_ne_top _ _)
  have hv' : ‖v‖ ≤ W := by simpa using hv
  have hmem := hc x hx (show center z x + v ∈ closedBall (center z x) W by
    simpa [mem_closedBall_iff_norm] using hv')
  exact ⟨v,hv',un x hx y _ hy (by simpa using hmem) ey ((fix_iff I z x v hp).mp ev),ev⟩

private theorem diff_fix (ht : Bound R W (step I z) p) (hk : p.dw < 1)
    {x u : E 2} {w v : E 4} (hx : ‖x‖ ≤ R) (hw : ‖w‖ ≤ W) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ W)
    (ew : step I z x w = w) (ev : step I z u v = v) :
    ‖w-v‖ ≤ p.dx / (1-p.dw) * ‖x-u‖ := by
  have h := ht.diff hx hw hu hv
  rw [ew, ev] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hk)]
  linarith


/- Six scalar equalities check the exchange symmetry after quantization.
No symmetry assumption on a generic shifted table is used. -/
private structure Schur where
  c : ℤ
  a : ℤ
  b : ℤ

private def Matches (J : Fin 2 → Jet) (d : Schur) : Prop :=
  (J 0).c = d.c ∧ (J 1).c = d.c ∧ (J 0).x 0 = d.a ∧ (J 1).x 1 = d.a ∧
  (J 0).x 1 = d.b ∧ (J 1).x 0 = d.b

private def value (z : ℤ) : ℝ := (z : ℝ) / den

private theorem sym_form {J : Fin 2 → Jet} {d : Schur} (h : Matches J d) (x : E 2) :
    ⟪lead J x, x⟫_ℝ = value d.c * (x 0+x 1) + value d.a * (x 0^2+x 1^2) +
      2*value d.b * x 0*x 1 := by
  obtain ⟨h₀,h₁,ha,ha',hb,hb'⟩ := h
  simp [lead, PiLp.inner_apply, vec, lin_apply, Fin.sum_univ_two,
    h₀, h₁, ha, ha', hb, hb', value]
  ring

private def sqrtUp : ℝ := 14142135623731 / 10000000000000

private theorem quadratic_min {c α β : ℝ} (hc : 0 < c) (hb : 0 < β) (hR : 0 < R)
    (hs : (4*β*R)^2 ≤ 2*c^2) (a b : ℝ) (he : a^2+b^2 = R^2) :
    (α+β)*R^2 - sqrtUp*c*R ≤ c*(a+b) + α*(a^2+b^2) + 2*β*a*b := by
  let t := Real.sqrt 2
  have ht : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have htn : 0 ≤ t := Real.sqrt_nonneg _
  have hq : 2 < sqrtUp^2 := by norm_num [sqrtUp]
  have hu : t ≤ sqrtUp := le_of_sq_le_sq (ht.le.trans hq.le) (by norm_num [sqrtUp])
  have h4 : 0 ≤ 4*β*R := by positivity
  have hsmall : 4*β*R ≤ t*c := by
    apply (sq_le_sq₀ h4 (by positivity)).mp
    rwa [mul_pow t, ht]
  let u := t*(a+b)/2
  have htu : t*u = a+b := by unfold u; rw [← mul_div_assoc, ← mul_assoc, ← sq, ht]; ring
  have hsq : u^2 = (a+b)^2/2 := by unfold u; rw [div_pow, mul_pow, ht]; ring
  have hlow : -R ≤ u := by
    rw [neg_le]
    apply le_of_sq_le_sq _ hR.le
    rw [neg_sq, hsq]
    nlinarith [sq_nonneg (a-b)]
  have hpos : 0 ≤ (u+R)*(t*c-2*β*(R-u)) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg hb.le (show 0 ≤ u+R by linarith)]
  have id : c*(a+b) + α*(a^2+b^2) + 2*β*a*b - ((α+β)*R^2 - t*c*R) =
      (u+R)*(t*c-2*β*(R-u)) := by
    linear_combination (α-β)*he - c*htu - 2*β*hsq
  have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hc.le) hR.le
  linarith only [id, hpos, ht']

private theorem lower {d : Schur} {a : ℝ} (h : Matches (singleRow I z) d)
    (hR : 0 < R) (hc : 0 < value d.c) (hb : 0 < value d.b)
    (hs : (4*value d.b*R)^2 ≤ 2*(value d.c)^2)
    (hl : a ≤ (value d.a + value d.b)*R^2 - sqrtUp*value d.c*R - q.b*R)
    (hr : Bound R W (fun x w => spin I z x w - lead (singleRow I z) x) q)
    (x : E 2) (hx : ‖x‖ = R) (w : E 4) (hw : ‖w‖ ≤ W) :
    a ≤ angle (singles I) x (center z x + w) := by
  have hmain : (value d.a + value d.b)*R^2 - sqrtUp*value d.c*R ≤
      ⟪lead (singleRow I z) x,x⟫_ℝ := by
    rw [sym_form h]
    exact quadratic_min hc hb hR hs _ _ ((norm2 x).symm.trans (congrArg (· ^ 2) hx))
  have he := neg_le_of_abs_le ((abs_real_inner_le_norm _ x).trans
    (mul_le_mul (hr.val hx.le hw) hx.le (norm_nonneg _) ((norm_nonneg _).trans (hr.val hx.le hw))))
  rw [inner_sub_left] at he
  change a ≤ ⟪spin I z x w,x⟫_ℝ
  linarith only [hl, hmain, he]

private theorem angle_lip {L : ℝ}
    (ht : Bound R W (step I z) p) (hk : p.dw < 1)
    (hs : Bound R W (spin I z) q) (hn : 0 ≤ q.dw)
    (hl : q.b + R * (q.dx + q.dw * p.dx / (1-p.dw)) ≤ L)
    {x u : E 2} {w v : E 4} (hx : ‖x‖ ≤ R) (hw : ‖w‖ ≤ W) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ W)
    (ew : step I z x w = w) (ev : step I z u v = v) :
    |angle (singles I) x (center z x + w) - angle (singles I) u (center z u + v)| ≤
      L * dist x u := by
  have hwv := diff_fix I z ht hk hx hw hu hv ew ev
  have hd := (hs.diff hx hw hu hv).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwv hn))
  change |⟪spin I z x w,x⟫_ℝ - ⟪spin I z u v,u⟫_ℝ| ≤ _
  rw [show ⟪spin I z x w,x⟫_ℝ - ⟪spin I z u v,u⟫_ℝ =
      ⟪spin I z x w,x-u⟫_ℝ + ⟪spin I z x w - spin I z u v,u⟫_ℝ by
        rw [inner_sub_left, inner_sub_right]; ring, dist_eq_norm]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (hs.val hx hw) (norm_nonneg _)))
    ((abs_real_inner_le_norm ..).trans (mul_le_mul hd hu (norm_nonneg _)
      ((norm_nonneg _).trans hd)))).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hl (norm_nonneg _))


private def Conditions (t s : Caps) (d : Schur) (R W a L : ℝ) : Prop :=
  let p := totalSize t R W
  let q := totalSize s R W
  0 < R ∧ 0 ≤ W ∧ p.b ≤ W ∧ 0 ≤ p.dw ∧ p.dw < 1 ∧ 0 ≤ q.dw ∧
  0 < value d.c ∧ 0 < value d.b ∧ value d.b < value d.a ∧
  (4*value d.b*R)^2 ≤ 2*(value d.c)^2 ∧
  a ≤ (value d.a + value d.b)*R^2 - sqrtUp*value d.c*R - (remSize s R W).b*R ∧
  q.b + R * (q.dx + q.dw * p.dx / (1-p.dw)) ≤ L

private theorem close_circle {r a L : ℝ} {t s : Caps} {d : Schur}
    (un : Unique I R r) (hp : Function.Bijective (linMap unitQ z.p))
    (hc : ∀ x : E 2, ‖x‖ ≤ R → closedBall (center z x) W ⊆ closedBall (0 : E 4) r)
    (ct : Checked (stepRow I z) t) (cs : Checked (singleRow I z) s)
    (hsym : Matches (singleRow I z) d) (cond : Conditions t s d R W a L) :
    CircleNet I R r a ∧ CircleLip I R r L := by
  obtain ⟨hR,hW,hm,hn,hk,hw,hc₀,hb,_,hsmall,hangle,hl⟩ := cond
  have ht := (checked_bounds (R := R) (W := W) (F := step I z) ct (step_eval I z)).1
  obtain ⟨hs,hr⟩ := checked_bounds (R := R) (W := W) (F := spin I z) cs (single_eval I z)
  have recover {x : E 2} (hx : ‖x‖ ≤ R) {y : E 4} (hy : ‖y‖ ≤ r) :=
    tube I z un hp hc ht hW hm hn hk hx hy
  have all_angles (x : E 2) (hx : x ∈ sphere (0 : E 2) R)
      (y : E 4) (hy : y ∈ closedBall (0 : E 4) r) (ey : doubles I (x,y) = 0) :
      a ≤ angle (singles I) x y := by
    have he : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    obtain ⟨w,hw',rfl,_⟩ := recover he.le (by simpa using hy : ‖y‖ ≤ r) ey
    exact lower I z hsym hR hc₀ hb hsmall hangle hr x he w hw'
  have mem : ∀ i, nodes R i ∈ sphere (0 : E 2) R := by
    intro i
    unfold nodes
    exact point_mem hR _ _
  refine ⟨⟨nodes R,mem,cover hR,fun i => all_angles _ (mem i)⟩,?_⟩
  intro x hx u hu y hy v hv ey ev
  have hx' := (mem_sphere_zero_iff_norm.mp hx).le
  have hu' := (mem_sphere_zero_iff_norm.mp hu).le
  obtain ⟨w,hw',rfl,ew⟩ := recover hx' (by simpa using hy : ‖y‖ ≤ r) ey
  obtain ⟨w',hv',rfl,ew'⟩ := recover hu' (by simpa using hv : ‖v‖ ≤ r) ev
  exact angle_lip I z ht hk hs hw hl hx' hw' hu' hv' ew ew'

private theorem full {r : ℝ} (root : CoupledRoot (singles I) (doubles I) R r) :
    ∃ x ∈ ball (0 : E 2) R, ∃ y ∈ closedBall (0 : E 4) r,
      beh2Poly6 I (joinAmp (x,y)) = 0 ∧ beh2CCSD I (lift (joinAmp (x,y))) = 0 := by
  obtain ⟨x,hx,y,hy,hs,hd⟩ := root
  have h : beh2Poly6 I (joinAmp (x,y)) = 0 := by
    have h₁ (i : Fin 2) := congrArg (fun v : E 2 => v i) hs
    have h₂ (i : Fin 4) := congrArg (fun v : E 4 => v i) hd
    ext i
    fin_cases i
    · exact h₁ 0
    · exact h₁ 1
    · exact h₂ 0
    · exact h₂ 1
    · exact h₂ 2
    · exact h₂ 3
  exact ⟨x,hx,y,hy,h,beh2_lift_zero I h⟩


private def schur270 : Schur :=
  ⟨770413056545953328800000000000000000000,
   574991500070682047974000000000000000000000,
   31175922717205818213000000000000000000000⟩

private theorem conditions270 : Conditions T270 s270 schur270 (2/1000) (3/1000000)
    (1/10000000) (6/1000) := by
  norm_num [Conditions, totalSize, remSize, constSize, xs, ws, bs, Size.prodBy, Size.add,
    Size.scaleBy, cap, grid, value, den, scale, unitQ, sqrtUp, T270, s270, schur270]

private theorem circle270 :
    CircleNet z270.mo (2/1000) (4/10) (1/10000000) ∧
    CircleLip z270.mo (2/1000) (4/10) (6/1000) := by
  refine close_circle z270.mo shift270 ?_ ?_ ?_ T270_ok s270_ok ?_ conditions270
  · refine unique_of_inner z270.mo (r' := 8/10) ?_ ?_ ?_ ?_ ?_ ?_ z270.inner
    all_goals norm_num [decimal, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]
  · exact invertible shift270 ![
    ![9553558593, 545810190, 971105730, 0],
    ![600008090, 10374985685, 0, 982765959],
    ![1046227176, 0, 1373066322, 633229091],
    ![0, 907644512, 579031191, 2897362791]] (by decide +kernel)
  · exact inside shift270 (a := 27271410024895) (b := 20766359516064)
      (by decide +kernel) (by decide +kernel) (by norm_num [cap, grid])
  · unfold Matches
    decide +kernel

theorem z270_circle_net : CircleNet z270.mo (2/1000) (4/10) (1/10000000) :=
  circle270.1

theorem z270_circle_lip : CircleLip z270.mo (2/1000) (4/10) (6/1000) :=
  circle270.2

theorem z270_coupled_root_unconditional :
    CoupledRoot (singles z270.mo) (doubles z270.mo) (2/1000) (4/10) :=
  z270.nested z270_circle_net z270_circle_lip

theorem z270_full_ccsd_root_unconditional :
    ∃ x ∈ ball (0 : E 2) (2/1000), ∃ y ∈ closedBall (0 : E 4) (4/10),
      beh2Poly6 z270.mo (joinAmp (x,y)) = 0 ∧
      beh2CCSD z270.mo (lift (joinAmp (x,y))) = 0 :=
  full z270.mo z270_coupled_root_unconditional

private def schur274 : Schur :=
  ⟨2686562267984018513400000000000000000000,
   583509458806170772942800000000000000000000,
   30214452002013523866000000000000000000000⟩

private theorem conditions274 : Conditions T274 s274 schur274 (7/1000) (4/100000)
    (15/10000000) (26/1000) := by
  norm_num [Conditions, totalSize, remSize, constSize, xs, ws, bs, Size.prodBy, Size.add,
    Size.scaleBy, cap, grid, value, den, scale, unitQ, sqrtUp, T274, s274, schur274]

private theorem circle274 :
    CircleNet z274.mo (7/1000) (65/100) (15/10000000) ∧
    CircleLip z274.mo (7/1000) (65/100) (26/1000) := by
  refine close_circle z274.mo shift274 ?_ ?_ ?_ T274_ok s274_ok ?_ conditions274
  · refine unique_of_inner z274.mo (r' := 9/10) ?_ ?_ ?_ ?_ ?_ ?_ z274.inner
    all_goals norm_num [decimal, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]
  · exact invertible shift274 ![
    ![9667333925, 542674393, 944098682, 0],
    ![612126582, 10507801106, 0, 959558188],
    ![1037379493, 0, 1242004546, 651993120],
    ![0, 866277377, 582540931, 2784528072]] (by decide +kernel)
  · exact inside shift274 (a := 32977672151365) (b := 23905977807133)
      (by decide +kernel) (by decide +kernel) (by norm_num [cap, grid])
  · unfold Matches
    decide +kernel

theorem z274_circle_net : CircleNet z274.mo (7/1000) (65/100) (15/10000000) :=
  circle274.1

theorem z274_circle_lip : CircleLip z274.mo (7/1000) (65/100) (26/1000) :=
  circle274.2

theorem z274_coupled_root_unconditional :
    CoupledRoot (singles z274.mo) (doubles z274.mo) (7/1000) (65/100) :=
  z274.nested z274_circle_net z274_circle_lip

theorem z274_full_ccsd_root_unconditional :
    ∃ x ∈ ball (0 : E 2) (7/1000), ∃ y ∈ closedBall (0 : E 4) (65/100),
      beh2Poly6 z274.mo (joinAmp (x,y)) = 0 ∧
      beh2CCSD z274.mo (lift (joinAmp (x,y))) = 0 :=
  full z274.mo z274_coupled_root_unconditional

end W4_CoupledCluster.CCBeH2CoupledClosure
end
