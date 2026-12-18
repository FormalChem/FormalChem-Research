import Conjectures.CoupledCluster.CCIntervalNorm

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

namespace W4_CoupledCluster.CCH4
open CCIntervalNorm Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Differentiation under the finite Boys integral, including at zero. -/
theorem boys_smooth : ContDiff ℝ 1 boysF0 := by
  let f : ℝ → ℝ → ℝ := fun x t => Real.exp (-x*t^2)
  let g : ℝ → ℝ → ℝ := fun x t => (-1*t^2) * Real.exp (-x*t^2)
  have hd (x : ℝ) : HasDerivAt boysF0 (∫ t in (0:ℝ)..1, g x t) x := by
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
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu.le) (sq_nonneg _)))
        (by positivity)
    · refine .of_forall fun t _ u _ => ?_
      unfold g
      rw [mul_comm]
      exact (((hasDerivAt_id' u).neg.mul_const (t^2)).exp)
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv boysF0 = fun x => ∫ t in (0:ℝ)..1, g x t from funext fun x => (hd x).deriv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := g) (by unfold Function.uncurry g; fun_prop) continuous_const

/-- A scalar formula with its own interval extension. The validity check also
ensures real differentiability on a neighborhood, including interval endpoints. -/
structure G where
  val : ℝ → ℝ
  box : RatInterval → RatInterval
  ok : RatInterval → Bool
  sound : ∀ {I : RatInterval} {r : ℝ}, I.Mem r → ok I = true →
    (box I).Mem (val r) ∧ ContDiffAt ℝ 1 val r

namespace G

def lit (q : ℚ) : G := ⟨fun _ => q, fun _ => .point q, fun _ => true,
  fun _ _ => ⟨RatInterval.mem_point q, contDiffAt_const⟩⟩

def pi : G := ⟨fun _ => Real.pi, fun _ => .pi, fun _ => true,
  fun _ _ => ⟨RatInterval.mem_pi, contDiffAt_const⟩⟩

def radius : G := ⟨id, id, fun _ => true, fun h _ => ⟨h, contDiffAt_id⟩⟩

def plus (a b : G) : G where
  val r := a.val r + b.val r
  box I := (a.box I).add (b.box I)
  ok I := a.ok I && b.ok I
  sound hr h := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨RatInterval.mem_add (a.sound hr ha).1 (b.sound hr hb).1,
      (a.sound hr ha).2.add (b.sound hr hb).2⟩

def minus (a b : G) : G where
  val r := a.val r - b.val r
  box I := (a.box I).sub (b.box I)
  ok I := a.ok I && b.ok I
  sound hr h := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨RatInterval.mem_sub (a.sound hr ha).1 (b.sound hr hb).1,
      (a.sound hr ha).2.sub (b.sound hr hb).2⟩

def times (a b : G) : G where
  val r := a.val r * b.val r
  box I := (a.box I).mul (b.box I)
  ok I := a.ok I && b.ok I
  sound hr h := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨RatInterval.mem_mul (a.sound hr ha).1 (b.sound hr hb).1,
      (a.sound hr ha).2.mul (b.sound hr hb).2⟩

instance : Add G := ⟨plus⟩
instance : Sub G := ⟨minus⟩
instance : Mul G := ⟨times⟩

def root (a : G) : G where
  val r := Real.sqrt (a.val r)
  box I := if h : 0 < (a.box I).lo then (a.box I).sqrtGrid h.le 44 else .point 0
  ok I := a.ok I && decide (0 < (a.box I).lo)
  sound {I r} hr h := by
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    have hl := of_decide_eq_true hp
    obtain ⟨hx,hd⟩ := a.sound hr ha
    have h' : 0 < ((a.box I).lo : ℝ) := by exact_mod_cast hl
    rw [dite_eq_left hl]
    exact ⟨RatInterval.mem_sqrtGrid _ hx _, hd.sqrt (h'.trans_le hx.1).ne'⟩

def recip (a : G) : G where
  val r := (a.val r)⁻¹
  box I := if h : 0 < (a.box I).lo then (a.box I).inv (.inl h) else .point 0
  ok I := a.ok I && decide (0 < (a.box I).lo)
  sound {I r} hr h := by
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    have hl := of_decide_eq_true hp
    obtain ⟨hx,hd⟩ := a.sound hr ha
    have h' : 0 < ((a.box I).lo : ℝ) := by exact_mod_cast hl
    rw [dite_eq_left hl]
    exact ⟨RatInterval.mem_inv _ hx, hd.inv (h'.trans_le hx.1).ne'⟩

def decay (a : G) : G where
  val r := Real.exp (-a.val r)
  box I := if h : 0 ≤ (a.box I).lo then (a.box I).expNeg h 6 44 else .point 0
  ok I := a.ok I && decide (0 ≤ (a.box I).lo)
  sound hr h := by
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hx,hd⟩ := a.sound hr ha
    rw [dite_eq_left (of_decide_eq_true hp)]
    exact ⟨RatInterval.mem_expNeg _ hx _ _, hd.neg.exp⟩

def boys (a : G) : G where
  val r := boysF0 (a.val r)
  box I := if h : 0 ≤ (a.box I).lo then
    (boysF0Interval (a.box I) h (12 + 2 * ⌈(a.box I).hi⌉₊) 44).roundOut 44 else .point 0
  ok I := a.ok I && decide (0 ≤ (a.box I).lo)
  sound {I r} hr h := by
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hx,hd⟩ := a.sound hr ha
    rw [dite_eq_left (of_decide_eq_true hp)]
    exact ⟨RatInterval.mem_mono (RatInterval.subset_roundOut _ _)
      (mem_boysF0Interval _ hx _ _), boys_smooth.contDiffAt.comp r hd⟩

def total {n : ℕ} (f : Fin n → G) := Fin.foldr n (fun i t => f i + t) (lit 0)

@[simp] theorem total_val {n : ℕ} (f : Fin n → G) (r : ℝ) :
    (total f).val r = ∑ i, (f i).val r := by
  induction n with
  | zero => simp [total, lit]
  | succ n ih =>
    rw [total, Fin.foldr_succ, Fin.sum_univ_succ, ← ih]
    rfl

end G
open G

abbrev AO := Fin 4
abbrev Prim := Fin 3

def exponent : Prim → ℚ := ![3425250914/10^9,6239137298/10^10,1688554040/10^10]
def weight : Prim → ℚ := ![1543289673/10^10,5353281423/10^10,4446345422/10^10]

/-- Relative coordinates in units of the two side lengths, starting at bottom left. -/
def x : AO → ℚ := ![0,1,1,0]
def y : AO → ℚ := ![0,0,1,1]

def distSq (u v : ℚ) := lit (4*u^2) + lit (v^2) * (radius * radius)
def width (i j : Prim) := exponent i + exponent j
def reduced (i j : Prim) := exponent i * exponent j / width i j
def center (z : AO → ℚ) (a b : AO) (i j : Prim) :=
  (exponent i * z a + exponent j * z b) / width i j

/-- Normalized primitive product with the volume factor (π/p)^(3/2) absorbed.
Its dimensionless prefactor is (4αβ/p²)^(3/4). -/
def overlapTerm (a b : AO) (i j : Prim) :=
  let u := 4 * reduced i j / width i j
  lit (weight i * weight j) * (lit (u^3)).root.root *
    (lit (reduced i j) * distSq (x a-x b) (y a-y b)).decay

def potentialFactor (p : ℚ) := lit 2 * (lit p * pi.recip).root

def overlap (b : AO) :=
  total fun i => total fun j => overlapTerm 0 b i j

def kinetic (b : AO) :=
  total fun i => total fun j => overlapTerm 0 b i j * lit (reduced i j) *
    (lit 3 - lit (2*reduced i j) * distSq (x b) (y b))

def attraction (b : AO) :=
  total fun i => total fun j =>
    lit (-1) * overlapTerm 0 b i j * potentialFactor (width i j) *
      total fun c : AO => (lit (width i j) *
        distSq (center x 0 b i j-x c) (center y 0 b i j-y c)).boys

def eriTerm (b c d : AO) (i j k l : Prim) :=
  let p := width i j
  let q := width k l
  let w := p*q/(p+q)
  overlapTerm 0 b i j * overlapTerm c d k l * potentialFactor w *
    (lit w * distSq (center x 0 b i j - center x c d k l)
      (center y 0 b i j - center y c d k l)).boys

def repulsion (b c d : AO) :=
  total fun i => total fun j => total fun k => total fun l => eriTerm b c d i j k l


/-- The four vertices use cyclic order. The reflection group acts by xor. -/
def flip (a b : AO) : AO := Fin.ofNat 4 (a.val ^^^ b.val)

/-- Rows of the character table are in increasing RHF energy order. -/
def sign : AO → AO → ℤ :=
  ![![1,1,1,1], ![1,1,-1,-1], ![1,-1,-1,1], ![1,-1,1,-1]]

def χ (p a : AO) : ℝ := sign p a

theorem char_mul (p a b : AO) : χ p (flip a b) = χ p a * χ p b := by
  have h : ∀ i j k, sign i (flip j k) = sign i j * sign i k := by decide +kernel
  simp only [χ, h p a b, Int.cast_mul]

theorem orthogonality (p q : AO) :
    ∑ a, χ p a * χ q a = if p = q then 4 else 0 := by
  have h : ∀ i j, sign i 0 * sign j 0 + (sign i 1 * sign j 1 +
      (sign i 2 * sign j 2 + sign i 3 * sign j 3)) = if i = j then 4 else 0 := by
    decide +kernel
  simpa [χ, Fin.sum_univ_four, add_assoc] using congrArg (Int.cast : ℤ → ℝ) (h p q)

def eig (s : AO → ℝ) (p : AO) := ∑ a, χ p a * s a

/-- Eigenvector identity for every invariant one-particle operator. -/
theorem character_eigen (s : AO → ℝ) (p a : AO) :
    ∑ b, s (flip a b) * χ p b = χ p a * eig s p := by
  have hf : ∀ i j, flip i (flip i j) = j := by decide +kernel
  let e := Function.Involutive.toPerm (flip a) (hf a)
  rw [← Equiv.sum_comp e (fun b => s (flip a b) * χ p b), eig, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change s (flip a (flip a b)) * χ p (flip a b) = _
  rw [hf, char_mul]
  ring

def coeff (s : AO → ℝ) (p a : AO) := χ p a / (2 * Real.sqrt (eig s p))

def transform (s h : AO → ℝ) (p q : AO) :=
  ∑ a, coeff s p a * ∑ b, h (flip a b) * coeff s q b

theorem diagonal (s h : AO → ℝ) (p q : AO) :
    transform s h p q = if p = q then eig h p / (Real.sqrt (eig s p))^2 else 0 := by
  unfold transform coeff
  simp_rw [← mul_div_assoc, ← Finset.sum_div, character_eigen]
  have hx (a : AO) :
      χ p a / (2 * Real.sqrt (eig s p)) *
        (χ q a * eig h q / (2 * Real.sqrt (eig s q))) =
        χ p a * χ q a * eig h q / (4 * Real.sqrt (eig s p) * Real.sqrt (eig s q)) := by
    rw [div_mul_div_comm]
    congr 1 <;> ring
  simp_rw [hx, ← Finset.sum_div, ← Finset.sum_mul, orthogonality]
  by_cases hp : p = q
  · subst q
    simp only [ite_true, mul_assoc, sq]
    exact mul_div_mul_left _ _ (by norm_num)
  · simp [hp]

/-- Representatives of the orbits of four centers under pair symmetries
and simultaneous reflection of the four centers. -/
def representative : Fin 19 → AO × AO × AO :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),
    (0,2,3),(0,3,3),(1,0,1),(1,0,2),(1,0,3),(1,2,3),(2,0,2),(2,0,3),
    (2,1,3),(3,0,3),(3,1,2)]

def repKey (b c d : AO) : Fin 19 :=
  let row : AO → AO → AO → Fin 19 :=
    ![![![0,1,2,3],![1,4,5,6],![2,5,7,8],![3,6,8,9]],
      ![![1,10,11,12],![10,1,12,11],![11,12,8,13],![12,11,13,8]],
      ![![2,11,14,15],![11,6,15,16],![14,15,2,11],![15,16,11,6]],
      ![![3,12,15,17],![12,5,18,15],![15,18,5,12],![17,15,12,3]]]
  row b c d

def key4 (a b c d : AO) := repKey (flip a b) (flip a c) (flip a d)

theorem key_symmetries : ∀ a b c d, key4 a b c d = key4 b a c d ∧
    key4 a b c d = key4 c d a b ∧
    (∀ u, key4 (flip u a) (flip u b) (flip u c) (flip u d) = key4 a b c d) := by
  decide +kernel

theorem key_represented : ∀ b c d,
    let r := representative (repKey b c d)
    (r = (b,c,d) ∨ r = (b,d,c) ∨ r = (b,flip b c,flip b d) ∨
      r = (b,flip b d,flip b c) ∨ r = (flip c d,c,flip c b) ∨
      r = (flip c d,flip c b,c) ∨ r = (flip d c,d,flip d b) ∨
      r = (flip d c,flip d b,d)) := by
  decide +kernel

/-- Slots 0–3 are S, 4–7 are T, 8–11 are V, and 12–30 are ERIs. -/
def ao (i : Fin 31) : G :=
  let b := Fin.ofNat 4 i.val
  if i.val < 4 then overlap b else if i.val < 8 then kinetic b else
  if i.val < 12 then attraction b else
    let v := representative (Fin.ofNat 19 (i.val - 12))
    repulsion v.1 v.2.1 v.2.2

abbrev Table := Fin 31 → G

def sRow (z : Table) (a : AO) := z (Fin.ofNat 31 a.val)
def coreRow (z : Table) (a : AO) :=
  z (Fin.ofNat 31 (4 + a.val)) + z (Fin.ofNat 31 (8 + a.val))
def coulomb (z : Table) (a b c d : AO) := z (Fin.ofNat 31 (12 + (key4 a b c d).val))
def walsh (f : AO → G) (p : AO) := total fun a => lit (sign p a) * f a
def lambda (z : Table) := walsh (sRow z)

theorem walsh_val (f : AO → G) (p : AO) (r : ℝ) :
    (walsh f p).val r = eig (fun a => (f a).val r) p := by
  rw [walsh, total_val]
  simp [eig, χ, HMul.hMul, Mul.mul, times, lit]

def density (r : ℝ) (a b : AO) : ℝ :=
  let s := fun d => (sRow ao d).val r
  coeff s 0 a * coeff s 0 b + coeff s 1 a * coeff s 1 b

def fockEntry (r : ℝ) (a b : AO) :=
  (coreRow ao (flip a b)).val r + ∑ c, ∑ d, density r c d *
    (2 * (coulomb ao a b c d).val r - (coulomb ao a c b d).val r)

theorem fock_invariant (r : ℝ) (a b u : AO) :
    fockEntry r (flip u a) (flip u b) = fockEntry r a b := by
  have hf : ∀ i j, flip i (flip i j) = j := by decide +kernel
  have hg : ∀ i j k, flip (flip i j) (flip i k) = flip j k := by decide +kernel
  have hs (p : AO) : χ p u * χ p u = 1 := by
    have hu : ∀ i j, sign i j * sign i j = 1 := by decide +kernel
    unfold χ
    exact_mod_cast hu p u
  have hc (s : AO → ℝ) (p c d : AO) : coeff s p (flip u c) * coeff s p (flip u d) =
      coeff s p c * coeff s p d := by
    simp only [coeff, char_mul, div_mul_div_comm]
    rw [mul_mul_mul_comm, hs, one_mul]
  have hv (i j k l : AO) : coulomb ao (flip u i) (flip u j) (flip u k) (flip u l) =
      coulomb ao i j k l := by unfold coulomb; rw [← (key_symmetries i j k l).2.2 u]
  let e := Function.Involutive.toPerm (flip u) (hf u)
  unfold fockEntry
  rw [hg]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro c
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro d
  have he (i : AO) : i = flip u (e.symm i) := (e.apply_symm_apply i).symm
  conv_lhs => rw [he c, he d]
  simp only [density, hc, hv]

theorem overlap_orthonormal (r : ℝ) (p q : AO) (hp : 0 < (lambda ao p).val r) :
    let s := fun d => (sRow ao d).val r
    transform s s p q = if p = q then 1 else 0 := by
  rw [lambda, walsh_val] at hp
  simp only [diagonal, Real.sq_sqrt hp.le, div_self hp.ne']

theorem fock_diagonal (r : ℝ) (p q : AO) (hpq : p ≠ q) :
    let s := fun d => (sRow ao d).val r
    ∑ a, coeff s p a * ∑ b, fockEntry r a b * coeff s q b = 0 := by
  have h (a b : AO) : fockEntry r a b = fockEntry r 0 (flip a b) := by
    have ha : ∀ i, flip i i = 0 := by decide +kernel
    simpa only [ha a] using (fock_invariant r a b a).symm
  dsimp only
  refine Eq.trans ?_ ((diagonal (fun d => (sRow ao d).val r) (fockEntry r 0) p q).trans (ite_eq_right hpq))
  unfold transform
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h a b]

def atThree (g : G) (a b : ℚ) : Bool :=
  let I := RatInterval.point 3
  g.ok I && decide (a ≤ (g.box I).lo) && decide ((g.box I).hi ≤ b)


/-- In the four-center transform, summation over the first center gives
the character selection rule and cancels four of the sixteen normalization units. -/
def moERI (z : Table) (p q u v : AO) : G :=
  if flip p q = flip u v then
    let sf := (lambda z p).root * (lambda z q).root *
      (lambda z u).root * (lambda z v).root
    lit (1/4) * sf.recip *
      total fun b => total fun c => total fun d =>
        lit ((sign q b * sign u c * sign v d : ℤ) : ℚ) * coulomb z 0 b c d
  else lit 0

def moOne (z : Table) (p : AO) : G := walsh (coreRow z) p * (lambda z p).recip

def spatial (p : ℕ) := Fin.ofNat 4 (p/2)

def direct (z : Table) (p q u v : ℕ) : G :=
  if p%2 = u%2 ∧ q%2 = v%2 then
    moERI z (spatial p) (spatial u) (spatial q) (spatial v)
  else lit 0

def antisym (z : Table) (p q u v : ℕ) : G := direct z p q u v - direct z p q v u

/-- Increasing spin orbitals numbered α₀, β₀, α₁, β₁, … . The sign relates
the sorted determinant to its signed excitation of the reference. -/
structure Det where
  phase : ℤ
  occ : List ℕ

def ref : Det := ⟨1,[0,1,2,3]⟩
def quad : Det := ⟨1,[4,5,6,7]⟩
def active : Fin 10 → Det :=
  ![⟨1,[2,3,4,5]⟩,⟨1,[2,3,6,7]⟩,⟨-1,[1,3,4,6]⟩,⟨1,[1,2,4,7]⟩,
    ⟨1,[1,2,5,6]⟩,⟨1,[0,3,4,7]⟩,⟨1,[0,3,5,6]⟩,⟨-1,[0,2,5,7]⟩,
    ⟨1,[0,1,4,5]⟩,⟨1,[0,1,6,7]⟩]

/-- Eight singles, eight remaining doubles, eight triples. -/
def rest : Fin 24 → Det :=
  ![⟨-1,[1,2,3,4]⟩,⟨-1,[1,2,3,6]⟩,⟨1,[0,2,3,5]⟩,⟨1,[0,2,3,7]⟩,
    ⟨-1,[0,1,3,4]⟩,⟨-1,[0,1,3,6]⟩,⟨1,[0,1,2,5]⟩,⟨1,[0,1,2,7]⟩,
    ⟨1,[2,3,4,7]⟩,⟨1,[2,3,5,6]⟩,⟨1,[1,2,4,5]⟩,⟨1,[1,2,6,7]⟩,
    ⟨1,[0,3,4,5]⟩,⟨1,[0,3,6,7]⟩,⟨1,[0,1,4,7]⟩,⟨1,[0,1,5,6]⟩,
    ⟨1,[0,4,5,7]⟩,⟨1,[0,5,6,7]⟩,⟨1,[1,4,5,6]⟩,⟨1,[1,4,6,7]⟩,
    ⟨1,[2,4,5,7]⟩,⟨1,[2,5,6,7]⟩,⟨1,[3,4,5,6]⟩,⟨1,[3,4,6,7]⟩]

def irrep (d : Det) := d.occ.foldr (fun p r => (p/2) ^^^ r) 0
def spinDown (d : Det) := d.occ.foldr (fun p r => p%2 + r) 0
def rank (d : Det) := (d.occ.filter (· ≥ 4)).length

theorem sectors : (∀ i, irrep (active i) = 0 ∧ spinDown (active i) = 2 ∧ rank (active i) = 2) ∧
    (∀ i, irrep (rest i) ≠ 0 ∧ spinDown (rest i) = 2 ∧ rank (rest i) = i.val / 8 + 1) ∧
    irrep ref = 0 ∧ irrep quad = 0 ∧ spinDown ref = 2 ∧ spinDown quad = 2 := by
  decide +kernel

def differences (s t : List ℕ) := s.filter (fun x => x ∉ t)
def crossings (s t : List ℕ) :=
  (differences s t).foldr (fun p k => s.idxOf p + k) 0

def phase (a b : Det) : ℤ :=
  a.phase * b.phase * (-1)^(crossings a.occ b.occ + crossings b.occ a.occ)

def sumList (l : List ℕ) (f : ℕ → G) := l.foldr (fun i t => f i + t) (lit 0)

def energy (z : Table) (a : Det) : G :=
  sumList a.occ fun p => moOne z (spatial p) +
    sumList (a.occ.filter (p < ·)) fun q => antisym z p q p q

/-- Slater–Condon entries. A one-orbital replacement always changes spin
or character in this four-orbital space. -/
def hamiltonian (z : Table) (a b : Det) : G :=
  if irrep a = irrep b ∧ spinDown a = spinDown b then
    match differences a.occ b.occ, differences b.occ a.occ with
    | [], [] => energy z a
    | [p,q], [u,v] => lit (phase a b) * antisym z p q u v
    | _, _ => lit 0
  else lit 0

theorem forbidden_entries (z : Table) (i : Fin 24) (j : Fin 10) :
    hamiltonian z (rest i) ref = lit 0 ∧ hamiltonian z (rest i) quad = lit 0 ∧
      hamiltonian z (rest i) (active j) = lit 0 := by
  have hi := (sectors.2.1 i).1
  have hj := (sectors.1 j).1
  simp only [hamiltonian, hj, sectors.2.2.1, sectors.2.2.2.1, hi, false_and, ite_false,
    and_self]

def source (z : Table) (i : Fin 10) := hamiltonian z (active i) ref
def coupling (z : Table) (i : Fin 10) := hamiltonian z (active i) quad
def linear (z : Table) (i j : Fin 10) :=
  hamiltonian z (active i) (active j) - if i = j then energy z ref else lit 0

/-- Matrix element of the signed excitation for a determinant D between B and A. -/
def excitation (D A B : Det) : ℤ :=
  if differences B.occ A.occ = differences ref.occ D.occ ∧
     differences A.occ B.occ = differences D.occ ref.occ then phase A B else 0

theorem exterior_product : ∀ i j, excitation (active i) quad (active j) =
    if i = j.rev then 1 else 0 := by decide +kernel

theorem excitation_reference : (∀ i, excitation (active i) (active i) ref = 1) ∧
    (∀ i : Fin 16, excitation (rest (i.castLE (by decide))) (rest (i.castLE (by decide))) ref = 1) := by
  decide +kernel


def centerAO : Fin 31 → ℤ :=
  ![10000000001,4627776938,1383930427,2261896445,7600318800,910726454,
    -87157164,32040923,-23239944201,-10102995353,-2907109545,-4617267244,
    7746059443,2831774447,664102337,1183248292,4594500709,851611488,
    620088688,2760349011,1432658313,3284291905,1351541359,306251519,
    477244215,683544823,100289344,155184793,98653571,284932880,207055163]

def aoWindow (i : Fin 31) : RatInterval :=
  ⟨((centerAO i : ℚ) - 10)/10000000000, ((centerAO i : ℚ) + 10)/10000000000, by linarith⟩

def checkAO (i : Fin 31) := atThree (ao i) (aoWindow i).lo (aoWindow i).hi

theorem atThree_sound (g : G) (I : RatInterval) (h : atThree g I.lo I.hi = true) :
    I.Mem (g.val 3) ∧ ContDiffAt ℝ 1 g.val 3 := by
  simp only [atThree, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  have hm : (RatInterval.point 3).Mem (3:ℝ) := by simp [RatInterval.Mem, RatInterval.point]
  obtain ⟨hI,hd⟩ := g.sound hm h.1.1
  exact ⟨RatInterval.mem_mono ⟨h.1.2,h.2⟩ hI,hd⟩

def AOEnclosed : Prop := ∀ i, (aoWindow i).Mem ((ao i).val 3) ∧ ContDiffAt ℝ 1 (ao i).val 3

theorem ao_enclosures_of_checks (h : ∀ i, checkAO i = true) : AOEnclosed :=
  fun i => atThree_sound (ao i) (aoWindow i) (h i)

def pinned (h : AOEnclosed) : Table := fun i =>
  ⟨(ao i).val, fun _ => aoWindow i, fun I => decide (3 ≤ I.lo ∧ I.hi ≤ 3), by
    intro I r hr hc
    obtain ⟨hl,hu⟩ := of_decide_eq_true hc
    have hl' : (3:ℝ) ≤ I.lo := by exact_mod_cast hl
    have hu' : (I.hi:ℝ) ≤ 3 := by exact_mod_cast hu
    have he := le_antisymm (hr.2.trans hu') (hl'.trans hr.1)
    rw [he]
    exact h i⟩

set_option maxHeartbeats 6000000 in
theorem one_electron_three : ∀ j : Fin 12, checkAO (j.castLE (by decide)) = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem two_electron_three : ∀ j : Fin 19, checkAO (Fin.ofNat 31 (12+j.val)) = true := by
  decide +kernel

theorem all_three : AOEnclosed := by
  apply ao_enclosures_of_checks
  intro j
  by_cases h : j.val < 12
  · exact one_electron_three ⟨j.val,h⟩
  · let i : Fin 19 := ⟨j.val - 12, by omega⟩
    have hji : Fin.ofNat 31 (12+i.val) = j := by
      ext
      change (12+(j.val-12)) % 31 = j.val
      rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt j.isLt]
    rw [← hji]
    exact two_electron_three i

end
end W4_CoupledCluster.CCH4
