import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Points

/-! The degree-four certificate is checked through its adjoint identity.
Multiplying a point by a ray gives a homogeneous coefficient of the gap.
Cancellation is tested for all fifteen entries before evaluating at real data.
The merge order speeds up grouping only. Its injectivity is never assumed. -/

open Finset
namespace FancherHorowitz.FixedWDAndSI1.N5

abbrev X := Fin 4 → ℝ

structure Mon where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Mon.plus (m n : Mon) : Mon := ⟨m.a+n.a,m.b+n.b,m.c+n.c,m.d+n.d⟩
def Mon.order (m : Mon) := 1000*m.a + 100*m.b + 10*m.c + m.d

structure Ray where
  mon : Mon
  es : List Edge

structure Term where
  mon : Mon
  w : Mix

structure Block where
  mon : Mon
  mat : Mat

def mzero : Mat := fun _ _ => 0
def mplus (A B : Mat) : Mat := fun i k => A i k + B i k

def contribution (c : Chart) (p : Pt) (e : Edge) (i : V) (k : K) : ℤ :=
  let z := p.mat e.1 k + if c.free k = e then p.mass else 0
  (if i = e.1 then z else 0) - (if i = e.2 then z else 0)

def coeff (c : Chart) (p : Pt) : List Edge → Mat
  | [] => mzero
  | e :: l => mplus (contribution c p e) (coeff c p l)

def block (c : Chart) (B : List Pt) (r : Ray) (t : Term) : Block :=
  ⟨r.mon.plus t.mon, coeff c (mix B t.w) r.es⟩

def interleave : ℕ → List Block → List Block → List Block
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if x.mon.order ≤ y.mon.order then x :: interleave n xs (y :: ys)
      else y :: interleave n (x :: xs) ys

theorem interleave_perm (n : ℕ) (xs ys : List Block) :
    (interleave n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => simp [interleave]
  | succ n ih =>
    cases xs with
    | nil => simp [interleave]
    | cons x xs =>
      cases ys with
      | nil => simp [interleave]
      | cons y ys =>
        rw [interleave]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans (List.perm_middle.symm)

def product (c : Chart) (B : List Pt) (ts : List Term) : List Ray → List Block
  | [] => []
  | r :: rs => interleave (ts.length * (rs.length + 1)) (ts.map (block c B r)) (product c B ts rs)

def vanishes (M : Mat) : Bool := decide (∀ i k, M i k = 0)

def cancel : List Block → Mon → Mat → Bool
  | [], _, A => vanishes A
  | b :: l, key, A =>
    if b.mon = key then cancel l key (mplus b.mat A)
    else vanishes A && cancel l b.mon b.mat

def verify (c : Chart) (B : List Pt) (rs : List Ray) (ts : List Term) : Bool :=
  (ts.all fun t => proper B t.w) && cancel (product c B ts rs) ⟨0,0,0,0⟩ mzero

noncomputable section
def Mon.eval (m : Mon) (x : X) : ℝ := x 0 ^ m.a * x 1 ^ m.b * x 2 ^ m.c * x 3 ^ m.d

theorem eval_plus (m n : Mon) (x : X) : (m.plus n).eval x = m.eval x * n.eval x := by
  simp only [Mon.eval, Mon.plus, pow_add]
  ring

def oneArc (e : Edge) (a b : V) : ℝ := if a = e.1 ∧ b = e.2 then 1 else 0

def flow : List Edge → V → V → ℝ
  | [] => 0
  | e :: l => oneArc e + flow l

def synth (x : X) : List Ray → V → V → ℝ
  | [] => 0
  | r :: rs => r.mon.eval x • flow r.es + synth x rs

variable (v : V → ℝ) (d : K → ℝ) (c : Chart)

def pairing (M : Mat) : ℝ := ∑ i, v i * ∑ k, (M i k : ℝ) * d k
def gap (q : V → V → ℝ) (p : Pt) := value (flowObservable v q) d (bias d c q v) p

theorem pairing_add (A B : Mat) :
    pairing v d (mplus A B) = pairing v d A + pairing v d B := by
  simp only [pairing, mplus, Int.cast_add, add_mul, sum_add_distrib, mul_add]

theorem gap_add (q q' : V → V → ℝ) (p : Pt) :
    gap v d c (q + q') p = gap v d c q p + gap v d c q' p := by
  simp only [gap, value, flowObservable, bias, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  ring

theorem gap_scale (a : ℝ) (q : V → V → ℝ) (p : Pt) :
    gap v d c (a • q) p = a * gap v d c q p := by
  simp only [gap, value, flowObservable, bias, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

theorem paired_edge (e : Edge) (p : Pt) :
    pairing v d (contribution c p e) = gap v d c (oneArc e) p := by
  have h (a : V) (z : K → ℤ) :
      (∑ i, v i * ∑ k, (↑(if i = a then z k else 0 : ℤ) : ℝ) * d k) =
        v a * ∑ k, (z k : ℝ) * d k := by
    rw [sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  unfold pairing contribution
  simp only [Int.cast_sub, sub_mul, sum_sub_distrib, mul_sub]
  rw [h, h]
  have hz : (∑ k, (↑(p.mat e.1 k + if c.free k = e then p.mass else 0) : ℝ) * d k) =
      (∑ k, (p.mat e.1 k : ℝ) * d k) + p.mass * liftData c d e := by
    simp only [Int.cast_add, add_mul, sum_add_distrib, liftData, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by split <;> simp
  rw [hz]
  simp [gap, value, flowObservable, oneArc, bias, ite_and, ite_mul]
  ring

theorem paired_flow (es : List Edge) (p : Pt) :
    pairing v d (coeff c p es) = gap v d c (flow es) p := by
  induction es with
  | nil => simp [flow, coeff, gap, value, bias, flowObservable, pairing, mzero]
  | cons e es ih => rw [flow, coeff, pairing_add, paired_edge, ih, gap_add]

variable (x : X) (B : List Pt)

def bval (a : Block) := a.mon.eval x * pairing v d a.mat

theorem product_eval (ts : List Term) (rs : List Ray) :
    ((product c B ts rs).map (bval v d x)).sum =
    (ts.map fun t => t.mon.eval x * gap v d c (synth x rs) (mix B t.w)).sum := by
  induction rs with
  | nil => simp [product, synth, gap, value, flowObservable, bias]
  | cons r rs ih =>
    rw [product, ((interleave_perm _ _ _).map _).sum_eq, List.map_append, List.sum_append, ih]
    simp only [List.map_map, Function.comp_def, bval, block, eval_plus, paired_flow,
      synth, gap_add, gap_scale, mul_add, List.sum_map_add]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    ring

private theorem pairing_zero {M : Mat} (h : vanishes M) : pairing v d M = 0 := by
  simp only [vanishes, decide_eq_true_eq] at h
  simp [pairing, h]

theorem cancel_eval (l : List Block) (key : Mon) (A : Mat) (h : cancel l key A) :
    (l.map (bval v d x)).sum + key.eval x * pairing v d A = 0 := by
  induction l generalizing key A with
  | nil => simp [pairing_zero v d (show vanishes A from h)]
  | cons a l ih =>
    rw [cancel] at h
    simp only [List.map_cons, List.sum_cons, bval]
    split at h
    · next he =>
      have h' := ih _ _ h
      rw [pairing_add, mul_add] at h'
      rw [he, add_comm (key.eval x * _), add_assoc]
      exact h'
    · obtain ⟨hz,hl⟩ := Bool.and_eq_true_iff.mp h
      rw [pairing_zero v d hz, mul_zero, add_zero, add_comm]
      exact ih _ _ hl

theorem winning (rs : List Ray) (ts : List Term) (hv : verify c B rs ts)
    (hx : ∀ j, 0 ≤ x j) (hpos : ∃ t ∈ ts, 0 < t.mon.eval x) :
    ¬ Loss (flowObservable v (synth x rs)) d (bias d c (synth x rs) v) B := by
  intro h
  obtain ⟨hw,hz⟩ := Bool.and_eq_true_iff.mp hv
  have h0 := cancel_eval v d x _ _ _ hz
  rw [product_eval] at h0
  let f (t : Term) := t.mon.eval x * gap v d c (synth x rs) (mix B t.w)
  have hz' : (ts.map f).sum = 0 := by simpa [pairing, mzero, f] using h0
  have hl (t) (ht : t ∈ ts) : gap v d c (synth x rs) (mix B t.w) < 0 :=
    loss_mix _ _ _ h _ (List.all_eq_true.mp hw t ht)
  have nonpos (t) (ht : t ∈ ts) : f t ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos _ (hl t ht).le
    unfold Mon.eval
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hx _) _))
      (pow_nonneg (hx _) _)) (pow_nonneg (hx _) _)
  obtain ⟨t,ht,hp⟩ := hpos
  have hn : f t < 0 := mul_neg_of_pos_of_neg hp (hl t ht)
  obtain ⟨l,r,he⟩ := List.append_of_mem ht
  have aux (l : List Term) (hh : ∀ s ∈ l, f s ≤ 0) : (l.map f).sum ≤ 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonpos (hh _ (by simp)) (ih fun s hs => hh s (by simp [hs]))
  apply (ne_of_lt (show (ts.map f).sum < 0 from ?_)) hz'
  rw [he, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  exact add_neg_of_nonpos_of_neg (aux l fun s hs => nonpos s (by simp [he,hs]))
    (add_neg_of_neg_of_nonpos hn (aux r fun s hs => nonpos s (by simp [he,hs])))

end
end FancherHorowitz.FixedWDAndSI1.N5
