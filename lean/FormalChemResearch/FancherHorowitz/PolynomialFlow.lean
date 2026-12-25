module

public import FormalChemResearch.FancherHorowitz.ExposedPoints

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset
abbrev X := Fin 4 → ℝ
structure Mon where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Mon.plus (x y : Mon) := Mon.mk (x.a+y.a) (x.b+y.b) (x.c+y.c) (x.d+y.d)
def Mon.order (x : Mon) := ((x.a*10+x.b)*10+x.c)*10+x.d
structure Ray where
  mon : Mon
  es : List Edge
structure Term where
  mon : Mon
  w : Mix
structure Block where
  mon : Mon
  mat : Mat

def mzero : Mat := 0
def mplus (x y : Mat) := fun a k => x a k + y a k
def contribution (c : Chart) (p : Pt) (e : Edge) :=
  fun i k =>
    let t := p.mat e.fst k + if c.free k = e then p.mass else 0
    (if i = e.fst then t else 0) - (if i = e.snd then t else 0)
def coeff (c : Chart) (p : Pt) : List Edge → Mat
  | [] => mzero
  | a :: xs => mplus (contribution c p a) (coeff c p xs)
def block (c : Chart) (xs : List Pt) (r : Ray) (t : Term) :=
  Block.mk (r.mon.plus t.mon) (coeff c (mix xs t.w) r.es)

def interleave (fuel : ℕ) (as bs : List Block) : List Block :=
  match fuel, as, bs with
  | 0, _, _ => as ++ bs
  | _+1, [], _ => bs
  | _+1, _, [] => as
  | k+1, a::u, b::v => if a.mon.order ≤ b.mon.order then a :: interleave k u (b::v)
    else b :: interleave k (a::u) v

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

def product (c : Chart) (xs : List Pt) (ts : List Term) : List Ray → List Block
  | [] => []
  | r::rs => interleave ((rs.length+1)*ts.length) (List.map (block c xs r) ts) (product c xs ts rs)

def vanishes (x : Mat) := decide (∀ i j, x i j = 0)
def cancel (l : List Block) (key : Mon) (acc : Mat) : Bool :=
  match l with
  | [] => vanishes acc
  | t :: ts => if t.mon = key then cancel ts key (mplus t.mat acc)
    else vanishes acc && cancel ts t.mon t.mat
def verify (c : Chart) (xs : List Pt) (r : List Ray) (t : List Term) :=
  t.all (fun a => proper xs a.w) && cancel (product c xs t r) (Mon.mk 0 0 0 0) mzero

noncomputable section
def Mon.eval (m : Mon) := fun x : X => x 0 ^ m.a * x 1 ^ m.b * x 2 ^ m.c * x 3 ^ m.d

theorem eval_plus (m n : Mon) (x : X) : (m.plus n).eval x = m.eval x * n.eval x := by
  simp only [Mon.eval, Mon.plus, pow_add]
  ring

def oneArc (e : Edge) := fun i j => if i = e.fst ∧ j = e.snd then (1 : ℝ) else 0
def flow : List Edge → V → V → ℝ
  | [] => 0
  | a::t => oneArc a + flow t
def synth (x : X) : List Ray → V → V → ℝ
  | [] => 0
  | t::l => t.mon.eval x • flow t.es + synth x l

variable (v : V → ℝ) (d : K → ℝ) (c : Chart)
def pairing (z : Mat) := ∑ a, v a * ∑ j, (z a j : ℝ) * d j
def gap (q : V → V → ℝ) := fun p => value (drift v q) d (bias d c q v) p

theorem pairing_add (A B : Mat) :
    pairing v d (mplus A B) = pairing v d A + pairing v d B := by
  simp only [pairing, mplus, Int.cast_add, add_mul, sum_add_distrib, mul_add]

theorem gap_add (q q' : V → V → ℝ) (p : Pt) :
    gap v d c (q + q') p = gap v d c q p + gap v d c q' p := by
  simp only [gap, value, drift, bias, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  ring

theorem gap_scale (a : ℝ) (q : V → V → ℝ) (p : Pt) :
    gap v d c (a • q) p = a * gap v d c q p := by
  simp only [gap, value, drift, bias, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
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
  simp [gap, value, drift, oneArc, bias, ite_and, ite_mul]
  ring

theorem paired_flow (es : List Edge) (p : Pt) :
    pairing v d (coeff c p es) = gap v d c (flow es) p := by
  induction es with
  | nil => simp [flow, coeff, gap, value, bias, drift, pairing, mzero]
  | cons e es ih => rw [flow, coeff, pairing_add, paired_edge, ih, gap_add]

variable (x : X) (B : List Pt)

def bval := fun t : Block => t.mon.eval x * pairing v d t.mat

theorem product_eval (ts : List Term) (rs : List Ray) :
    ((product c B ts rs).map (bval v d x)).sum =
    (ts.map fun t => t.mon.eval x * gap v d c (synth x rs) (mix B t.w)).sum := by
  induction rs with
  | nil => simp [product, synth, gap, value, drift, bias]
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
    ¬ Loss (drift v (synth x rs)) d (bias d c (synth x rs) v) B := by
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

def tuple4 {α : Type} (i j k l : α) : Fin 4 → α := ![i,j,k,l]
def Mon.active (m : Mon) (s : Fin 4 → Bool) :=
  (m.a == 0 || s 0) && (m.b == 0 || s 1) && (m.c == 0 || s 2) && (m.d == 0 || s 3)
def listed (l : List Edge) (r : List Ray) := r.all (fun t => t.es.all l.contains)
def covers (l : List Edge) (r : List Ray) (ts : List Term) :=
  decide (∀ i j k m : Bool, let z := tuple4 i j k m
    l.all (fun e => r.any (fun t => t.mon.active z && t.es.contains e)) →
      ts.any (fun t => t.mon.active z))
def keys (a : Edge) : List Ray → List Mon
  | [] => []
  | t::l => List.replicate (List.count a t.es) t.mon ++ keys a l
noncomputable section
def total (w : V → V → ℝ) : List Edge → ℝ
  | [] => 0
  | a::l => w a.fst a.snd + total w l

theorem balance {es : List Edge} {q : V → V → ℝ}
    (hq : Balanced (graph es) q) (hn : es.Nodup) (i : V) :
    total q (es.filter fun e => e.1 == i) = total q (es.filter fun e => e.2 == i) := by
  have aux (f : Edge → V) : total q (es.filter fun e => f e == i) =
      ∑ a, ∑ b, if f (a,b) = i then q a b else 0 := by
    let g (e : Edge) := if f e = i then q e.1 e.2 else 0
    have hh : total q (es.filter fun e => f e == i) = (es.map g).sum := by
      clear hn hq
      induction es with
      | nil => rfl
      | cons e es ih =>
        by_cases h : f e = i <;> simp [h,g,total,ih]
    rw [hh, ← List.sum_toFinset _ hn, ← Fintype.sum_prod_type' (fun a b =>
      if f (a,b) = i then q a b else 0)]
    apply sum_subset (subset_univ _)
    rintro ⟨a,b⟩ _ he
    simp [hq.support a b (fun h => he (List.mem_toFinset.mpr h))]
  rw [aux Prod.fst, aux Prod.snd]
  conv_lhs => rw [sum_comm]
  simp [hq.balance]

def evalKeys (x : X) : List Mon → ℝ
  | [] => 0
  | t::l => t.eval x + evalKeys x l
def Fits (q : V → V → ℝ) (x : X) (r : List Ray) : List Edge → Prop
  | [] => True
  | a::l => q a.fst a.snd = evalKeys x (keys a r) ∧ Fits q x r l

theorem synth_keys (x : X) (rs : List Ray) (e : Edge) :
    synth x rs e.1 e.2 = evalKeys x (keys e rs) := by
  have hh (n : Nat) (m : Mon) (ms : List Mon) :
      evalKeys x (List.replicate n m ++ ms) = m.eval x * n + evalKeys x ms := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.cons_append, evalKeys, ih, Nat.cast_succ]; ring
  have hc (es : List Edge) : flow es e.1 e.2 = (es.count e : ℝ) := by
    induction es with
    | nil => simp [flow]
    | cons a es ih =>
      rw [flow, Pi.add_apply, Pi.add_apply, ih, List.count_cons]
      by_cases h : e = a
      · simp [h, oneArc, add_comm]
      · have hne : ¬ (e.1 = a.1 ∧ e.2 = a.2) := fun t => h (Prod.ext t.1 t.2)
        simp [oneArc, Ne.symm h, hne]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [keys, hh, synth, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, ih]

theorem fits_eq {q : V → V → ℝ} {es : List Edge} (hq : Balanced (graph es) q)
    {rs : List Ray} (hs : listed es rs) (x : X) (hf : Fits q x rs es) : q = synth x rs := by
  funext a b
  rw [synth_keys x rs (a,b)]
  by_cases h : (a,b) ∈ es
  · clear hq hs
    induction es with
    | nil => contradiction
    | cons e es ih =>
      rw [Fits] at hf
      rcases List.mem_cons.mp h with rfl | h
      · exact hf.1
      exact ih hf.2 h
  rw [hq.support a b h]
  have hem : keys (a,b) rs = [] := by
    clear hf
    simp only [listed, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hn : (a,b) ∉ r.es := fun hh => h (hs r (by simp) _ hh)
      rw [keys, List.count_eq_zero_of_not_mem hn, List.replicate_zero, List.nil_append,
        ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))]
  rw [hem,evalKeys]

def signs (x : X) := fun k => decide (0 < x k)

private theorem active_iff (x : X) (hx : ∀ i, 0 ≤ x i) (m : Mon) :
    m.active (signs x) ↔ 0 < m.eval x := by
  have aux (i : Fin 4) (n : Nat) : n = 0 ∨ 0 < x i ↔ 0 < x i ^ n := by
    by_cases h : 0 < x i
    · simp [h, pow_pos h]
    have hz := (hx i).antisymm (le_of_not_gt h)
    cases n <;> simp [← hz]
  have hmul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
    rw [mul_pos_iff]
    simp [ha.not_gt, hb.not_gt]
  simp only [Mon.active, signs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    aux, Mon.eval]
  rw [hmul _ _ (by have := hx 0; have := hx 1; have := hx 2; positivity) (pow_nonneg (hx _) _),
    hmul _ _ (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hx _) _)) (pow_nonneg (hx _) _),
    hmul _ _ (pow_nonneg (hx _) _) (pow_nonneg (hx _) _)]

private theorem exists_active (x : X) (hx : ∀ i, 0 ≤ x i) (e : Edge)
    (rs : List Ray) (hp : 0 < synth x rs e.1 e.2) :
    (rs.any fun r => r.mon.active (signs x) && r.es.contains e) = true := by
  induction rs with
  | nil => simp [synth] at hp
  | cons r rs ih =>
    rw [synth, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at hp
    rw [List.any_cons, Bool.or_eq_true]
    by_cases h : 0 < r.mon.eval x * flow r.es e.1 e.2
    · left
      have hn : e ∈ r.es := by
        by_contra hn
        have hh : flow r.es e.1 e.2 = 0 := by
          have ht := synth_keys x [⟨⟨0,0,0,0⟩,r.es⟩] e
          simpa [synth, Mon.eval, keys, List.count_eq_zero_of_not_mem hn, evalKeys] using ht
        simp [hh] at h
      have hnn : 0 ≤ r.mon.eval x := by
        unfold Mon.eval
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hx _) _))
          (pow_nonneg (hx _) _)) (pow_nonneg (hx _) _)
      exact Bool.and_eq_true_iff.mpr ⟨(active_iff x hx _).mpr (hnn.lt_of_ne (by
        intro hz; rw [← hz, zero_mul] at h; exact lt_irrefl _ h)), by simpa using hn⟩
    right
    exact ih (by linarith)

def Solves (c : Chart) (xs : List Pt) (q : V → V → ℝ) :=
  ∀ v d, ¬ Loss (drift v q) d (bias d c q v) xs

theorem solve {es : List Edge} {c : Chart} {B : List Pt} {q : V → V → ℝ}
    (hq : Balanced (graph es) q) (hp : ∀ a b, graph es a b → 0 < q a b)
    (rs : List Ray) (ts : List Term) (hv : verify c B rs ts)
    (hl : listed es rs) (hc : covers es rs ts) (x : X)
    (hx : ∀ j, 0 ≤ x j) (hf : Fits q x rs es) : Solves c B q := by
  have he := fits_eq hq hl x hf
  subst q
  intro v d
  refine winning v d c x B rs ts hv hx ?_
  unfold covers at hc
  rw [decide_eq_true_eq] at hc
  specialize hc (signs x 0) (signs x 1) (signs x 2) (signs x 3)
  dsimp only at hc
  rw [show tuple4 (signs x 0) (signs x 1) (signs x 2) (signs x 3) = signs x by
    funext i; fin_cases i <;> rfl] at hc
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (hc (List.all_eq_true.mpr fun e h =>
    exists_active x hx e rs (hp _ _ h)))
  exact ⟨t,ht,(active_iff x hx t.mon).mp h⟩

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
