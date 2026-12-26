module

public import FormalChemResearch.FancherHorowitz.CaseCover

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset
abbrev K := Fin 3
abbrev Mat := V → K → ℤ
structure Chart where
  base : V → V
  free : K → Edge

def Chart.Valid (c : Chart) (l : List Edge) :=
  (∀ i j, c.free i = c.free j → i = j) ∧
  (∀ i, c.base (c.free i).fst ≠ (c.free i).snd) ∧
  ∀ i j, graph l i j → c.base i = j ∨ ∃ k, c.free k = (i,j)
instance (c : Chart) (l : List Edge) : Decidable (c.Valid l) := by unfold Chart.Valid; infer_instance
def Chart.col (c : Chart) (i : V) (p : V → V) :=
  fun k => if (c.free k).fst ≠ i ∧ p (c.free k).fst = (c.free k).snd then (1 : ℤ) else 0

def five {α : Type} (i j k l m : α) : V → α := ![i,j,k,l,m]
def three {α : Type} (i j k : α) : K → α := ![i,j,k]
def options (l : List Edge) (i j : V) :=
  if j = i then [i] else List.map Prod.snd (l.filter (fun a => a.fst == j))
def candidates (l : List Edge) (i : V) : List (V → V) := do
  let a ← options l i 0
  let b ← options l i 1
  let c ← options l i 2
  let d ← options l i 3
  return five a b c d (← options l i 4)

private theorem mem_candidates {es : List Edge} {r : V} (T : Row (graph es) r) :
    T.parent ∈ candidates es r := by
  have ho (i) : T.parent i ∈ options es r i := by
    by_cases h : i = r
    · simp [options, h, T.root_fixed]
    simp only [options, ite_eq_right h, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(i,T.parent i), ⟨T.valid_edge i h, rfl⟩, rfl⟩
  simp only [candidates, List.bind_eq_flatMap, List.pure_def, List.mem_singleton, List.mem_flatMap]
  exact ⟨_,ho 0,_,ho 1,_,ho 2,_,ho 3,_,ho 4, by funext i; fin_cases i <;> rfl⟩

def reaches (i : V) (p : V → V) := decide (∀ j, p^[5] j = i)
def Chart.score (c : Chart) (w : K → ℤ) (i : V) (p : V → V) :=
  let z := fun k => c.col i p k * w k
  z 0 + (z 1 + z 2)

structure Witness where
  code : V → ℕ
  normal : K → ℤ

def Witness.parent (f : Witness) := digit ∘ f.code
def Witness.check (f : Witness) (es : List Edge) (c : Chart) :=
  decide (∀ i, f.parent i i = i ∧ (∀ j, j ≠ i → graph es j (f.parent i j)) ∧
    reaches i (f.parent i) ∧ (candidates es i).all (fun p =>
      !reaches i p || decide (c.score f.normal i p < c.score f.normal i (f.parent i)) ||
        decide (∀ j, p j = f.parent i j)))
def Witness.mat (f : Witness) (c : Chart) : Mat := fun i => c.col i (f.parent i)
noncomputable section
def liftData (c : Chart) (d : K → ℝ) :=
  fun a => Finset.sum univ (fun k => if c.free k = a then d k else 0)

theorem factor (c : Chart) (d : K → ℝ) {G : Graph} (α : Profile G) (r : V) :
    totalData (liftData c d) α r = ∑ k, (c.col r (α r).parent k : ℝ) * d k := by
  simp only [totalData, liftData, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single (c.free k)]
  · simp [entry, Row.usesEdge, Chart.col]
  · intro e _ he
    simp [Ne.symm he]
  · simp

theorem Witness.sound {es : List Edge} {c : Chart} (f : Witness) (h : f.check es c) :
    ∃ α : Profile (graph es), Identifiable _ α ∧
      ∀ r, (α r).parent = f.parent r := by
  unfold check at h
  rw [decide_eq_true_eq] at h
  let α : Profile (graph es) := fun r =>

    Row.ofSteps (f.parent r) (h r).1 (h r).2.1 (of_decide_eq_true (h r).2.2.1)

  refine ⟨α, ?_, fun _ => rfl⟩
  let w := liftData c (fun k => (f.normal k : ℝ))
  have hs (β : Profile (graph es)) (r) :
      parentData (β r) w = (c.score f.normal r (β r).parent : ℝ) := by

    rw [← totalData_parent, factor]
    simp [Chart.score, K, Fin.sum_univ_succ]
  have hm : ∀ r (T : Row (graph es) r), T ≠ α r →
      parentData T w < parentData (α r) w := by
    intro r T hn
    have ht := List.all_eq_true.mp (h r).2.2.2 _ (mem_candidates T)
    have hr : reaches r T.parent := decide_eq_true (T.reaches_root)
    simp only [hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at ht
    have lt := ht.resolve_right (fun eq => hn (Row.ext (funext eq)))
    let β := Function.update α r T
    rw [← show β r = T from Function.update_self _ _ _, hs, hs]
    dsimp [β,α]
    rw [Function.update_self]
    exact_mod_cast lt

  apply (profile_si1 α).mpr
  refine ⟨fun i j => Real.exp (w (i,j)),fun _ _ _ => Real.exp_pos _,fun i t ht => ?_⟩
  simpa only [parentData,Real.exp_sum,rowMass,Exchange.productScore] using
    Real.exp_lt_exp.mpr (hm i t ht)
end

structure Pt where
  mass : ℤ
  mat : Mat

def zeroPt : Pt := ⟨0,0⟩
def Pt.add (x y : Pt) : Pt := ⟨x.mass+y.mass, fun a k => x.mat a k + y.mat a k⟩
def Pt.scale (m : ℕ) (x : Pt) : Pt := ⟨m*x.mass, fun a k => m*x.mat a k⟩
def vertices (c : Chart) (l : List Witness) := l.map fun x => Pt.mk 1 (x.mat c)
abbrev Mix := List (ℕ × ℕ)
def mix (xs : List Pt) : Mix → Pt
  | [] => zeroPt
  | t :: ts => ((xs[t.fst]?.getD zeroPt).scale t.snd).add (mix xs ts)
def proper (xs : List Pt) (l : Mix) :=
  !l.isEmpty && l.all (fun e => e.fst < xs.length && 0 < e.snd)

noncomputable section
variable (u : V → ℝ) (d : K → ℝ) (b : ℝ)
def value (x : Pt) :=
  (∑ i, u i * ∑ j, (x.mat i j : ℝ) * d j) + (x.mass : ℝ) * b
def Loss (xs : List Pt) := ∀ x ∈ xs, value u d b x < 0

theorem value_add (p q : Pt) :
    value u d b (p.add q) = value u d b p + value u d b q := by
  simp only [value, Pt.add, Int.cast_add, add_mul, sum_add_distrib, mul_add]
  ring

theorem value_scale (p : Pt) (n : ℕ) :
    value u d b (p.scale n) = n * value u d b p := by
  simp only [value, Pt.scale, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sum]
  rw [mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem loss_mix {B : List Pt} (h : Loss u d b B) (l : Mix) (hl : proper B l) :
    value u d b (mix B l) < 0 := by
  induction l with
  | nil => simp [proper] at hl
  | cons an l ih =>
    obtain ⟨j,n⟩ := an
    simp [proper] at hl
    rw [mix, value_add, value_scale, List.getElem?_eq_getElem hl.1.1, Option.getD_some]
    have hn : (0 : ℝ) < n := by exact_mod_cast hl.1.2
    apply add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hn (h _ (List.getElem_mem _)))
    by_cases he : l = []
    · simp [he, mix, value, zeroPt]
    exact (ih (by simp [proper, he]; exact hl.2)).le

variable (c : Chart) (q : V → V → ℝ) (v : V → ℝ)

def bias := ∑ a, ∑ b, q a b * (v a - v b) * liftData c d (a,b)

theorem energy_value {G : Graph} (α : Profile G) :
    payoff q v (liftData c d) α =
      value (drift v q) d (bias d c q v) ⟨1,fun r => c.col r (α r).parent⟩ := by
  simp only [value, Int.cast_one, one_mul, drift, bias, payoff,
    factor, mul_add, sum_add_distrib, sum_mul, mul_assoc]

theorem lost_vertices {es : List Edge} (fs : List Witness)
    (hf : fs.all (fun f => f.check es c)) (h : ¬ Wins (graph es) q v (liftData c d)) :
    Loss (drift v q) d (bias d c q v) (vertices c fs) := by
  intro p hp
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hp
  obtain ⟨α,hu,he⟩ := f.sound (List.all_eq_true.mp hf _ hf')
  by_contra! hn
  refine h ⟨α,hu,?_⟩
  rw [energy_value]
  simp only [he]; exact hn

private theorem erase_shift {G : Graph} (α : Profile G) (r : V)
    (D : Edge → ℝ) (x : V → ℝ) (h : ∀ i j, G i j → D (i,j) = x i + liftData c d (i,j)) :
    totalData D α r = (∑ i, x i) - x r + totalData (liftData c d) α r := by
  rw [totalData_parent, totalData_parent, ← sum_erase_eq_sub (mem_univ r)]
  unfold parentData
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => h _ _ ((α r).valid_edge i (mem_erase.mp hi).1)

theorem reduce_data {es : List Edge} (hc : c.Valid es) (hq : Balanced (graph es) q)
    (D : Edge → ℝ) (h : ∀ d, Wins (graph es) q v (liftData c d)) : Wins (graph es) q v D := by
  let x (i : V) := D (i,c.base i)
  let f (k : K) := D (c.free k) - x (c.free k).1
  have he (i j) (hij : graph es i j) : D (i,j) = x i + liftData c f (i,j) := by
    unfold liftData
    rcases hc.2.2 i j hij with hh | ⟨k,hk⟩
    · subst j
      have hn (k : K) : c.free k ≠ (i,c.base i) := fun he => hc.2.1 k (by rw [he])
      simp [hn,x]
    rw [sum_eq_single k]
    · simp [f, hk]
    · exact fun l _ hl => ite_eq_right (fun h' => hl (hc.1 l k (h'.trans hk.symm)))
    · simp
  obtain ⟨α,hu,hw⟩ := h f
  refine ⟨α,hu,hw.trans_eq ?_⟩
  have hz : (∑ i, ∑ j, q i j * (v i - v j)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, hq.balance]
  conv_lhs => rw [← add_zero (payoff ..), ← zero_mul (∑ i, x i), ← hz]
  simp only [payoff, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : graph es i j
  · rw [erase_shift f c α i D x he, he i j hij]
    ring
  simp [hq.support i j hij]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
