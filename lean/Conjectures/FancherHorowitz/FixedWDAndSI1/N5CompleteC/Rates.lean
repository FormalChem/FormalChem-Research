import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Convolution

/-! Reconstruct a balanced flow and check positivity on every face of
the parameter orthant which can give full support. -/

open Finset
namespace FancherHorowitz.FixedWDAndSI1.N5

def tuple4 {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def Mon.active (m : Mon) (s : Fin 4 → Bool) : Bool :=
  (m.a == 0 || s 0) && (m.b == 0 || s 1) && (m.c == 0 || s 2) && (m.d == 0 || s 3)

def listed (es : List Edge) (rs : List Ray) : Bool :=
  rs.all fun r => r.es.all fun e => es.contains e

def covers (es : List Edge) (rs : List Ray) (ts : List Term) : Bool :=
  decide (∀ a b c d : Bool, let s := tuple4 a b c d
    (es.all fun e => rs.any fun r => r.mon.active s && r.es.contains e) →
    ts.any fun t => t.mon.active s)

def keys (e : Edge) : List Ray → List Mon
  | [] => []
  | r :: rs => List.replicate (r.es.count e) r.mon ++ keys e rs

noncomputable section

def total (q : V → V → ℝ) : List Edge → ℝ
  | [] => 0
  | e :: es => q e.1 e.2 + total q es

theorem balance {es : List Edge} {q : V → V → ℝ}
    (hq : Circulation (graph es) q) (hn : es.Nodup) (i : V) :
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
  | m :: ms => m.eval x + evalKeys x ms

def Fits (q : V → V → ℝ) (x : X) (rs : List Ray) : List Edge → Prop
  | [] => True
  | e :: es => q e.1 e.2 = evalKeys x (keys e rs) ∧ Fits q x rs es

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

theorem fits_eq {q : V → V → ℝ} {es : List Edge} (hq : Circulation (graph es) q)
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

def signs (x : X) : Fin 4 → Bool := fun i => decide (0 < x i)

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

def Solves (c : Chart) (B : List Pt) (q : V → V → ℝ) : Prop :=
  ∀ v d, ¬ Loss (flowObservable v q) d (bias d c q v) B

theorem solve {es : List Edge} {c : Chart} {B : List Pt} {q : V → V → ℝ}
    (hq : Circulation (graph es) q) (hp : ∀ a b, graph es a b → 0 < q a b)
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
end FancherHorowitz.FixedWDAndSI1.N5
