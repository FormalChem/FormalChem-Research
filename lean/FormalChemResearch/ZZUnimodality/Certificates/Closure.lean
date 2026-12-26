module

public import FormalChemResearch.ZZUnimodality.Certificates.Leaves
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ.Certificate

structure State where
  box : Box
  occupancy : ℝ
  excess : ℝ

def State.inPanel (p : Panel) (s : State) : Prop :=
  s.box ∈ p.cells ∧ s.box.pLo ≤ 100000*s.occupancy ∧ 100000*s.occupancy ≤ s.box.pHi ∧
  s.box.xLo ≤ 100000*s.excess ∧ 100000*s.excess ≤ s.box.xHi

def price (L b : ℕ) : ℝ := if L = 16 then 1/2 else (b:ℝ)/(1+2*(b:ℝ))

def fullSum (cs : List State) := (cs.map fun s => (s.box.full:ℝ)/100000).sum

def tailReserve (L : ℕ) (cs : List State) (x f : ℝ) : Prop :=
  f ≤ fullSum cs + x - 10/7*price L (L+1) ∨
    ∃ s ∈ cs, f ≤ fullSum cs - (s.box.full:ℝ)/100000 + (s.box.exposed:ℝ)/100000 +
      s.excess + x - 10/7*((if s.box.merged then 1/2 else 2/5) + price L L)

def varianceReserve (p : Panel) (cs : List State) (a δ u f : ℝ) : Prop :=
  let A := (p.cap:ℝ)/100000
  let F := fullSum cs
  let J := (cs.map fun s => (s.box.exposed:ℝ)/100000).sum
  let R := (1-a)*F + a*(A+J) - a*(1-a)*δ^2
  f ≤ (1-u)*R + u*(A+F) - u*(1-u)*(1-a*δ)^2

def Output (p : Panel) (L : ℕ) (cs : List State) (a δ u : ℝ) : Prop :=
  let x := a*δ + (1-a*δ)*u
  ∃ b : Box, State.inPanel p ⟨b,a+(1-a)*u,x⟩ ∧
    b.nodes = min p.cutoff (1+(cs.map fun s => s.box.nodes).sum) ∧
    b.merged = (p.tail && L > 0) ∧ (b.exposed:ℝ)/100000 ≤ fullSum cs ∧
    (if p.tail then tailReserve L cs x (b.full/100000)
      else varianceReserve p cs a δ u (b.full/100000))

def ClosedAt (p : Panel) (L : ℕ) : Prop :=
  ∀ t : ℝ, AtActivity p t → ∀ cs : List State, cs.length ≤ 2 →
    (∀ s ∈ cs, State.inPanel p s) →
    let w := t * (cs.map fun s => 1-s.occupancy).prod
    let a := w/(1+w)
    let δ := 1-(cs.map State.excess).sum
    let v := L*t*(1-a)/(1+L*t*(1-a))
    ∀ u : ℝ, v ≤ u → u ≤ 1 → (L < 16 → u = v) → Output p L cs a δ u

def SlabClosed (p : Panel) (s : Slab) : Prop := ∀ L, InSlab s L → ClosedAt p L

theorem assemble (p : Panel) : (∀ s, SlabClosed p s) ↔ ∀ L ≤ 16, ClosedAt p L := by
  constructor
  · intro h L hL
    obtain ⟨s,hs,_⟩ := partition L hL
    exact h s L hs
  · intro h s L hL
    apply h
    cases s <;> simp only [InSlab, limits] at hL <;> omega

theorem leaves_output {p : Panel} (hp : p ∈ panels) {L : ℕ} (hL : L ≤ 16)
    {t u : ℝ} (ht : AtActivity p t) (hu : u ≤ 1)
    (hl : L*t*(1-t/(1+t))/(1+L*t*(1-t/(1+t))) ≤ u)
    (he : L < 16 → u = L*t*(1-t/(1+t))/(1+L*t*(1-t/(1+t)))) :
    Output p L [] (t/(1+t)) 1 u := by
  let a := t/(1+t)
  let q := a+(1-a)*u
  have h0 : 0 ≤ t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) p.lo]
  have ha : 0 ≤ 1-a := by
    unfold a
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hid : a+(1-a)*(L*t*(1-a)/(1+L*t*(1-a))) = (L+1:ℝ)*t/(1+(L+1:ℝ)*t) := by
    have hh : 0 < 1+(L:ℝ)*t*(1-a) := by positivity
    field_simp
    unfold a
    field_simp
    ring
  have hq : (L+1:ℝ)*t/(1+(L+1:ℝ)*t) ≤ q :=
    hid ▸ add_le_add_right (mul_le_mul_of_nonneg_left hl ha) a
  have hq1 : q ≤ 1 := by unfold q; nlinarith
  have hqe : L < 16 → q = (L+1:ℝ)*t/(1+(L+1:ℝ)*t) := by
    intro h
    unfold q
    rw [he h]
    exact hid
  obtain ⟨b,hb,hn,hm,hex,pl,ph,xl,xh,hf⟩ := leaf_activity hp (by omega : L < 17) ht hq hq1 hqe
  have hcap : 1 ≤ p.cutoff := by
    have h : panels.all (fun r => decide (1 ≤ r.cutoff)) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  simp only [Output, mul_one, List.map_nil, List.sum_nil, add_zero, min_eq_right hcap]
  refine ⟨b,⟨hb,pl,ph,xl,xh⟩,hn,hm,by simp [hex, fullSum],?_⟩
  split
  next ht' =>
    rw [ite_eq_left ht'] at hf
    left
    simp only [fullSum, List.map_nil, List.sum_nil, zero_add]
    change (b.full:ℝ)/100000 ≤ q - 10/7*price L (L+1)
    by_cases heq : L = 16
    · subst L
      norm_num [price] at hf ⊢
      linarith
    · rw [ite_eq_right (by omega)] at hf
      simp only [price, ite_eq_right heq]
      push_cast at hf ⊢
      field_simp
      linarith
  next ht' =>
    rw [ite_eq_right ht'] at hf
    simp only [varianceReserve, fullSum, List.map_nil, List.sum_nil]
    unfold q a at hf
    linarith

end FormalChemResearch.ZZ.Certificate
