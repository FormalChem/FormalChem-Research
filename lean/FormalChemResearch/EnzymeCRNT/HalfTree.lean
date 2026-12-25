module

public import FormalChemResearch.EnzymeCRNT.Certified
public import FormalChemResearch.EnzymeCRNT.Leaf47917
public import FormalChemResearch.EnzymeCRNT.Leaf43885
public import FormalChemResearch.EnzymeCRNT.Rays47917

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000


-- The masks use the field order of Params. Face 47981 also covers 47725
-- by taking u2 = 0, including both of its terminal faces.
def ConditionalLeaf := ∀ p, CorePositive p → 0 ≤ value (inputs p) formula43885

theorem checked_leaf (p : Params) (hp : CorePositive p) : 0 ≤ value (inputs p) formula47917 :=
  value_nonneg (inputs p) (core_inputs hp) formula47917 checked47917_all

-- Each step uses the boundary estimate and both coordinate axes. The
-- recession inequalities in Certified handle directions without a finite hit.
theorem band47981 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0) (h4 : p.e1 = 0) (h7 : p.f10 = 0) (h10 : p.v5 = 0) (h14 : p.y11 = 0)
    (hb : Band p) : Upper p := by
  have hs := self47981 p h1 h4 h7 h10 h14
  have hi : 0 ≤ p.f7 := core_inputs hp 6
  have hj : 0 ≤ p.x8 := core_inputs hp 12
  rw [← hs] at hb ⊢
  refine (plane47981 p).reduce (fun _ _ => core47981 hp) (certified47981 p hp) edge ?_ ?_ hi hj hb
  · intro t ht h
    have hc := core47981 hp le_rfl ht
    exact leaf47917 hc rfl rfl rfl rfl rfl rfl h (checked_leaf _ hc)
  · intro t ht h
    have hc := core47981 hp ht le_rfl
    exact leaf43885 hc rfl rfl rfl rfl rfl rfl h (leaf _ hc)

theorem band47741 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0) (h7 : p.f10 = 0) (h8 : p.u2 = 0) (h10 : p.v5 = 0) (h14 : p.y11 = 0)
    (hb : Band p) : Upper p := by
  have hs := self47741 p h1 h7 h8 h10 h14
  have hi : 0 ≤ p.e1 := core_inputs hp 4
  have hj : 0 ≤ p.e4 := core_inputs hp 5
  rw [← hs] at hb ⊢
  refine (plane47741 p).reduce (fun _ _ => core47741 hp) (certified47741 p hp) edge ?_ ?_ hi hj hb
  · intro t ht h
    exact band47981 edge leaf (core47741 hp le_rfl ht) rfl rfl rfl rfl rfl h
  · intro t ht _
    exact zero_upper (core47741 hp ht le_rfl) rfl rfl rfl

theorem band48765 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0) (h7 : p.f10 = 0) (h8 : p.u2 = 0) (h14 : p.y11 = 0)
    (hb : Band p) : Upper p := by
  have hs := self48765 p h1 h7 h8 h14
  have hi : 0 ≤ p.e4 := core_inputs hp 5
  have hj : 0 ≤ p.v5 := core_inputs hp 10
  rw [← hs] at hb ⊢
  refine (plane48765 p).reduce (fun _ _ => core48765 hp) (certified48765 p hp) edge ?_ ?_ hi hj hb
  · intro t ht _
    exact zero_upper (core48765 hp le_rfl ht) rfl rfl rfl
  · intro t ht h
    exact band47741 edge leaf (core48765 hp ht le_rfl) rfl rfl rfl rfl rfl h

theorem band49005 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0) (h4 : p.e1 = 0) (h7 : p.f10 = 0) (h14 : p.y11 = 0)
    (hb : Band p) : Upper p := by
  have hs := self49005 p h1 h4 h7 h14
  have hi : 0 ≤ p.e4 := core_inputs hp 5
  have hj : 0 ≤ p.v5 := core_inputs hp 10
  rw [← hs] at hb ⊢
  refine (plane49005 p).reduce (fun _ _ => core49005 hp) (certified49005 p hp) edge ?_ ?_ hi hj hb
  · intro t ht _
    exact zero_upper (core49005 hp le_rfl ht) rfl rfl rfl
  · intro t ht h
    exact band47981 edge leaf (core49005 hp ht le_rfl) rfl rfl rfl rfl rfl h

theorem band49021 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0) (h7 : p.f10 = 0) (h14 : p.y11 = 0)
    (hb : Band p) : Upper p := by
  have hs := self49021 p h1 h7 h14
  have hi : 0 ≤ p.e1 := core_inputs hp 4
  have hj : 0 ≤ p.u2 := core_inputs hp 8
  rw [← hs] at hb ⊢
  refine (plane49021 p).reduce (fun _ _ => core49021 hp) (certified49021 p hp) edge ?_ ?_ hi hj hb
  · intro t ht h
    exact band49005 edge leaf (core49021 hp le_rfl ht) rfl rfl rfl rfl h
  · intro t ht h
    exact band48765 edge leaf (core49021 hp ht le_rfl) rfl rfl rfl rfl h

theorem band65405 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0) (h7 : p.f10 = 0)
    (hb : Band p) : Upper p := by
  have hs := self65405 p h1 h7
  have hi : 0 ≤ p.b10 := core_inputs hp 2
  have hj : 0 ≤ p.y11 := core_inputs hp 14
  rw [← hs] at hb ⊢
  refine (plane65405 p).reduce (fun _ _ => core65405 hp) (certified65405 p hp) edge ?_ ?_ hi hj hb
  · intro t ht h
    exact cubic_upper (core65405 hp le_rfl ht) rfl rfl h
  · intro t ht h
    exact band49021 edge leaf (core65405 hp ht le_rfl) rfl rfl rfl h

theorem band65533 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p) (h1 : p.b4 = 0)
    (hb : Band p) : Upper p := by
  have hs := self65533 p h1
  have hi : 0 ≤ p.b10 := core_inputs hp 2
  have hj : 0 ≤ p.f10 := core_inputs hp 7
  rw [← hs] at hb ⊢
  refine (plane65533 p).reduce (fun _ _ => core65533 hp) (certified65533 p hp) edge ?_ ?_ hi hj hb
  · intro t ht h
    exact cubic_upper (core65533 hp le_rfl ht) rfl rfl h
  · intro t ht h
    exact band65405 edge leaf (core65533 hp ht le_rfl) rfl rfl h

theorem band65535 (edge : EdgeEstimate) (leaf : ConditionalLeaf) {p : Params}
    (hp : CorePositive p)
    (hb : Band p) : Upper p := by
  have hs := self65535 p
  have hi : 0 ≤ p.b4 := core_inputs hp 1
  have hj : 0 ≤ p.b10 := core_inputs hp 2
  rw [← hs] at hb ⊢
  refine (plane65535 p).reduce (fun _ _ => core65535 hp) (certified65535 p hp) edge ?_ ?_ hi hj hb
  · intro t ht h
    exact band65533 edge leaf (core65535 hp le_rfl ht) rfl h
  · intro t ht h
    have hm := mirror_core (core65535 hp ht le_rfl)
    have hg : Band (mirror (face65535 p t 0)) := by
      unfold Band
      rw [mirror_N,mirror_coeff]
      exact h
    have hu := band65533 edge leaf hm rfl hg
    unfold Upper at hu
    rw [mirror_N,mirror_coeff] at hu
    exact hu
