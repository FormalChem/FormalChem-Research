module

public import FormalChemResearch.PerdewSunFx.ClearedProfile

public import FormalChemResearch.PerdewSunFx.AllProfiles

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Profile
open Partition

theorem in_box {b : Box} (hb : b.x₀ ≤ b.x₁ ∧ b.y₀ ≤ b.y₁)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    inside b (place b.x₀ b.x₁ x) (place b.y₀ b.y₁ y) := by
  have h (a c z : ℝ) (he : a ≤ c) (hz : z ∈ Set.Icc 0 1) :
      a ≤ place a c z ∧ place a c z ≤ c := by
    unfold place
    constructor
    · linarith only [mul_le_mul_of_nonneg_left he hz.1]
    · linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz.2)]
  exact ⟨(h _ _ _ hb.1 hx).1,(h _ _ _ hb.1 hx).2,h _ _ _ hb.2 hy⟩

@[expose] def Certified (b : Box) (v : Bool) (p q : ℕ) :=
  p ∈ candidates ∧ q ∈ candidates ∧
  ∀ r u : ℝ, inside b r u → r ∈ Set.Ico 0 1 → 0 < u →
    let w := if v then u⁻¹ else u
    (1+r)/w ≤ Reciprocal.node lastKnot → Credit r w (coveredValue r w p q)

theorem assigned {b : Box} {v : Bool} (h : Leaf v 3 b) :
    ∃ p q, Certified b v p q := by
  obtain ⟨_,_,p,q,hp,hq,hc⟩ := all_profile_domains h
  exact ⟨p,q,List.mem_of_getElem? hp,List.mem_of_getElem? hq,hc⟩

@[expose] def nonnegative (b : Box) (v : Bool) (g : Table) (p q : ℕ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    0 ≤ comparison p q v (place b.x₀ b.x₁ x) (place b.y₀ b.y₁ y)
      (blendGrid 62 61 g x y)

theorem sign_of_comparison {b : Box} {v : Bool} {g : Table} {p q : ℕ}
    (hb : b.x₀ ≤ b.x₁ ∧ b.y₀ ≤ b.y₁)
    (h : Certified b v p q) (hn : nonnegative b v g p q) : signAt v b g := by
  intro x hx y hy r u hr hu ht
  exact comparison_sound h.1 h.2.1 hr hu.1
    (h.2.2 r u (in_box hb hx hy) hr hu.1 ht) (hn x hx y hy)

end Profile

end FormalChemResearch.PerdewSunFx.D128
