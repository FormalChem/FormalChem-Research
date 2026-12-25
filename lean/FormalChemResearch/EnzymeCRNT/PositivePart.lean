module

public import FormalChemResearch.EnzymeCRNT.Normalize

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open scoped ComplexConjugate

def combine (A B : Branch) (a b c f : ℝ) (z : ℂ) :=
  A.h z * B.h z + a * A.k z * B.h z + b * A.h z * B.k z +
    c * A.t z * B.p z + f * A.p z * B.t z

theorem combine_upper {A B : Branch} {a b c f : ℝ} {z : ℂ}
    (hA : A.Positive) (hB : B.Positive) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hp : 0 < a ∨ 0 < b)
    (hx : 0 ≤ z.re) (hy : 0 < z.im) : combine A B a b c f z ≠ 0 := by
  have h := A.signs z hA hx hy
  have g := B.signs z hB hx hy
  have hn := (h.normalized g).nonzero ha hb hc hf hp
  have eq : combine A B a b c f z = (1 + (a : ℂ)*A.R z + b*B.R z +
      c*(A.T z / B.D z) + f*(B.T z / A.D z)) * (A.h z * B.h z) := by
    unfold combine Branch.R Branch.T Branch.D
    field_simp [h.h_ne,g.h_ne,h.p_ne,g.p_ne]
  rw [eq]
  exact mul_ne_zero hn (mul_ne_zero h.h_ne g.h_ne)

theorem combine_real {A B : Branch} {a b c f x : ℝ}
    (hA : A.Positive) (hB : B.Positive) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hx : 0 ≤ x) : combine A B a b c f x ≠ 0 := by
  have pos (D : Branch) (hd : D.Positive) :
      0 < (D.h x).re ∧ 0 < (D.p x).re ∧ 0 < (D.k x).re ∧ 0 < (D.t x).re := by
    obtain ⟨u,e,w,v,g,l⟩ := hd
    simp [Branch.h,Branch.p,Branch.k,Branch.t,Branch.ell]
    constructor
    · rw [← sub_pos]
      ring_nf
      positivity
    · exact ⟨by positivity,by positivity,by positivity⟩
  have im (D : Branch) : (D.h x).im = 0 ∧ (D.p x).im = 0 ∧
      (D.k x).im = 0 ∧ (D.t x).im = 0 := by simp [Branch.h,Branch.p,Branch.k,Branch.t]
  obtain ⟨u,v,w,q⟩ := pos A hA
  obtain ⟨u',v',w',q'⟩ := pos B hB
  obtain ⟨e₁,e₂,e₃,e₄⟩ := im A
  obtain ⟨d₁,d₂,d₃,d₄⟩ := im B
  have he : 0 < (combine A B a b c f x).re := by
    simp [combine,e₁,e₂,e₃,e₄,d₁,d₂,d₃,d₄]
    positivity
  intro h
  simp [h] at he

theorem combine_nonzero {A B : Branch} {a b c f : ℝ} {z : ℂ}
    (hA : A.Positive) (hB : B.Positive) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hp : 0 < a ∨ 0 < b)
    (hx : 0 ≤ z.re) : combine A B a b c f z ≠ 0 := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hn := combine_upper (z := conj z) hA hB ha hb hc hf hp hx (by simp [h])
    have he : combine A B a b c f (conj z) = conj (combine A B a b c f z) := by
      simp [combine,Branch.h,Branch.p,Branch.k,Branch.t]
    exact fun hh => hn (by rw [he,hh,map_zero])
  · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
    exact he ▸ combine_real hA hB ha hb hc hf hx
  · exact combine_upper hA hB ha hb hc hf hp hx h
