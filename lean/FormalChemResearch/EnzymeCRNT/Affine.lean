module

public import FormalChemResearch.EnzymeCRNT.Recession

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Set

theorem regular_of_core {p : Params} (hp : CorePositive p) : (coefficients p).Regular := by
  obtain ⟨a,c,e,_⟩ := core_coefficients hp
  exact ⟨a,c,e,core_stable hp⟩

def Band (p : Params) := 6*N₆ p ≤ (coefficients p).p₆

def EdgeEstimate := ∀ p, CorePositive p → (coefficients p).p₆ = 6*N₆ p → Upper p

structure Plane (φ : ℝ → ℝ → Params) where
  v : ℝ → ℝ → Sextic
  n : ℝ → ℝ → ℝ
  first : ∀ i j, (v i j).c₁ = i+j
  travel : ∀ x y i j t, coefficients (φ (x+t*i) (y+t*j)) =
    (coefficients (φ x y)).along (v i j) t
  changeN : ∀ x y i j t, N₆ (φ (x+t*i) (y+t*j)) = N₆ (φ x y)+t*n i j

theorem first_hit {a b : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∃ i, b i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ a i + t*b i) ∧ ∃ i, a i + t*b i = 0 := by
  let I := Finset.univ.filter (fun i => b i < 0)
  have hI : I.Nonempty := by simpa [I,Finset.Nonempty] using hb
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image I (fun i => a i / -b i) hI
  have hn := neg_pos.mpr (Finset.mem_filter.mp hk).2
  have ht := div_nonneg (ha k) hn.le
  refine ⟨_,ht,fun i => ?_,k,?_⟩
  · rcases lt_or_ge (b i) 0 with hi|hi
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp
        (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      linarith
    · exact add_nonneg (ha i) (mul_nonneg ht hi)
  · linarith [div_mul_cancel₀ (a k) hn.ne']

theorem tangent {f g : ℝ → ℝ → ℝ}
    (hf : ∀ i j, f i j = i*f 1 0+j*f 0 1)
    (hg : ∀ i j, g i j = i*g 1 0+j*g 0 1) :
    ∃ i j, f i j = 0 ∧ g i j ≤ 0 ∧ (i < 0 ∨ j < 0 ∨ g i j < 0) := by
  have hex : ∃ i j, f i j = 0 ∧ (i ≠ 0 ∨ j ≠ 0) := by
    by_cases h : f 1 0 = 0
    · exact ⟨1,0,h,.inl one_ne_zero⟩
    exact ⟨-(f 0 1),f 1 0,by rw [hf]; ring,.inr h⟩
  obtain ⟨i,j,hf₀,hij⟩ := hex
  have hfr : f (-i) (-j) = 0 := by linarith [hf (-i) (-j),hf i j]
  have hgr : g (-i) (-j) = -g i j := by linarith [hg (-i) (-j),hg i j]
  rcases lt_trichotomy (g i j) 0 with h|h|h
  · exact ⟨i,j,hf₀,h.le,.inr (.inr h)⟩
  · by_cases hs : i < 0 ∨ j < 0
    · exact ⟨i,j,hf₀,h.le,hs.imp_right Or.inl⟩
    · push Not at hs
      refine ⟨-i,-j,hfr,by linarith,?_⟩
      rcases hij with hi|hj
      · exact .inl (neg_neg_of_pos (lt_of_le_of_ne hs.1 hi.symm))
      · exact .inr (.inl (neg_neg_of_pos (lt_of_le_of_ne hs.2 hj.symm)))
  · exact ⟨-i,-j,hfr,by linarith,.inr (.inr (by linarith))⟩

namespace Plane
variable {φ : ℝ → ℝ → Params} (a : Plane φ)

def Certified := ∀ i j, 0 ≤ i → 0 ≤ j → 6*a.n i j ≤ (a.v i j).p₆ →
  0 ≤ (a.v i j).rayD ∨ 0 ≤ (a.v i j).rayH (a.n i j)

theorem linear (u : ℝ) (i j : ℝ) :
    (a.v i j).Q u = i*(a.v 1 0).Q u+j*(a.v 0 1).Q u ∧
    (a.v i j).evenPart u-a.n i j =
      i*((a.v 1 0).evenPart u-a.n 1 0)+j*((a.v 0 1).evenPart u-a.n 0 1) := by
  have e := a.travel 0 0 i j 1
  have e₁ := a.travel 0 0 1 0 i
  have e₂ := a.travel i 0 0 1 j
  have n := a.changeN 0 0 i j 1
  have n₁ := a.changeN 0 0 1 0 i
  have n₂ := a.changeN i 0 0 1 j
  simp only [zero_add,one_mul,mul_one,mul_zero,add_zero] at *
  rw [e₁, e] at e₂
  rw [n₁, n] at n₂
  have hq := congrArg (fun s => s.Q u) e₂
  have hr := congrArg (fun s => s.evenPart u) e₂
  simp only [Sextic.along,Sextic.Q,Sextic.evenPart] at *
  constructor <;> linarith

-- Keep Q(u) fixed, choosing the sign so that R(u) - N₆ does not increase.
-- A strictly descending infinite ray contradicts the leading estimate.
theorem reduce (core : ∀ x y, 0 ≤ x → 0 ≤ y → CorePositive (φ x y))
    (cert : a.Certified) (edge : EdgeEstimate)
    (left : ∀ y, 0 ≤ y → Band (φ 0 y) → Upper (φ 0 y))
    (right : ∀ x, 0 ≤ x → Band (φ x 0) → Upper (φ x 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : Band (φ x y)) : Upper (φ x y) := by
  let s := coefficients (φ x y)
  let u := s.upper
  have hs := regular_of_core (core x y hx hy)
  obtain ⟨i,j,hq,hβ,hdir⟩ := tangent (f := fun i j => (a.v i j).Q u)
    (g := fun i j => (a.v i j).evenPart u-a.n i j)
    (fun i j => (a.linear u i j).1) (fun i j => (a.linear u i j).2)
  let v := a.v i j
  let n := a.n i j
  let b := s.p₆ - 6*N₆ (φ x y)
  let d := v.p₆ - 6*n
  have h₀ : 0 ≤ b := sub_nonneg.mpr hb
  have regular (t : ℝ) (hi : 0 ≤ x+t*i) (hj : 0 ≤ y+t*j) : (s.along v t).Regular := by
    unfold s v
    rw [← a.travel]
    exact regular_of_core (core _ _ hi hj)
  have fall : ∃ k : Fin 3, ![i,j,d] k < 0 := by
    by_contra! hh
    have hi : 0 ≤ i := hh 0
    have hj : 0 ≤ j := hh 1
    have hd : 6*n ≤ v.p₆ := sub_nonneg.mp (hh 2)
    have hg := (hdir.resolve_left hi.not_gt).resolve_left hj.not_gt
    have hv : 0 < v.c₁ := by
      rw [show v.c₁ = i+j from a.first i j]
      rcases (add_nonneg hi hj).eq_or_lt with h|h
      · have he : i = 0 := by linarith
        have hf : j = 0 := by linarith
        have hl := (a.linear u i j).2
        rw [he,hf] at hg hl
        linarith
      exact h
    exact (Sextic.ray_bound hs hv hq (fun t ht => regular t (by positivity) (by positivity))
      hd (cert i j hi hj hd)).not_gt (sub_neg.mp hg)
  obtain ⟨t,ht,hpos,k,hk⟩ := first_hit (a := ![x,y,b]) (by
    intro k; fin_cases k
    · exact hx
    · exact hy
    · exact h₀) fall
  have hi : 0 ≤ x+t*i := hpos 0
  have hj : 0 ≤ y+t*j := hpos 1
  have hd : 0 ≤ b+t*d := hpos 2
  have fixed : (s.along v t).upper = u := by
    apply Sextic.fixed_upper hs hq ht
    intro r hr
    apply regular
    · rcases le_total 0 i with h|h
      · exact add_nonneg hx (mul_nonneg hr.1 h)
      · linarith [mul_le_mul_of_nonpos_right hr.2 h]
    · rcases le_total 0 j with h|h
      · exact add_nonneg hy (mul_nonneg hr.1 h)
      · linarith [mul_le_mul_of_nonpos_right hr.2 h]
  have he : (coefficients (φ (x+t*i) (y+t*j))).p₆-6*N₆ (φ (x+t*i) (y+t*j)) = b+t*d := by
    rw [a.travel,a.changeN]
    simp only [b,d,v,n,s,Sextic.along]
    ring
  have band : Band (φ (x+t*i) (y+t*j)) := sub_nonneg.mp (he.symm ▸ hd)
  have hend : Upper (φ (x+t*i) (y+t*j)) := by
    fin_cases k
    · change x+t*i = 0 at hk
      rw [hk] at band ⊢
      exact left _ hj band
    · change y+t*j = 0 at hk
      rw [hk] at band ⊢
      exact right _ hi band
    · exact edge _ (core _ _ hi hj) (sub_eq_zero.mp (he.trans hk))
  unfold Upper at hend ⊢
  rw [a.travel,a.changeN] at hend
  change N₆ (φ x y)+t*n ≤ (s.along v t).R (s.along v t).upper at hend
  rw [fixed] at hend
  change N₆ (φ x y) ≤ s.R u
  have hneg := mul_nonpos_of_nonneg_of_nonpos ht hβ
  change t*(v.evenPart u-n) ≤ 0 at hneg
  simp only [Sextic.R,Sextic.evenPart,Sextic.along] at hend hneg ⊢
  linarith only [hend,hneg]
