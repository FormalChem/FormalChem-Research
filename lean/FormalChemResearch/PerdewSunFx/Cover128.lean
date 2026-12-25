module

public import FormalChemResearch.PerdewSunFx.Exterior
public import FormalChemResearch.PerdewSunFx.Grid128

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Partition Set
open scoped ENNReal

set_option maxHeartbeats 1000000

abbrev Edge := ℕ × ℕ

private theorem closed_grid (xs : List Edge) {l : ℕ}
    (ok : contiguous l xs = true) (ne : xs ≠ []) {x : ℝ} (hl : l ≤ x)
    (hu : x ≤ (2:ℝ)^40) :
    ∃ (i : ℕ) (p : Edge), xs[i]? = some p ∧ (p.1:ℝ) ≤ x ∧ x ≤ p.2 := by
  induction xs generalizing l with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [contiguous,Bool.and_eq_true,beq_iff_eq] at ok
    by_cases h : x ≤ b
    · exact ⟨0,(a,b),rfl,ok.1.1.symm ▸ hl,h⟩
    have hn : ps ≠ [] := by
      intro e
      rw [e] at ok
      have hb := ok.2
      simp only [contiguous,beq_iff_eq] at hb
      rw [hb] at h
      rw [Nat.cast_pow,Nat.cast_ofNat] at h
      exact h hu
    obtain ⟨i,p,hp,he⟩ := ih ok.2 hn (le_of_not_ge h)
    exact ⟨i+1,p,by simpa only [List.getElem?_cons_succ] using hp,he⟩

@[expose] noncomputable def root (p q : Edge) : Box :=
  ⟨p.1/2^40,p.2/2^40,q.1/2^40,q.2/2^40⟩

@[expose] def codeAt (i j : ℕ) (inv : Bool) :=
  (forest[i]?.getD [])[j + if inv then 25 else 0]?.getD 0

set_option maxRecDepth 32768 in
theorem decoded :
    ((List.range 24).all fun i => (List.range 25).all fun j =>
      (parse (codeAt i j false)).isSome && (parse (codeAt i j true)).isSome) = true := by
  decide +kernel

/-- The selected terminal retains its location, method tag and complete subdivision history. -/
inductive Reached : Tree → Box → ℕ → Box → Prop where
  | stop (k : ℕ) (b : Box) : Reached (.terminal k) b k b
  | left {axis : Bool} {l r : Tree} {b c : Box} {k : ℕ} :
      Reached l (half b axis false) k c → Reached (.split axis l r) b k c
  | right {axis : Bool} {l r : Tree} {b c : Box} {k : ℕ} :
      Reached r (half b axis true) k c → Reached (.split axis l r) b k c

theorem reach_point (t : Tree) (b : Box) {x y : ℝ} (h : inside b x y) :
    ∃ k c, Reached t b k c ∧ inside c x y := by
  induction t generalizing b with
  | terminal k => exact ⟨k,b,.stop k b,h⟩
  | split axis l r il ir =>
    have choice : inside (half b axis false) x y ∨ inside (half b axis true) x y := by
      cases axis <;> simp [half,inside] at h ⊢ <;> grind
    rcases choice with low|high
    · obtain ⟨k,c,hc,he⟩ := il _ low
      exact ⟨k,c,.left hc,he⟩
    · obtain ⟨k,c,hc,he⟩ := ir _ high
      exact ⟨k,c,.right hc,he⟩

@[expose] def Leaf (inv : Bool) (k : ℕ) (c : Box) : Prop :=
  ∃ (i j : ℕ) (p q : Edge) (t : Tree), radial[i]? = some p ∧ angle[j]? = some q ∧
    parse (codeAt i j inv) = some t ∧ Reached t (root p q) k c

theorem chart_covered (inv : Bool) {r u : ℝ} (hr : r ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    ∃ k c, Leaf inv k c ∧ inside c r u := by
  have locate (xs : List Edge) (ok : contiguous 0 xs = true) (ne : xs ≠ [])
      (x : ℝ) (hx : x ∈ Icc 0 1) :
      ∃ (i : ℕ) (p : Edge), xs[i]? = some p ∧ p.1/2^40 ≤ x ∧ x ≤ p.2/2^40 := by
    obtain ⟨i,p,hp,hl,hh⟩ := closed_grid xs ok ne (x := x*2^40)
      (by simpa using mul_nonneg hx.1 (show (0:ℝ) ≤ 2^40 by positivity))
      (mul_le_of_le_one_left (by positivity) hx.2)
    exact ⟨i,p,hp,(div_le_iff₀ (by positivity)).mpr hl,(le_div_iff₀ (by positivity)).mpr hh⟩
  obtain ⟨i,p,hp,hr₀,hr₁⟩ := locate radial chart_grid.2.2.1 (by decide) r hr
  obtain ⟨j,q,hq,hu₀,hu₁⟩ := locate angle chart_grid.2.2.2.1 (by decide) u hu
  have hi := List.getElem?_eq_some_iff.mp hp
  have hj := List.getElem?_eq_some_iff.mp hq
  have h := List.all_eq_true.mp (List.all_eq_true.mp decoded i
    (List.mem_range.mpr (chart_grid.1 ▸ hi.choose))) j
    (List.mem_range.mpr (chart_grid.2.1 ▸ hj.choose))
  have ht : (parse (codeAt i j inv)).isSome := by
    cases inv
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact (Bool.and_eq_true _ _ |>.mp h).2
  obtain ⟨t,he⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨k,c,hc,hm⟩ := reach_point t (root p q) (x := r) (y := u) ⟨hr₀,hr₁,hu₀,hu₁⟩
  exact ⟨k,c,⟨i,j,p,q,t,hp,hq,he,hc⟩,hm⟩

theorem pair_covered {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    ∃ inv k c u, Leaf inv k c ∧ inside c ((y-x)/(x+y)) u ∧ 0 < u ∧ u ≤ 1 ∧
      (if inv then u⁻¹ else u) = 6*x*y/(x+y) := by
  have hp := hx.trans_le hy
  have hr : (y-x)/(x+y) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy) (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  let w := 6*x*y/(x+y)
  have hw : 0 < w := by unfold w; positivity
  rcases le_total w 1 with h|h
  · obtain ⟨k,c,hc,he⟩ := chart_covered false hr ⟨hw.le,h⟩
    exact ⟨false,k,c,w,hc,he,hw,h,rfl⟩
  · have hu := inv_le_one_of_one_le₀ h
    obtain ⟨k,c,hc,he⟩ := chart_covered true hr ⟨by positivity,hu⟩
    exact ⟨true,k,c,w⁻¹,hc,he,by positivity,hu,inv_inv w⟩

end FormalChemResearch.PerdewSunFx.D128
