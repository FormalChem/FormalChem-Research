module

public import FormalChemResearch.RefinedBMV.Finite.Approx

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Finite
open Radix Clearing
noncomputable section

def wide (g : Sheet) (q : Fin 4) (i : Fin 6) (n k : ℕ) (f : Format) (d e : ℕ) :=
  let p := reduced f n k q
  check f (adjustedCode f n i) p.1 p.2.1 p.2.2 g d e

theorem nonnegative_coords (g : Gaps) (q : Fin 7) (s v w : ℝ)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let p := chart g q s v w
    0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
  have ha := sub_pos.mpr g.hb
  have hb := sub_pos.mpr g.hc
  have hc : 0 < g.b := by linarith
  have hd : 0 < g.c := by linarith
  have he : 0 < g.b*g.c-1 := by nlinarith
  have hn := g.hn
  have hy := g.hy
  fin_cases q <;> simp only [chart,coordinates,stair] <;> exact ⟨by positivity,by positivity,by positivity⟩

theorem resize (g : Gaps) (q : Fin 4) {y s v z : ℝ} (hy : 0 < y) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    ∃ j k : ℝ, 0 ≤ j ∧ 0 ≤ k ∧
      chart g (q.castLE (by decide)) s v z = chart {g with y := y, hy := hy} (q.castLE (by decide)) j k z := by
  have h := g.hy
  by_cases hq : q = 3
  · subst q
    exact ⟨s,v,hs,hv,rfl⟩
  refine ⟨g.y*s/y,g.y*v/y,by positivity,by positivity,?_⟩
  fin_cases q <;> first | contradiction | (simp [chart,coordinates,stair]; field_simp; simp)

theorem wide_sound {q : Fin 4} {i : Fin 6} {g : Sheet} (h : Identity g q i)
    {n k d e : ℕ} {f : Format} (hn : 25 ≤ n)
    (hc : wide g q i n k f d e = true) :
    ClearedBound n (q.castLE (by decide)) i := by
  intro hp r z hr hz s v w hs hv hw
  let G := gaps hp hr hz
  have h₀ : 0 < r := by linarith
  have h₁ : 0 < z := by linarith
  have h₂ : 0 < (z^5)^k := by positivity
  obtain ⟨hL,hM,hR⟩ := nonnegative_coords G (q.castLE (by decide)) s v w hs hv hw
  dsimp only
  rw [row_unscaled]
  apply mul_nonneg (by positivity)
  refine nonneg_of_mul_nonneg_right (le_trans ?_ (adjusted_le hr.le hz.le hL hM hR hn i))
    (by norm_num [denominator])
  obtain ⟨j,l,hj,hl,et⟩ := resize G q (z := w) h₂ hs hv
  rw [et]
  obtain ⟨t,v₁,w₁,ht,hv₁,hw₁,eu⟩ := transport {G with y := (z^5)^k,hy := h₂} q j l w hj hl hw
  rw [eu]
  apply unlift q i _ _ _ _ _ _ _ ht hv₁ hw₁
  intro u o hu ho
  rw [h]
  obtain ⟨ha,hb,he⟩ := reduced_rep f n k q r z
  exact check_sound (fun n' => adjusted_rep f n i n' r z)
    (sub_nonneg.mpr (one_le_pow₀ hr.le)) (sub_nonneg.mpr (one_le_pow₀ hz.le))
    ha hb he hc hu ho hw₁

end
end FormalChemResearch.RefinedBMV.Finite
