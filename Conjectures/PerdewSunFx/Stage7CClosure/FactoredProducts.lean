import Stage7CClosure.FactoredTime
noncomputable section
namespace Stage7C.Factored
open Signed

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem sum_base (f : ℕ → Jet) (n : ℕ) : (sumJ f n).base = sum (fun i => (f i).base) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumJ,Jet.add,ih,sum]

theorem sum_slope (f : ℕ → Jet) (n : ℕ) : (sumJ f n).slope = sum (fun i => (f i).slope) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumJ,Jet.add,ih,sum]

theorem checked_at {p : Cache} {xs : List Coeff} {ys : List (Range × Range)} {i : ℕ}
    (h : products p i xs ys = true) (j : ℕ) (hj : j < xs.length) :
    inside ((dot (xs[j]?.getD (0,0)) p.endpoint).scale (64^(i+j))) (ys[j]?.getD (point 0,point 0)).1 = true ∧
    inside ((dot (xs[j]?.getD (0,0)) p.secant).scale (64^(i+j))) (ys[j]?.getD (point 0,point 0)).2 = true := by
  induction xs generalizing i j ys with
  | nil => simp at hj
  | cons a xs ih =>
    cases ys with
    | nil => simp [products] at h
    | cons b ys =>
      simp only [products,Bool.and_eq_true] at h
      cases j with
      | zero => exact h.1
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact ih h.2 j (by simpa using hj)

variable {w : Table} {p : Cache} {U : Jet} {t u v : ℝ}

theorem read_products (h : products p 0 w.rows p.values = true)
    (j : ℕ) (hj : j < w.rows.length) :
    inside (project w p U j).base (p.get j).1 = true ∧
    inside (project w p U j).slope (p.get j).2 = true := by
  have hg := checked_at h j hj
  rw [zero_add] at hg
  simp only [project,Jet.scale,Jet.add,sum_base,sum_slope,Jet.times,readJ]
  exact hg

theorem polynomial (hw : w.ok = true) (hd : |displacement w.m t| ≤ val w.r)
    (hp : valid p U = true) (h : Models (u-v) U v u) (ht : 0 < t) (hu : 0 < u) (hv : 0 ≤ v)
    (hc : products p 0 w.rows p.values = true) {X : Range} (hx : Has X (displacement w.m t)) :
    ∃ (f : ℕ → ℝ) (d : ℝ), (∀ j, j < w.rows.length → Has (p.get j).1 (f j)) ∧
      Has (horner X (fun j => (p.get j).2) 0 w.rows.length) d ∧
      t*u*PerdewSunSchurPSD6.complexDirectCol certificate t u =
        series f 0 w.rows.length (displacement w.m t) + (u-v)*d := by
  obtain ⟨A,B,hp',e⟩ := projection hw hd hp h ht hu hv
  let J := fun j => Jet.mk (p.get j).1 (p.get j).2 (project w p U j).full
  have hm (j : ℕ) (hj : j < w.rows.length) : Models (u-v) (J j) (A j) (B j) := by
    have hb := hp' j hj
    obtain ⟨x,hx,he⟩ := hb.slope
    have hg := read_products (U := U) hc j hj
    exact ⟨inside_has hg.1 hb.base,hb.left,hb.full,x,inside_has hg.2 hx,he⟩
  obtain ⟨d,hd',hg⟩ := diff_slope (F := J) (f := A) (g := B) hx 0 w.rows.length
    (fun j _ hj => hm j (by simpa using hj))
  refine ⟨A,d,fun j hj => (hm j hj).base,hd',e.trans ?_⟩
  simpa only [series,zero_add] using hg

end Stage7C.Factored
