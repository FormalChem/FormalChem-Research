module

public import Mathlib

@[expose] public section
namespace FormalChemResearch.RefinedBMV

noncomputable section

/-- Parameters of the spectral gaps. The fourth input is exp(n u). -/
structure Gaps where
  n : ℝ
  b : ℝ
  c : ℝ
  y : ℝ
  hn : 0 < n
  hb : 1 < b
  hc : 1 < c
  hy : 0 < y

def stair {R : Type} [CommRing R] (l m r : R) : R × R × R := (l + m + r, m + r, r)

def coordinates {R : Type} [CommRing R] (N b c y : R) (i : Fin 7) (s v w : R) : R × R × R :=
  let a := b - 1
  let d := b * (c - 1)
  let e := b * c
  match i with
  | 0 => stair (a * N * y * (s+v)) (d * N * y * v) (e*w)
  | 1 => stair (a * N * y * v) (d * N * y * (s+v)) (e*w)
  | 2 => (d*y*v + (e-1)*w, d*y*s + d*y*v + (e-1)*w, (e-1)*w)
  | 3 => (a*w, d*s + a*v + a*w, a*v + a*w)
  | 4 => (v+w, w, s+v+w)
  | 5 => (w, v+w, s+v+w)
  | 6 => (s+v+w, w, v+w)

def chart (g : Gaps) (i : Fin 7) (s v w : ℝ) :=
  coordinates g.n g.b g.c g.y i s v w

theorem chart_cover (g : Gaps) {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    ∃ (i : Fin 7) (s v w : ℝ), 0 ≤ s ∧ 0 ≤ v ∧ 0 ≤ w ∧ chart g i s v w = (X,Y,Z) := by
  let a := g.b - 1
  let d := g.b * (g.c - 1)
  let e := g.b * g.c
  have ha : 0 < a := sub_pos.mpr g.hb
  have hd : 0 < d := mul_pos (by linarith [g.hb]) (sub_pos.mpr g.hc)
  have he : 0 < e - 1 := by change 0 < g.b*g.c - 1; nlinarith [g.hb,g.hc]
  have he' : 0 < e := by linarith
  have hf := mul_pos hd g.hy
  have h1 := mul_pos (mul_pos ha g.hn) g.hy
  have h2 := mul_pos (mul_pos hd g.hn) g.hy
  rcases le_total Y X with h | h
  · rcases le_total Z Y with k | k
    · let u := (X-Y)/(a*g.n*g.y)
      let t := (Y-Z)/(d*g.n*g.y)
      have hu : a*g.n*g.y*u = X-Y := mul_div_cancel₀ _ h1.ne'
      have ht : d*g.n*g.y*t = Y-Z := mul_div_cancel₀ _ h2.ne'
      have hw : e*(Z/e) = Z := mul_div_cancel₀ _ he'.ne'
      rcases le_total t u with l | l
      · refine ⟨0,u-t,t,Z/e,sub_nonneg.mpr l,div_nonneg (sub_nonneg.mpr k) h2.le,
          div_nonneg hz he'.le, ?_⟩
        change stair (a*g.n*g.y*(u-t+t)) (d*g.n*g.y*t) (e*(Z/e)) = _
        rw [sub_add_cancel,hu,ht,hw]
        simp [stair]
      · refine ⟨1,t-u,u,Z/e,sub_nonneg.mpr l,div_nonneg (sub_nonneg.mpr h) h1.le,
          div_nonneg hz he'.le, ?_⟩
        change stair (a*g.n*g.y*u) (d*g.n*g.y*(t-u+u)) (e*(Z/e)) = _
        rw [sub_add_cancel,hu,ht,hw]
        simp [stair]
    · rcases le_total X Z with l | l
      · exact ⟨4,Z-X,X-Y,Y,sub_nonneg.mpr l,sub_nonneg.mpr h,hy,by
          simp [chart,coordinates]⟩
      · exact ⟨6,X-Z,Z-Y,Y,sub_nonneg.mpr l,sub_nonneg.mpr k,hy,by
          simp [chart,coordinates]⟩
  · rcases le_total Z X with k | k
    · refine ⟨2,(Y-X)/(d*g.y),(X-Z)/(d*g.y),Z/(e-1),
        div_nonneg (sub_nonneg.mpr h) hf.le,div_nonneg (sub_nonneg.mpr k) hf.le,
        div_nonneg hz he.le, ?_⟩
      change (d*g.y*((X-Z)/(d*g.y)) + (e-1)*(Z/(e-1)),
        d*g.y*((Y-X)/(d*g.y)) + d*g.y*((X-Z)/(d*g.y)) + (e-1)*(Z/(e-1)),
        (e-1)*(Z/(e-1))) = _
      rw [mul_div_cancel₀ _ hf.ne',mul_div_cancel₀ _ hf.ne',mul_div_cancel₀ _ he.ne']
      simp
    · rcases le_total Z Y with l | l
      · refine ⟨3,(Y-Z)/d,(Z-X)/a,X/a,div_nonneg (sub_nonneg.mpr l) hd.le,
          div_nonneg (sub_nonneg.mpr k) ha.le,div_nonneg hx ha.le, ?_⟩
        change (a*(X/a), d*((Y-Z)/d) + a*((Z-X)/a) + a*(X/a),
          a*((Z-X)/a) + a*(X/a)) = _
        rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ ha.ne']
        simp
      · exact ⟨5,Z-Y,Y-X,X,sub_nonneg.mpr l,sub_nonneg.mpr h,hx,by
          simp [chart,coordinates]⟩

end
end FormalChemResearch.RefinedBMV
