module

public import FormalChemResearch.RefinedBMV.Charts

@[expose] public section
namespace FormalChemResearch.RefinedBMV
noncomputable section

/-- Decimal digits encode multiplicities of the three eigenvalues. -/
abbrev Weight := ℕ → ℝ

def orbit (w : Weight) (x y z p q r t : ℝ) : ℝ :=
  w 014 * z^3*p +
  w 023 * z*p*(z*y+p) +
  w 032 * y*p*(y*z+p) +
  w 041 * y^3*p +
  w 104 * z^3*q +
  w 113 * 2*z*(p*q+z*t) +
  w 122 * (p*(y*q+z*r)+2*(y*z+p)*t) +
  w 131 * 2*y*(p*r+y*t) +
  w 140 * y^3*r +
  w 203 * z*q*(z*x+q) +
  w 212 * (q*(x*p+z*r)+2*(x*z+q)*t) +
  w 221 * (r*(x*p+y*q)+2*(x*y+r)*t) +
  w 230 * y*r*(y*x+r) +
  w 302 * x*q*(x*z+q) +
  w 311 * 2*x*(q*r+x*t) +
  w 320 * x*r*(x*y+r) +
  w 401 * x^3*q +
  w 410 * x^3*r

def scale {R : Type} [CommRing R] (w : ℕ → R) (X Y Z : R) : ℕ → R :=
  fun i => w i * X^(i/100) * Y^(i/10%10) * Z^(i%10)

def row {R : Type} [CommRing R] (w : ℕ → R) : Fin 6 → R
  | 0 => w 032 + 3*w 041 + w 122 - 2*w 131 + w 140 + w 212 - 2*w 221 + w 230 + w 302 - 2*w 311 + w 320 + 3*w 401 + w 410
  | 1 => 3*w 023 + 3*w 032 + 2*w 113 - 4*w 122 + 2*w 131 + w 203 - w 212 - w 221 + w 230 + 2*w 302 - 4*w 311 + 2*w 320 + 3*w 401 + 3*w 410
  | 2 => 3*w 014 + w 023 + w 104 - 2*w 113 + w 122 + w 203 - 2*w 212 + w 221 + w 302 - 2*w 311 + w 320 + w 401 + 3*w 410
  | 3 => w 023 + 2*w 032 + 3*w 041 + 2*w 113 - w 122 - 4*w 131 + 3*w 140 + 3*w 203 - 4*w 212 - w 221 + 2*w 230 + 3*w 302 + 2*w 311 + w 320
  | 4 => 3*w 014 + 2*w 023 + w 032 + 3*w 104 - 4*w 113 - w 122 + 2*w 131 + 2*w 203 - w 212 - 4*w 221 + 3*w 230 + w 302 + 2*w 311 + 3*w 320
  | 5 => w 014 + w 023 + w 032 + w 041 + 3*w 104 - 2*w 113 - 2*w 122 - 2*w 131 + 3*w 140 + w 203 + w 212 + w 221 + w 230

def Rows (w : Weight) : Prop :=
  ∀ X Y Z : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ Z → ∀ i, 0 ≤ row (scale w X Y Z) i

def ChartBound (g : Gaps) (w : Weight) (q : Fin 7) (i : Fin 6) : Prop :=
  ∀ s v z : ℝ, 0 ≤ s → 0 ≤ v → 0 ≤ z →
    let p := chart g q s v z
    0 ≤ row (scale w p.1 p.2.1 p.2.2) i

theorem rows_of_charts {g : Gaps} {w : Weight}
    (cert : ∀ q i, ChartBound g w q i) : Rows w := by
  intro X Y Z hX hY hZ i
  obtain ⟨q,s,v,z,hs,hv,hz,e⟩ := chart_cover g hX hY hZ
  have h := cert q i s v z hs hv hz
  rw [e] at h
  exact h

def simplex (w : Weight) (s h u v : ℝ) : ℝ :=
  (w 140) * h*s^4 +
  (w 104) * s^4*u +
  (2*w 230) * h^2*s^3 +
  (row w 5) * h*s^3*u +
  (3*w 140 + w 230) * h*s^3*v +
  (2*w 203) * s^3*u^2 +
  (3*w 104 + w 203) * s^3*u*v +
  (2*w 320) * h^3*s^2 +
  (row w 4) * h^2*s^2*u +
  (3*w 230 + 3*w 320) * h^2*s^2*v +
  (row w 3) * h*s^2*u^2 +
  (row w 3/2 + row w 4/2 + 3*row w 5/2) * h*s^2*u*v +
  (3*w 140 + 2*w 230 + w 320) * h*s^2*v^2 +
  (2*w 302) * s^2*u^3 +
  (3*w 203 + 3*w 302) * s^2*u^2*v +
  (3*w 104 + 2*w 203 + w 302) * s^2*u*v^2 +
  (w 410) * h^4*s +
  (row w 2) * h^3*s*u +
  (w 320 + 3*w 410) * h^3*s*v +
  (row w 1) * h^2*s*u^2 +
  (row w 1/2 + 3*row w 2/2 + row w 4/2) * h^2*s*u*v +
  (w 230 + 2*w 320 + 3*w 410) * h^2*s*v^2 +
  (row w 0) * h*s*u^3 +
  (3*row w 0/2 + row w 1/2 + row w 3/2) * h*s*u^2*v +
  (row w 0/2 + row w 1/3 + row w 2/2 + row w 3/3 + row w 4/3 + row w 5/2) * h*s*u*v^2 +
  (w 140 + w 230 + w 320 + w 410) * h*s*v^3 +
  (w 401) * s*u^4 +
  (w 302 + 3*w 401) * s*u^3*v +
  (w 203 + 2*w 302 + 3*w 401) * s*u^2*v^2 +
  (w 104 + w 203 + w 302 + w 401) * s*u*v^3 +
  (w 014) * h^4*u +
  (2*w 023) * h^3*u^2 +
  (3*w 014 + w 023) * h^3*u*v +
  (2*w 032) * h^2*u^3 +
  (3*w 023 + 3*w 032) * h^2*u^2*v +
  (3*w 014 + 2*w 023 + w 032) * h^2*u*v^2 +
  (w 041) * h*u^4 +
  (w 032 + 3*w 041) * h*u^3*v +
  (w 023 + 2*w 032 + 3*w 041) * h*u^2*v^2 +
  (w 014 + w 023 + w 032 + w 041) * h*u*v^3

set_option maxHeartbeats 12000000 in
theorem simplex_identity (w : Weight) (s h u v : ℝ) :
    orbit w (h+u+v) (s+u+v) (s+h+v) (h*u) (s*u) (s*h) (-s*h*u) =
    simplex w s h u v := by
  simp only [orbit,simplex,row]
  ring

set_option maxHeartbeats 4000000 in
theorem simplex_nonneg {w : Weight} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ row w i)
    {s h u v : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ simplex w s h u v := by
  have h014 := hw 014
  have h023 := hw 023
  have h032 := hw 032
  have h041 := hw 041
  have h104 := hw 104
  have h113 := hw 113
  have h122 := hw 122
  have h131 := hw 131
  have h140 := hw 140
  have h203 := hw 203
  have h212 := hw 212
  have h221 := hw 221
  have h230 := hw 230
  have h302 := hw 302
  have h311 := hw 311
  have h320 := hw 320
  have h401 := hw 401
  have h410 := hw 410
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have r3 := hr 3
  have r4 := hr 4
  have r5 := hr 5
  unfold simplex
  positivity

end
end FormalChemResearch.RefinedBMV
