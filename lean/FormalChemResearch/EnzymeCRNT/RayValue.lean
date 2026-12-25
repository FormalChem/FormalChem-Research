module

public import FormalChemResearch.EnzymeCRNT.Affine
public import FormalChemResearch.EnzymeCRNT.ProductValue
public import FormalChemResearch.EnzymeCRNT.RayData

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Certificate.Tuple
open FormalChemResearch.EnzymeCRNT.Certificate.Tree FormalChemResearch.EnzymeCRNT.Dual

def read (s : Tuple) (x : ℕ → ℝ) : Sextic :=
  ⟨value x s.a,value x s.b,value x s.c,value x s.d,value x s.e,value x s.f⟩

variable (s : Tuple) (x : ℕ → ℝ)

-- The entries in RayData are untrusted integer polynomials. Each Plane
-- proves the coefficient identities over ℝ before using the sign checks.
theorem evalD : value x s.rayD = (s.read x).rayD := by
  simp only [rayD,sub_value,product_value,read,Sextic.rayD,sq]

theorem evalH : value x s.rayH = (s.read x).rayH (value x s.n) -
    (s.read x).c₁^2 * value x s.n * ((s.read x).p₆ - 6*value x s.n) := by
  simp only [rayH,sub_value,product_value,read,Sextic.rayH,value]
  push_cast
  ring

theorem evalLeafD : value x s.leafD = (s.read x).D₀ := by
  simp only [leafD,sub_value,product_value,read,Sextic.D₀,Sextic.gap,Sextic.Δ]
  ring

theorem evalLeafH : value x s.leafH = (s.read x).conditionalH (value x s.n) := by
  simp only [leafH,sub_value,add_value,product_value,read,Sextic.conditionalH,
    Sextic.H,Sextic.D₀,Sextic.gap,Sextic.Δ,value]
  push_cast
  ring

theorem ray_of_check (hx : ∀ i, 0 ≤ x i) (h : s.rayD.nonneg = true) :
    0 ≤ (s.read x).rayD := by rw [← evalD]; exact value_nonneg x hx _ h

theorem ray_of_difference {base : Tree} (hx : ∀ i, 0 ≤ x i)
    (hh : (s.rayH - base).nonneg = true) (hb : 0 ≤ value x base)
    (hn : 0 ≤ value x s.n) (hf : 6*value x s.n ≤ (s.read x).p₆) :
    0 ≤ (s.read x).rayH (value x s.n) := by
  have h := value_nonneg x hx _ hh
  rw [sub_value,evalH] at h
  exact (mul_nonneg (mul_nonneg (sq_nonneg _) hn) (sub_nonneg.mpr hf)).trans
    (sub_nonneg.mp (hb.trans (sub_nonneg.mp h)))

theorem ray_of_H (hx : ∀ i, 0 ≤ x i)
    (hh : s.rayH.nonneg = true) (hn : 0 ≤ value x s.n)
    (hf : 6*value x s.n ≤ (s.read x).p₆) :
    0 ≤ (s.read x).rayH (value x s.n) := by
  have h := value_nonneg x hx _ hh
  rw [evalH] at h
  exact (mul_nonneg (mul_nonneg (sq_nonneg _) hn) (sub_nonneg.mpr hf)).trans (sub_nonneg.mp h)

end FormalChemResearch.EnzymeCRNT.Certificate.Tuple
namespace FormalChemResearch.EnzymeCRNT.Dual

theorem core_D {p : Params} (hp : CorePositive p) (hn : N₆ p ≤ (coefficients p).p₆)
    (hd : 0 ≤ (coefficients p).D₀) : Upper p := by
  obtain ⟨a,c,e,_,n⟩ := core_coefficients hp
  have h := core_stable hp
  exact (coefficients p).upper_bound_D₀ a (Sextic.discriminant_nonneg h a)
    ((Sextic.interlace h a c e).2.2.1.trans_le (n.trans hn)) e.le hd hn

theorem core_H {p : Params} (hp : CorePositive p) (hb : Band p)
    (hd : 0 ≤ (coefficients p).conditionalH (N₆ p)) : Upper p := by
  obtain ⟨a,c,e,_,n⟩ := core_coefficients hp
  have h := core_stable hp
  exact (coefficients p).upper_bound_conditional n a (Sextic.discriminant_nonneg h a)
    ((Sextic.interlace h a c e).2.2.1.trans_le n) hb hd

theorem core_of_fields {p : Params} (ha : 0 < p.a) (hb : 0 ≤ p.b4) (hd : 0 ≤ p.b10)
    (hc : 0 < p.c) (he : 0 ≤ p.e1) (hg : 0 ≤ p.e4) (hf : 0 ≤ p.f7) (hl : 0 ≤ p.f10)
    (hu : 0 ≤ p.u2) (hw : 0 < p.u3) (hv : 0 ≤ p.v5) (hz : 0 < p.v6)
    (hr : 0 ≤ p.x8) (ht : 0 < p.x9) (hy : 0 ≤ p.y11) (hq : 0 < p.y12) :
    CorePositive p :=
  ⟨⟨ha,he,hu,hw,hg,add_pos_of_nonneg_of_pos hv hz⟩,
   ⟨hc,hf,hr,ht,hl,add_pos_of_nonneg_of_pos hy hq⟩,hb,hd,hz,hq,hv,hy⟩
