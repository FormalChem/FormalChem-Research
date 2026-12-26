module

public import FormalChemResearch.EnzymeCRNT.Pointwise

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

def CorePositive (p : Params) :=
  (leftBranch p).Positive ∧ (rightBranch p).Positive ∧
  0 ≤ p.b4 ∧ 0 ≤ p.b10 ∧ 0 < p.v6 ∧ 0 < p.y12 ∧ 0 ≤ p.v5 ∧ 0 ≤ p.y11

theorem core_positive {p : Params} (hp : p.Positive) : CorePositive p := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  exact ⟨⟨a,e.le,u.le,w,g.le,add_pos v z⟩,⟨c,f.le,r.le,t,l.le,add_pos y q⟩,
    b.le,d.le,z,q,v.le,y.le⟩

theorem core_stable {p : Params} (hp : CorePositive p) : (coefficients p).Stable := by
  obtain ⟨hL,hR,b,d,z,q,_,_⟩ := hp
  intro s hs
  rw [← gPlus_eval]
  by_cases hh : 0 < p.b4 ∨ 0 < p.b10
  · exact combine_nonzero hL hR b d (mul_nonneg d q.le) (mul_nonneg b z.le) hh hs
  push Not at hh
  have hb := le_antisymm hh.1 b
  have hd := le_antisymm hh.2 d
  rcases lt_trichotomy s.im 0 with e | e | e
  · have ne (A : Branch) (ha : A.Positive) : A.h s ≠ 0 := by
      have he := (A.signs (star s) ha hs (by simp [e])).h_ne
      have eq : A.h (star s) = star (A.h s) := by simp [Branch.h,Branch.p]
      exact fun hz => he (by rw [eq,hz,star_zero])
    simpa [gPlus,combine,hb,hd] using mul_ne_zero (ne _ hL) (ne _ hR)
  · have he : (s.re : ℂ) = s := by apply Complex.ext <;> simp [e]
    exact he ▸ combine_real hL hR b d (mul_nonneg d q.le) (mul_nonneg b z.le) hs
  · simpa [gPlus,combine,hb,hd] using mul_ne_zero
      (((leftBranch p).signs s hL hs e).h_ne) (((rightBranch p).signs s hR hs e).h_ne)

theorem core_coefficients {p : Params} (hp : CorePositive p) :
    0 < (coefficients p).c₁ ∧ 0 < (coefficients p).c₃ ∧ 0 < (coefficients p).p₅ ∧
    0 < (coefficients p).p₆ ∧ 0 ≤ N₆ p := by
  obtain ⟨hL,hR,b,d,z,q,_,_⟩ := hp
  obtain ⟨ll,la,lb,lc,le,lf,lt,_⟩ := Branch.bounds hL
  obtain ⟨rl,ra,rb,rc,re,rf,rt,_⟩ := Branch.bounds hR
  simp only [coefficients]
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
  obtain ⟨a,_,_,_,g,_⟩ := hL
  obtain ⟨c,_,_,_,l,_⟩ := hR
  simp only [leftBranch,rightBranch,Branch.ell] at a c g l ll rl
  unfold N₆ L₁ L₂
  positivity

theorem zero_leaf {p : Params} (hp : CorePositive p) (hn : N₆ p = 0) : Upper p := by
  obtain ⟨h₁,h₃,h₅,_⟩ := core_coefficients hp
  unfold Upper
  rw [hn]
  exact (Sextic.interlace (core_stable hp) h₁ h₃ h₅).2.2.2.le
