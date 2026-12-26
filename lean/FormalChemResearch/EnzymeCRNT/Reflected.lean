module

public import FormalChemResearch.EnzymeCRNT.Exceptional
public import FormalChemResearch.EnzymeCRNT.Cubic

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

def mirror (p : Params) : Params :=
  ⟨p.c,p.b10,p.b4,p.a,p.f7,p.f10,p.e1,p.e4,p.x8,p.x9,p.y11,p.y12,p.u2,p.u3,p.v5,p.v6⟩

theorem mirror_core {p : Params} (hp : CorePositive p) : CorePositive (mirror p) := by
  obtain ⟨l,r,b,d,z,q,v,y⟩ := hp
  exact ⟨r,l,d,b,q,z,y,v⟩

theorem mirror_coeff (p : Params) : coefficients (mirror p) = coefficients p := by
  have he : leftBranch (mirror p) = rightBranch p := rfl
  have hf : rightBranch (mirror p) = leftBranch p := rfl
  simp only [coefficients,he,hf]
  simp only [mirror]
  congr 1 <;> ring

theorem mirror_N (p : Params) : N₆ (mirror p) = N₆ p := by
  simp only [N₆,L₁,L₂,mirror]
  ring

theorem cubic_upper {p : Params} (hp : CorePositive p) (hb : p.b4 = 0) (hd : p.b10 = 0)
    (h : Band p) : Upper p := by
  unfold Band at h
  rw [constant_term] at h
  unfold Upper
  linarith only [cubic_leaf hp hb hd h,(core_coefficients hp).2.2.2.2]

theorem zero_upper {p : Params} (hp : CorePositive p) (hb : p.b4 = 0) (hl : p.f10 = 0)
    (hg : p.e4 = 0) : Upper p := zero_leaf hp (by simp [N₆,hb,hl,hg])

theorem band_edge_of_check (check : Certificate.envelope.nonneg = true) : EdgeEstimate := by
  intro p hp h
  have he := envelope_nonneg check p hp
  rw [bandPolynomial,← constant_term,h,sub_self,mul_zero,add_zero] at he
  exact core_D hp (by linarith only [h,(core_coefficients hp).2.2.2.2]) he
