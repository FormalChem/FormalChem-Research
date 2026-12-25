module

public import FormalChemResearch.UniversalIonization.Estimates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


def modes (x : ℝ) := ⌈31/100*x^14⌉₊

theorem mode_count {x : ℝ} (hx : 50 ≤ x^3) :
    x^42 ≤ 36*(modes x : ℝ)^3 ∧ (modes x : ℝ) ≤ 8/25*x^14 := by
  obtain ⟨h1,h4⟩ := large_scale hx
  have hp : 0 < x := by linarith
  have h14 : 100 ≤ x^14 := by
    linarith only [h4, pow_le_pow_right₀ h1 (by decide : 4 ≤ 14)]
  unfold modes
  constructor
  · have h := Nat.le_ceil (31/100*x^14)
    linarith only [pow_le_pow_left₀ (by positivity) h 3, pow_pos hp 42]
  · linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 31/100*x^14), h14]

theorem box_energy {x r : ℝ} (hx : 50 ≤ x^3) (hr : 0 < r) :
    3/2*Real.pi^2*(10*(modes x : ℝ)/r)^2 ≤ 154*x^28/r^2 := by
  have hm := (mode_count hx).2
  have hπ : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc
    _ ≤ 3/2*10*(10*(8/25*x^14)/r)^2 := by gcongr
    _ ≤ _ := by field_simp; nlinarith only [show 0 ≤ x^28 by positivity]

theorem occupation {z m retained : ℝ} (hz : 0 < z) (hm : 0 ≤ m)
    (hl : m ≤ retained) (hu : retained ≤ z) :
    ∃! α : ℝ, α ∈ Set.Icc (0:ℝ) 1 ∧ α ≤ (z-m)/z ∧ retained + α*z = z := by
  refine ⟨(z-retained)/z, ⟨⟨div_nonneg (sub_nonneg.mpr hu) hz.le,
    (div_le_iff₀ hz).mpr (by linarith)⟩, div_le_div_of_nonneg_right (by linarith) hz.le,
    by rw [div_mul_cancel₀ _ hz.ne']; ring⟩, ?_⟩
  intro a ha
  exact (eq_div_iff hz.ne').mpr (by linarith only [ha.2.2])

theorem weighted_filling {x N r α D : ℝ} (hr : 0 < r) (hn : 0 ≤ N)
    (hN : N ≤ 2*x^42) (hα : α*x^42 ≤ D) :
    Real.pi^2*N/(8*(r/100)^2) + α*x^42*(154*x^28/r^2) ≤
      (25000*x^42 + 154*x^28*D)/r^2 := by
  have hπ : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hπ hn, hN,
    mul_le_mul_of_nonneg_right hα (show 0 ≤ x^28 by positivity)]

theorem nuclear_bound {x N A D : ℝ} (hx : 0 < x) (hn : 0 ≤ N) (hN : N ≤ 2*x^42)
    (hd : 0 ≤ D) (hs : x^42/3*A+D ≤ 8/9*(11449/10000)*(x^42)^2*N^(1/3 : ℝ)) :
    A ≤ 4*x^56 := by
  have hc : N^(1/3 : ℝ) ≤ 13/10*x^14 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    rw [← Real.rpow_mul_natCast hn]
    norm_num
    linarith only [hN, pow_pos hx 42]
  apply le_of_mul_le_mul_left _ (pow_pos hx 42)
  linarith only [hs, hd, mul_le_mul_of_nonneg_left hc (pow_pos hx 84).le, pow_pos hx 98]

end UniversalIonization
