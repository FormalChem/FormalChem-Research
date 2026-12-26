module

public import FormalChemResearch.PerdewSunFx.BasicForms


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

open Minorant
set_option maxHeartbeats 6000000

theorem endpoint_sizes (p : ℕ) :
    |((unpack p).l:ℤ)| ≤ 2^52 ∧ |((unpack p).r:ℤ)| ≤ 2^52 := by
  unfold unpack
  simp only [abs_of_nonneg (Int.natCast_nonneg _)]
  constructor <;> omega

theorem ordinate_size (p i : ℕ) : |digit p i| ≤ 2^112 := by
  unfold digit
  rw [abs_le]; omega

theorem stretch_form (p : ℕ) (x y : ℝ) :
    Form x y 0 0 380 (stretch p) (Profile.factor p) := by
  obtain ⟨ha,hb⟩ := endpoint_sizes p
  rw [abs_le] at ha hb
  have he : |((unpack p).r:ℤ)-(unpack p).l| ≤ 2^52 := by rw [abs_le];omega
  have hh : |stretch p| ≤ 2^380 := by
    unfold stretch
    rw [abs_mul,abs_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 5)
      (abs_nonneg _)).trans (by norm_num)
  simpa only [stretch,Profile.factor,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    Int.cast_natCast,Int.cast_ofNat] using Form.const (x:=x) (y:=y) hh

theorem coeff_five (p i : ℕ) : |5*digit p i| ≤ 2^116 := by
  rw [abs_mul]
  have := ordinate_size p i
  norm_num;omega

theorem coeff_ten (p i : ℕ) : |10*digit p i| ≤ 2^116 := by
  rw [abs_mul]
  have := ordinate_size p i
  norm_num;omega

theorem quint_form {x y n d : ℝ} {N D : ℤ} (p : ℕ)
    (hn : Form x y 1 1 83 N n) (hd : Form x y 1 1 82 D d) :
    Form x y 5 5 800 (quint p N D) (Profile.homogeneous p n d) := by
  obtain ⟨hl,hr⟩ := endpoint_sizes p
  have hN : Form x y 1 1 113 (10^9*N) (10^9*n) := by
    have ht := scaled_form (b:=30) (c:=10^9) hn (by norm_num)
    rw [Int.cast_pow,Int.cast_ofNat] at ht
    exact ht
  have hX : Form x y 1 1 135 (10^9*N-(unpack p).l*D) (10^9*n-(unpack p).l*d) := by
    have ht := hN.sub (scaled_form hd hl)
    rw [Int.cast_natCast] at ht
    exact ht
  have hY : Form x y 1 1 135 ((unpack p).r*D-10^9*N) ((unpack p).r*d-10^9*n) := by
    have ht := (scaled_form hd hr).sub hN
    rw [Int.cast_natCast] at ht
    exact ht
  have h₀ := scaled_form (hY.pow 5) (ordinate_size p 0)
  have h₁ := (scaled_form hX (coeff_five p 1)).mul (hY.pow 4)
  have h₂ := (scaled_form (hX.pow 2) (coeff_ten p 2)).mul (hY.pow 3)
  have h₃ := (scaled_form (hX.pow 3) (coeff_ten p 3)).mul (hY.pow 2)
  have h₄ := (scaled_form (hX.pow 4) (coeff_five p 4)).mul hY
  have h₅ := scaled_form (hX.pow 5) (ordinate_size p 5)
  have h := ((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅
  simpa only [quint,Profile.homogeneous,value,unpack,Int.cast_mul,Int.cast_ofNat] using
    h.relax (b:=800) (by decide)

theorem charge_form {x y n m d : ℝ} {N M D : ℤ} (p q : ℕ)
    (hn : Form x y 1 1 83 N n) (hm : Form x y 1 1 83 M m)
    (hd : Form x y 1 1 82 D d) :
    Form x y 8 8 1430 (charge p q N M D) (Profile.cleared p q n m d) := by
  have hp := ((hm.pow 3).mul (quint_form p hn hd)).mul (stretch_form q x y)
  have hq := ((hn.pow 3).mul (quint_form q hm hd)).mul (stretch_form p x y)
  exact hp.add hq

end Replay

end FormalChemResearch.PerdewSunFx.D128
