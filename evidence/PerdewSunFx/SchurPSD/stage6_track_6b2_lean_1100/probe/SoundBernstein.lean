import PerdewSunSchurPSD6Cert.M1IntBernsteinReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set PerdewSunSchurPSD PerdewSunSchurPSD.MellinInterval
namespace PerdewSunSchurPSD6Cert.HermiteTaylor

theorem lane_bound_six : 30 * (2*2^95) * 256^12 < (2:ℕ)^255 := by decide +kernel
theorem lane_bound_eight : 47 * (2*2^95) * 256^16 < (2:ℕ)^255 := by decide +kernel

theorem mask_lane {encoded mask i : ℕ} (h : encoded &&& mask = mask)
    (hm : mask.testBit (256*i+255) = true) :
    (encoded / 2^(256*i)) % (2^256) ≥ 2^255 := by
  have ht := congrArg (fun z : ℕ => z.testBit (256*i+255)) h
  simp only [Nat.testBit_and, hm, Bool.and_true] at ht
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add, ← Nat.div_div_eq_div_mul] at ht
  change (encoded / 2^(256*i)) % (2^256) ≥ 2^255
  omega

theorem lane_sign {encoded mask i : ℕ} {v : ℤ}
    (h : encoded &&& mask = mask)
    (hm : mask.testBit (256*i+255) = true)
    (he : (((encoded / 2^(256*i)) % (2^256) : ℕ) : ℤ) = 2^255 + v) :
    0 ≤ v := by
  have hs := mask_lane h hm
  omega

theorem carry_guard {v : ℤ} (h : |v| < 2^255) :
    0 ≤ 2^255 + v ∧ 2^255 + v < 2^256 := by
  rw [abs_lt] at h
  omega

theorem profile_envelope {k : Knot} {ks : List Knot} (h : chain k ks)
    {a b c d t u D K E : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : t ∈ Icc a b) (hu : u ∈ Icc c d)
    (hl : D ≤ profile k ks c) (hr : D ≤ profile k ks d)
    (hk : ∀ z ∈ ks, z.x ∈ Icc c d → D ≤ z.h)
    (hL : K ≤ profile k ks (a*c)) (hR : K ≤ profile k ks (b*d))
    (hK : ∀ z ∈ ks, z.x ∈ Icc (a*c) (b*d) → K ≤ z.h) (hn : 0 ≤ K)
    (hE : E ≤ D+a^6*K) : E ≤ profile k ks u + t^6 * profile k ks (t*u) :=
  hE.trans (two_floors h (ha.trans ht.1) ht ha hu hc hl hr hk hL hR hK hn)

end PerdewSunSchurPSD6Cert.HermiteTaylor
