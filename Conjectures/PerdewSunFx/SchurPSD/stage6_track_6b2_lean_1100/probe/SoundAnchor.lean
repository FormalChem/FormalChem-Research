import PerdewSunSchurPSD6Cert.M1IntSoundness
import PerdewSunSchurPSD6Cert.AnchorCore
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace PerdewSunSchurPSD6Cert.Gate
open M1IntExp HermiteTaylor

theorem power_pos (a b : ℕ) : 0 < power a b := by
  unfold power
  split <;> decide

theorem entry_exp (e : Entry) (h : e.check = true) :
    readQ e.lo ^ power e.p.zn e.p.zd ≤ Real.exp (-(e.p.zn/(e.p.zd:ℝ))) ∧
    Real.exp (-(e.p.zn/(e.p.zd:ℝ))) ≤ readQ e.hi ^ power e.p.zn e.p.zd := by
  simp only [Entry.check,Point.valid,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,_⟩,_⟩,_⟩,hcap⟩,hl⟩,hh⟩,_⟩ := h
  let k := power e.p.zn e.p.zd
  have hk : 0 < k := power_pos _ _
  have hz : 0 < e.p.zd := by
    have hq : 0 < q := by decide
    unfold Point.zd
    exact Nat.mul_pos (Nat.mul_pos hd hq) hq
  let a : Anchor := ⟨e.p.zn,k*e.p.zd,e.lo,e.hi⟩
  have ha : a.check = true := by
    simp only [Anchor.check,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq]
    exact ⟨⟨⟨Nat.mul_pos hk hz,hcap⟩,hl.le⟩,hh.ge⟩
  have eq : (k:ℝ)*(a.num/(a.den:ℝ)) = e.p.zn/(e.p.zd:ℝ) := by
    dsimp only [a]
    rw [Nat.cast_mul]
    field_simp
  have hs := anchor_multiple a ha k
  rw [eq] at hs
  exact hs

theorem outer_product {a b l h L H : ℝ} (hl : 0 ≤ l) (hL : 0 ≤ L)
    (ha : l ≤ a ∧ a ≤ h) (hb : L ≤ b ∧ b ≤ H) :
    l*L ≤ a*b ∧ a*b ≤ h*H :=
  ⟨mul_le_mul ha.1 hb.1 hL (hl.trans ha.1),
    mul_le_mul ha.2 hb.2 (hL.trans hb.1) (hl.trans (ha.1.trans ha.2))⟩

end PerdewSunSchurPSD6Cert.Gate
