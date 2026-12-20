import InteriorCalculus

namespace RefinedBMV.AllNCubic

/-- A sparse monomial using the eight exponents from finite_form.py. -/
structure ExpMonomial where
  betaRate : ℤ
  gapRate : ℤ
  betaStep : ℕ
  gapStep : ℕ
  alphaPower : ℕ
  betaPower : ℕ
  gapPower : ℕ
  epsPower : ℕ
  coeff : ℚ

noncomputable section
/-- Continuous gap at the endpoint of the epsilon interval used by uniform jets. -/
def continuousGap (ε s : ℝ) := if ε = 0 then s else gapL ε s

theorem continuousGap_integral (ε s : ℝ) :
    continuousGap ε s = s*∫ t in (0:ℝ)..1, Real.exp ((-ε*s)*t) := by
  by_cases h : ε = 0
  · simp [continuousGap,h]
  · simpa [continuousGap,h] using gapL_integral h s

theorem continuousGap_continuous (s : ℝ) : Continuous (fun ε => continuousGap ε s) := by
  simp_rw [continuousGap_integral]
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => Real.exp ((-p.1*s)*p.2))
  fun_prop

def signedChoose (k i : ℕ) : ℝ := (-1)^i * k.choose i

theorem gapPower_expansion {ε : ℝ} (he : 0 < ε) (s : ℝ) (d : ℕ) :
    continuousGap ε s ^ d = (∑ i ∈ Finset.range (d+1),
      signedChoose d i * Real.exp ((-ε*(i:ℝ))*s)) / ε^d := by
  simp only [continuousGap,he.ne',ite_false,gapL,div_pow]
  congr 1
  rw [show 1-Real.exp (-ε*s) = (-1)*Real.exp (-ε*s)+1 by ring,add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,one_pow,mul_one,← Real.exp_nat_mul,signedChoose]
  rw [show (i:ℝ)*(-ε*s) = -ε*(i:ℝ)*s by ring]
  ring

namespace ExpMonomial

def value (m : ExpMonomial) (ε β q : ℝ) : ℝ :=
  m.coeff * Real.exp ((m.betaRate*β+m.gapRate*q)/3-ε*(m.betaStep*β+m.gapStep*q)) *
  continuousGap ε (β+q)^m.alphaPower * continuousGap ε β^m.betaPower * continuousGap ε q^m.gapPower * ε^m.epsPower

private def jetPow (f : InteriorJet) : ℕ → InteriorJet
  | 0 => InteriorJet.ofX (Jet.const 1)
  | k+1 => (jetPow f k).mul f

private theorem jetPow_val (f : InteriorJet) (k : ℕ) (x y : ℝ) :
    (jetPow f k).val x y = (f.val x y)^k := by
  induction k with
  | zero => simp [jetPow,InteriorJet.ofX,Jet.const]
  | succ k ih => simp only [jetPow,InteriorJet.mul,ih,pow_succ]

def chartJet (m : ExpMonomial) (ε : ℝ) (he : 0 < ε) : InteriorJet :=
  let r : ℝ := m.betaRate/3-ε*m.betaStep
  let s : ℝ := m.gapRate/3-ε*m.gapStep
  let E := InteriorJet.rate r (r-s)
  let l := ellJet ε he
  let a := jetPow (InteriorJet.ofX l) m.alphaPower
  let b := jetPow (InteriorJet.ofBeta l) m.betaPower
  let q := jetPow (InteriorJet.ofQ l) m.gapPower
  (((E.mul a).mul b).mul q).smul ((m.coeff:ℝ)*ε^m.epsPower)

theorem chartJet_val (m : ExpMonomial) (ε : ℝ) (he : 0 < ε) (x y : ℝ) :
    (m.chartJet ε he).val x y = m.value ε (x+y) (-y) := by
  simp only [chartJet,InteriorJet.smul,InteriorJet.mul,jetPow_val,InteriorJet.ofX,
    InteriorJet.ofBeta,InteriorJet.ofQ,ellJet,InteriorJet.rate,value,continuousGap,he.ne',ite_false,add_neg_cancel_right]
  rw [show ((m.betaRate:ℝ)/3-ε*m.betaStep)*x +
      ((m.betaRate/3-ε*m.betaStep)-(m.gapRate/3-ε*m.gapStep))*y =
    ((m.betaRate:ℝ)*(x+y)+m.gapRate*(-y))/3-ε*(m.betaStep*(x+y)+m.gapStep*(-y)) by ring]
  ring

/-- Exact finite two-rate representation after expanding the three gap powers. -/
theorem finite_rates (m : ExpMonomial) {ε : ℝ} (he : 0 < ε) (β q : ℝ) :
    m.value ε β q =
      ((m.coeff:ℝ)*ε^m.epsPower/ε^(m.alphaPower+m.betaPower+m.gapPower)) *
      (∑ i ∈ Finset.range (m.alphaPower+1), ∑ j ∈ Finset.range (m.betaPower+1),
        ∑ k ∈ Finset.range (m.gapPower+1),
          signedChoose m.alphaPower i*signedChoose m.betaPower j*signedChoose m.gapPower k *
          Real.exp (((m.betaRate:ℝ)/3-ε*(m.betaStep+i+j))*β +
            ((m.gapRate:ℝ)/3-ε*(m.gapStep+i+k))*q)) := by
  unfold value
  rw [gapPower_expansion he,gapPower_expansion he,gapPower_expansion he]
  let E := Real.exp (((m.betaRate:ℝ)*β+m.gapRate*q)/3-ε*(m.betaStep*β+m.gapStep*q))
  have h (i j k : ℕ) : E*Real.exp ((-ε*(i:ℝ))*(β+q))*Real.exp ((-ε*(j:ℝ))*β)*
      Real.exp ((-ε*(k:ℝ))*q) =
      Real.exp (((m.betaRate:ℝ)/3-ε*(m.betaStep+i+j))*β+
                ((m.gapRate:ℝ)/3-ε*(m.gapStep+i+k))*q) := by
    dsimp [E]
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1; ring
  simp_rw [← h]
  simp only [pow_add]
  field_simp [he.ne']
  simp only [Finset.sum_mul,Finset.mul_sum]
  dsimp only [E]
  have swap (s t v : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ k ∈ v, ∑ j ∈ t, ∑ i ∈ s, f i j k) = ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ v, f i j k := by
    calc
      _ = ∑ k ∈ v, ∑ i ∈ s, ∑ j ∈ t, f i j k := by
        apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      _ = ∑ i ∈ s, ∑ k ∈ v, ∑ j ∈ t, f i j k := Finset.sum_comm
      _ = _ := by apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
  rw [swap]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

end ExpMonomial

theorem gapL_add {ε : ℝ} (he : ε ≠ 0) (β q : ℝ) :
    gapL ε (β+q) = gapL ε β + Real.exp (-ε*β)*gapL ε q := by
  unfold gapL
  rw [mul_add,Real.exp_add]
  field_simp
  ring

end
end RefinedBMV.AllNCubic
