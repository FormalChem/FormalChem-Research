import Stage7CClosure.PhaseElementary

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem factorial_eq (n : ℕ) : factorial n = n.factorial := by
  induction n <;> simp [factorial,Nat.factorial, *]

theorem double_has {z : Box} {x : ℝ} (h : Has z (Real.cos x)) (n : ℕ) :
    Has (double z n) (Real.cos (2^n*x)) := by
  induction n with
  | zero => simpa [double] using h
  | succ n ih =>
    rw [double,pow_succ',mul_assoc,Real.cos_two_mul]
    have he := ((ih.mul ih).scale 2).sub one_has
    rw [Nat.cast_ofNat,← sq,mul_comm _ (2:ℝ)] at he
    exact he

theorem paired (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) = ∑ j ∈ Finset.range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

theorem cos_series {y : Box} {x : ℝ} (h : Has y x) (hx : |x| ≤ 1) :
    let p := powers (mul y y)
    let z := Signed.sum (fun j =>
      let v := (p j).down (factorial (2*j))
      if j % 2 == 0 then v else v.neg) 16
    Has (z.inflate (p 16).hi.toNat) (Real.cos x) := by
  intro p z
  have er := Reflect.cos_error hx
  have eq : (∑ i : Fin 32, Reflect.factor i.val*x^i.val/(i.val.factorial:ℝ)) =
      ∑ j : Fin 16, (-1:ℝ)^j.val * (x*x)^j.val / ((2*j.val).factorial:ℝ) := by
    have convert_sum (f : ℕ → ℝ) (n : ℕ) :
        (∑ i : Fin n, f i.val) = ∑ i ∈ Finset.range n, f i := (Finset.sum_range _).symm
    rw [convert_sum (fun i => Reflect.factor i*x^i/(i.factorial:ℝ)) 32,
      convert_sum (fun j => (-1:ℝ)^j*(x*x)^j/((2*j).factorial:ℝ)) 16,
      paired _ 16]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : (2*j+1)%2 ≠ 0 := by omega
    rw [Reflect.factor,Reflect.factor,ite_eq_right h0,ite_eq_left (by omega : 2*j%2=0),
      show 2*j/2=j by omega,pow_mul,sq,zero_mul,zero_div,add_zero]
  rw [eq] at er
  have hsum : Has z (∑ j : Fin 16, (-1:ℝ)^j.val * (x*x)^j.val / ((2*j.val).factorial:ℝ)) := by
    apply sum_has
    intro j
    have hv := ((h.mul h).pow j.val).down (Nat.factorial_pos (2*j.val))
    simp only [factorial_eq,p]
    split
    · rename_i e
      rw [(Nat.even_iff.mpr (beq_iff_eq.mp e)).neg_one_pow,one_mul]
      exact hv
    · rename_i e
      rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp (by simpa using e))).neg_one_pow,
        neg_one_mul,neg_div]
      exact hv.neg
  refine hsum.inflate (er.trans ?_)
  have hh := ((h.mul h).pow 16).toNat (pow_nonneg (mul_self_nonneg _) _)
  rw [← sq,← pow_mul] at hh
  rw [Even.pow_abs (by decide : Even 32)]
  exact hh.2

theorem clipped {a : Box} {x : ℝ} (h : Has a (Real.cos x)) :
    Has ⟨max (-↑unit) a.lo,min (↑unit) a.hi⟩ (Real.cos x) := by
  have e : val unit = 1 := by simp [val,upos.ne']
  have en : val (-↑unit) = -1 := by simp [val,upos.ne']
  have hmax (i j : ℤ) : val (max i j) = max (val i) (val j) := by
    simp [val,max_div_div_right upos.le]
  have hmin (i j : ℤ) : val (min i j) = min (val i) (val j) := by
    simp [val,min_div_div_right upos.le]
  simp only [Has,hmax,hmin,en,e]
  exact ⟨max_le (Real.neg_one_le_cos x) h.1,le_min (Real.cos_le_one x) h.2⟩

theorem cos_has {a : Box} {x : ℝ} (h : Has a x) : Has (cosBox a) (Real.cos x) := by
  have e : val unit = 1 := by simp [val,upos.ne']
  have en : val (-↑unit) = -1 := by simp [val,upos.ne']
  have hl := Real.neg_one_le_cos x
  have hr := Real.cos_le_one x
  rw [cosBox]
  split
  · rename_i ha
    have hy := h.down (by decide : 0 < 2^12)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hy
    have hz : |x/2^12| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^12),div_le_iff₀ (by positivity)]
      refine h.radius.trans ?_
      rw [val,div_le_iff₀ upos,one_mul]
      norm_num
      exact_mod_cast ha
    have ht := double_has (cos_series hy hz) 12
    rw [show (2:ℝ)^12*(x/2^12) = x by ring] at ht
    exact clipped (a := cosApprox a) ht
  · exact ⟨en.le.trans hl,hr.trans e.ge⟩

theorem node_has (i : Fin 17) : Has (node i.val) ((1+lobattoNode i)/2) := by
  have h := (circle_has.scale i.val).down (by decide : 0 < 16)
  rw [Nat.cast_ofNat,mul_comm] at h
  have h' := (one_has.add (cos_has h)).down (by decide : 0 < 2)
  rw [Nat.cast_ofNat] at h'
  exact h'

theorem physical_has {a b : Box} {x y : ℝ} (h : Has a x) (g : Has b y) (i : Fin 17) :
    Has (physical a b i.val) (physNode x y i) := by
  refine Eq.mp (congrArg (Has _) ?_) (h.add ((g.sub h).mul (node_has i)))
  unfold physNode affineMap
  ring

theorem phase_has {t : ℝ} {a : Box} (h : Has a t) (hl : 0 < a.lo) (hr : a.hi ≤ unit) (w : ℕ) :
    Has (phase a w).1 (Real.cos (w/8*Real.log t)) ∧
    Has (phase a w).2 (-Real.sin (w/8*Real.log t)) := by
  have he := ((log_has h hl hr).scale w).down (by decide : 0 < 8)
  rw [Nat.cast_ofNat,show -Real.log t * w / 8 = -(w/8*Real.log t) by ring] at he
  have hp := circle_has.down (by decide : 0 < 2)
  rw [Nat.cast_ofNat] at hp
  have h1 := cos_has he
  have h2 := cos_has (hp.sub he)
  rw [Real.cos_neg] at h1
  rw [Real.cos_pi_div_two_sub,Real.sin_neg] at h2
  exact ⟨h1,h2⟩

end Stage7C.Phase
