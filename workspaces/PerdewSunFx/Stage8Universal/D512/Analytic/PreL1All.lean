import Stage8Universal.D512.Analytic.Decode
import Stage8Universal.D512.Analytic.PreL1_0
import Stage8Universal.D512.Analytic.PreL1_1
import Stage8Universal.D512.Analytic.PreL1_2
import Stage8Universal.D512.Analytic.PreL1_3
import Stage8Universal.D512.Analytic.PreL1_4
import Stage8Universal.D512.Analytic.PreL1_5
import Stage8Universal.D512.Analytic.PreL1_6
import Stage8Universal.D512.Analytic.PreL1_7
import Stage8Universal.D512.Analytic.PreL1_8
import Stage8Universal.D512.Analytic.PreL1_9
import Stage8Universal.D512.Analytic.PreL1_10
import Stage8Universal.D512.Analytic.PreL1_11
import Stage8Universal.D512.Analytic.PreL1_12
import Stage8Universal.D512.Analytic.PreL1_13
import Stage8Universal.D512.Analytic.PreL1_14
import Stage8Universal.D512.Analytic.PreL1_15
import Stage8Universal.D512.Analytic.PreL1_16
import Stage8Universal.D512.Analytic.PreL1_17
import Stage8Universal.D512.Analytic.PreL1_18
import Stage8Universal.D512.Analytic.PreL1_19
import Stage8Universal.D512.Analytic.PreL1_20
import Stage8Universal.D512.Analytic.PreL1_21
import Stage8Universal.D512.Analytic.PreL1_22
import Stage8Universal.D512.Analytic.PreL1_23
import Stage8Universal.D512.Analytic.PreL1_24
import Stage8Universal.D512.Analytic.PreL1_25
import Stage8Universal.D512.Analytic.PreL1_26
import Stage8Universal.D512.Analytic.PreL1_27
import Stage8Universal.D512.Analytic.PreL1_28
import Stage8Universal.D512.Analytic.PreL1_29
import Stage8Universal.D512.Analytic.PreL1_30
import Stage8Universal.D512.Analytic.PreL1_31

namespace Stage8Universal.D512.Basis
open _root_.Stage8Universal.Core Contraction Finset AxisCheck

private def fwd (a : List Int) : Nat :=
  a.foldr (fun (z : Int) (w : Nat) => (z + (offset : Int)).toNat + (w * 2^144)) 0

private theorem fwd_cons (z : Int) (l : List Int) :
    fwd (z :: l) = (z + (offset : Int)).toNat + fwd l * 2^144 := by
  rw [fwd, List.foldr_cons]
  rfl

private theorem foldr_limb (l : List Int) (k : Nat)
    (hb : ∀ i (hi : i < l.length), -((offset : Int)) ≤ l[i] ∧ l[i] ≤ (offset : Int))
    (hk : k < l.length) :
    ((fwd l / (2^144)^k) % 2^144) = (l[k] + (offset : Int)).toNat := by
  have hoff : (offset : Int) = 2^61 := by unfold offset; norm_num
  induction l generalizing k with
  | nil => simp at hk
  | cons z l ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, pow_zero, Nat.div_one]
      rw [fwd_cons]
      have hz := hb 0 (by simp)
      simp only [List.getElem_cons_zero] at hz
      have hzbound : 0 ≤ z + (offset : Int) ∧ z + (offset : Int) < (2^144 : Int) := by
        have h2 : (2^144 : Int) = 22300745198530623141535718272648361505980416 := by norm_num
        omega
      have hdlt : (z + (offset : Int)).toNat < 2^144 := by
        rw [Int.toNat_lt hzbound.1]
        exact hzbound.2
      have hmul : fwd l * 2^144 = 2^144 * fwd l := Nat.mul_comm _ _
      rw [hmul]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hdlt
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [fwd_cons]
      have hz := hb 0 (by simp)
      simp only [List.getElem_cons_zero] at hz
      have hzbound : 0 ≤ z + (offset : Int) ∧ z + (offset : Int) < (2^144 : Int) := by
        have h2 : (2^144 : Int) = 22300745198530623141535718272648361505980416 := by norm_num
        omega
      have hdlt : (z + (offset : Int)).toNat < 2^144 := by
        rw [Int.toNat_lt hzbound.1]
        exact hzbound.2
      have hdiv : ((z + (offset : Int)).toNat + fwd l * 2^144) / 2^144 = fwd l := by
        rw [Nat.mul_comm (fwd l) (2^144)]
        rw [Nat.add_mul_div_left (z + (offset : Int)).toNat (fwd l) (y := 2^144) (by decide : 0 < 2^144)]
        rw [Nat.div_eq_of_lt hdlt, zero_add]
      have hpoweq : (2^144)^(k+1) = 2^144 * (2^144)^k := by rw [pow_succ']
      rw [hpoweq, ← Nat.div_div_eq_div_mul, hdiv]
      exact ih k (fun i hi => by
        have := hb (i+1) (by simp [hi])
        simpa using this) (by omega)

theorem rowVal_encode (index : Nat) (a : List Int) (k : Nat)
    (hk : k < a.length)
    (hb : ∀ i (hi : i < a.length), -((offset : Int)) ≤ a[i] ∧ a[i] ≤ (offset : Int))
    (hidx : index + 1 < 2^144) :
    AxisCheck.rowVal (encode index a) k = a[k] := by
  have hoff : (offset : Int) = 2^61 := by unfold offset; norm_num
  unfold AxisCheck.rowVal encode
  simp only [Nat.shiftLeft_eq]
  set w := a.foldr (fun (z : Int) (u : Nat) => (z + (offset : Int)).toNat + (u * 2^144)) 0 with hw
  have hw' : w = fwd a := by
    rw [hw]
    rfl
  have hbase : ((index + 1 + w * 2^144) / 2^(144*(k+1))) = w / (2^144)^k := by
    have hpow : 2^(144*(k+1)) = 2^144 * (2^144)^k := by
      rw [show 144*(k+1) = 144 + 144*k by omega, pow_add, pow_mul]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv1 : (index + 1 + w * 2^144) / 2^144 = w := by
      rw [Nat.mul_comm w (2^144)]
      rw [Nat.add_mul_div_left (index + 1) w (y := 2^144) (by decide : 0 < 2^144)]
      rw [Nat.div_eq_of_lt hidx, zero_add]
    rw [hdiv1]
  have hshift : Nat.shiftRight (index + 1 + w * 2^144) (144*(k+1)) = (index + 1 + w * 2^144) / 2^(144*(k+1)) := by
    have hs : Nat.shiftRight (index + 1 + w * 2^144) (144*(k+1)) = (index + 1 + w * 2^144) >>> (144*(k+1)) := rfl
    rw [hs, Nat.shiftRight_eq_div_pow]
  rw [hshift, hbase]
  have hland : Nat.land (w / (2^144)^k) (2^144 - 1) = (w / (2^144)^k) % 2^144 := by
    rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod]
  rw [hland, hw']
  rw [foldr_limb a k hb hk]
  have hbnd := hb k hk
  have hpos : 0 ≤ a[k] + (offset : Int) := by omega
  have hto : ((a[k] + (offset : Int)).toNat : Int) = a[k] + (offset : Int) := Int.toNat_of_nonneg hpos
  omega

private theorem right_rowVal (p : Nat) (m : Table) (i : Nat) (hi : i < 514)
    (hm : ∀ k < 514, ∀ p' < 61, |m k p'| ≤ (2^61 : Int)) (hp : p < 61) :
    AxisCheck.rowVal (right 514 p m) i = m (513 - i) p := by
  unfold right
  have hk : i < ((vec 514 fun k => m k p).reverse).length := by
    simp [vec, hi]
  have hb : ∀ j (hj : j < ((vec 514 fun k => m k p).reverse).length),
      -((offset : Int)) ≤ ((vec 514 fun k => m k p).reverse)[j] ∧
        ((vec 514 fun k => m k p).reverse)[j] ≤ (offset : Int) := by
    intro j hj
    have hrev : ((vec 514 fun k => m k p).reverse)[j] = m (513 - j) p := by
      rw [List.getElem_reverse]
      simp [vec, List.length_map, List.length_range]
    rw [hrev]
    have h := hm (513 - j) (by omega) p hp
    exact abs_le.mp h
  have hidx : 6667*(p+1) + 1 < 2^144 := by
    have hp' : p + 1 ≤ 61 := by omega
    have h1 : 6667*(p+1) + 1 ≤ 6667*61 + 1 := by
      have := Nat.mul_le_mul_left 6667 hp'
      omega
    have hbig : 6667*61 + 1 < 2^144 := by decide +kernel
    omega
  have hres := rowVal_encode (6667*(p+1)) ((vec 514 fun k => m k p).reverse) i hk hb hidx
  rw [hres]
  rw [List.getElem_reverse]
  simp [vec, List.length_map, List.length_range]

private theorem foldl_range_sum (n : Nat) (f : Nat → Nat) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [List.foldl]

theorem rowL1_right (p : Nat) (m : Table) (hp : p < 61)
    (hm : ∀ k < 514, ∀ p' < 61, |m k p'| ≤ (2^61 : Int)) :
    rowL1 (right 514 p m) = ∑ k ∈ Finset.range 514, (m k p).natAbs := by
  unfold rowL1
  rw [foldl_range_sum]
  rw [← Finset.sum_range_reflect (fun k => (m k p).natAbs) 514]
  apply Finset.sum_congr rfl
  intro i hi
  rw [right_rowVal p m i (Finset.mem_range.mp hi) hm hp]

theorem mrow_all_l1 (j : Nat) (hj : j < 194) :
    (mrow j).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  interval_cases j
  · rw [show mrow 0 = pre0 from by unfold mrow ms; rfl]; exact pre0_l1
  · rw [show mrow 1 = pre1 from by unfold mrow ms; rfl]; exact pre1_l1
  · rw [show mrow 2 = pre2 from by unfold mrow ms; rfl]; exact pre2_l1
  · rw [show mrow 3 = pre3 from by unfold mrow ms; rfl]; exact pre3_l1
  · rw [show mrow 4 = pre4 from by unfold mrow ms; rfl]; exact pre4_l1
  · rw [show mrow 5 = pre5 from by unfold mrow ms; rfl]; exact pre5_l1
  · rw [show mrow 6 = pre6 from by unfold mrow ms; rfl]; exact pre6_l1
  · rw [show mrow 7 = pre7 from by unfold mrow ms; rfl]; exact pre7_l1
  · rw [show mrow 8 = pre8 from by unfold mrow ms; rfl]; exact pre8_l1
  · rw [show mrow 9 = pre9 from by unfold mrow ms; rfl]; exact pre9_l1
  · rw [show mrow 10 = pre10 from by unfold mrow ms; rfl]; exact pre10_l1
  · rw [show mrow 11 = pre11 from by unfold mrow ms; rfl]; exact pre11_l1
  · rw [show mrow 12 = pre12 from by unfold mrow ms; rfl]; exact pre12_l1
  · rw [show mrow 13 = pre13 from by unfold mrow ms; rfl]; exact pre13_l1
  · rw [show mrow 14 = pre14 from by unfold mrow ms; rfl]; exact pre14_l1
  · rw [show mrow 15 = pre15 from by unfold mrow ms; rfl]; exact pre15_l1
  · rw [show mrow 16 = pre16 from by unfold mrow ms; rfl]; exact pre16_l1
  · rw [show mrow 17 = pre17 from by unfold mrow ms; rfl]; exact pre17_l1
  · rw [show mrow 18 = pre18 from by unfold mrow ms; rfl]; exact pre18_l1
  · rw [show mrow 19 = pre19 from by unfold mrow ms; rfl]; exact pre19_l1
  · rw [show mrow 20 = pre20 from by unfold mrow ms; rfl]; exact pre20_l1
  · rw [show mrow 21 = pre21 from by unfold mrow ms; rfl]; exact pre21_l1
  · rw [show mrow 22 = pre22 from by unfold mrow ms; rfl]; exact pre22_l1
  · rw [show mrow 23 = pre23 from by unfold mrow ms; rfl]; exact pre23_l1
  · rw [show mrow 24 = pre24 from by unfold mrow ms; rfl]; exact pre24_l1
  · rw [show mrow 25 = pre25 from by unfold mrow ms; rfl]; exact pre25_l1
  · rw [show mrow 26 = pre26 from by unfold mrow ms; rfl]; exact pre26_l1
  · rw [show mrow 27 = pre27 from by unfold mrow ms; rfl]; exact pre27_l1
  · rw [show mrow 28 = pre28 from by unfold mrow ms; rfl]; exact pre28_l1
  · rw [show mrow 29 = pre29 from by unfold mrow ms; rfl]; exact pre29_l1
  · rw [show mrow 30 = pre30 from by unfold mrow ms; rfl]; exact pre30_l1
  · rw [show mrow 31 = pre31 from by unfold mrow ms; rfl]; exact pre31_l1
  · rw [show mrow 32 = pre32 from by unfold mrow ms; rfl]; exact pre32_l1
  · rw [show mrow 33 = pre33 from by unfold mrow ms; rfl]; exact pre33_l1
  · rw [show mrow 34 = pre34 from by unfold mrow ms; rfl]; exact pre34_l1
  · rw [show mrow 35 = pre35 from by unfold mrow ms; rfl]; exact pre35_l1
  · rw [show mrow 36 = pre36 from by unfold mrow ms; rfl]; exact pre36_l1
  · rw [show mrow 37 = pre37 from by unfold mrow ms; rfl]; exact pre37_l1
  · rw [show mrow 38 = pre38 from by unfold mrow ms; rfl]; exact pre38_l1
  · rw [show mrow 39 = pre39 from by unfold mrow ms; rfl]; exact pre39_l1
  · rw [show mrow 40 = pre40 from by unfold mrow ms; rfl]; exact pre40_l1
  · rw [show mrow 41 = pre41 from by unfold mrow ms; rfl]; exact pre41_l1
  · rw [show mrow 42 = pre42 from by unfold mrow ms; rfl]; exact pre42_l1
  · rw [show mrow 43 = pre43 from by unfold mrow ms; rfl]; exact pre43_l1
  · rw [show mrow 44 = pre44 from by unfold mrow ms; rfl]; exact pre44_l1
  · rw [show mrow 45 = pre45 from by unfold mrow ms; rfl]; exact pre45_l1
  · rw [show mrow 46 = pre46 from by unfold mrow ms; rfl]; exact pre46_l1
  · rw [show mrow 47 = pre47 from by unfold mrow ms; rfl]; exact pre47_l1
  · rw [show mrow 48 = pre48 from by unfold mrow ms; rfl]; exact pre48_l1
  · rw [show mrow 49 = pre49 from by unfold mrow ms; rfl]; exact pre49_l1
  · rw [show mrow 50 = pre50 from by unfold mrow ms; rfl]; exact pre50_l1
  · rw [show mrow 51 = pre51 from by unfold mrow ms; rfl]; exact pre51_l1
  · rw [show mrow 52 = pre52 from by unfold mrow ms; rfl]; exact pre52_l1
  · rw [show mrow 53 = pre53 from by unfold mrow ms; rfl]; exact pre53_l1
  · rw [show mrow 54 = pre54 from by unfold mrow ms; rfl]; exact pre54_l1
  · rw [show mrow 55 = pre55 from by unfold mrow ms; rfl]; exact pre55_l1
  · rw [show mrow 56 = pre56 from by unfold mrow ms; rfl]; exact pre56_l1
  · rw [show mrow 57 = pre57 from by unfold mrow ms; rfl]; exact pre57_l1
  · rw [show mrow 58 = pre58 from by unfold mrow ms; rfl]; exact pre58_l1
  · rw [show mrow 59 = pre59 from by unfold mrow ms; rfl]; exact pre59_l1
  · rw [show mrow 60 = pre60 from by unfold mrow ms; rfl]; exact pre60_l1
  · rw [show mrow 61 = pre61 from by unfold mrow ms; rfl]; exact pre61_l1
  · rw [show mrow 62 = pre62 from by unfold mrow ms; rfl]; exact pre62_l1
  · rw [show mrow 63 = pre63 from by unfold mrow ms; rfl]; exact pre63_l1
  · rw [show mrow 64 = pre64 from by unfold mrow ms; rfl]; exact pre64_l1
  · rw [show mrow 65 = pre65 from by unfold mrow ms; rfl]; exact pre65_l1
  · rw [show mrow 66 = pre66 from by unfold mrow ms; rfl]; exact pre66_l1
  · rw [show mrow 67 = pre67 from by unfold mrow ms; rfl]; exact pre67_l1
  · rw [show mrow 68 = pre68 from by unfold mrow ms; rfl]; exact pre68_l1
  · rw [show mrow 69 = pre69 from by unfold mrow ms; rfl]; exact pre69_l1
  · rw [show mrow 70 = pre70 from by unfold mrow ms; rfl]; exact pre70_l1
  · rw [show mrow 71 = pre71 from by unfold mrow ms; rfl]; exact pre71_l1
  · rw [show mrow 72 = pre72 from by unfold mrow ms; rfl]; exact pre72_l1
  · rw [show mrow 73 = pre73 from by unfold mrow ms; rfl]; exact pre73_l1
  · rw [show mrow 74 = pre74 from by unfold mrow ms; rfl]; exact pre74_l1
  · rw [show mrow 75 = pre75 from by unfold mrow ms; rfl]; exact pre75_l1
  · rw [show mrow 76 = pre76 from by unfold mrow ms; rfl]; exact pre76_l1
  · rw [show mrow 77 = pre77 from by unfold mrow ms; rfl]; exact pre77_l1
  · rw [show mrow 78 = pre78 from by unfold mrow ms; rfl]; exact pre78_l1
  · rw [show mrow 79 = pre79 from by unfold mrow ms; rfl]; exact pre79_l1
  · rw [show mrow 80 = pre80 from by unfold mrow ms; rfl]; exact pre80_l1
  · rw [show mrow 81 = pre81 from by unfold mrow ms; rfl]; exact pre81_l1
  · rw [show mrow 82 = pre82 from by unfold mrow ms; rfl]; exact pre82_l1
  · rw [show mrow 83 = pre83 from by unfold mrow ms; rfl]; exact pre83_l1
  · rw [show mrow 84 = pre84 from by unfold mrow ms; rfl]; exact pre84_l1
  · rw [show mrow 85 = pre85 from by unfold mrow ms; rfl]; exact pre85_l1
  · rw [show mrow 86 = pre86 from by unfold mrow ms; rfl]; exact pre86_l1
  · rw [show mrow 87 = pre87 from by unfold mrow ms; rfl]; exact pre87_l1
  · rw [show mrow 88 = pre88 from by unfold mrow ms; rfl]; exact pre88_l1
  · rw [show mrow 89 = pre89 from by unfold mrow ms; rfl]; exact pre89_l1
  · rw [show mrow 90 = pre90 from by unfold mrow ms; rfl]; exact pre90_l1
  · rw [show mrow 91 = pre91 from by unfold mrow ms; rfl]; exact pre91_l1
  · rw [show mrow 92 = pre92 from by unfold mrow ms; rfl]; exact pre92_l1
  · rw [show mrow 93 = pre93 from by unfold mrow ms; rfl]; exact pre93_l1
  · rw [show mrow 94 = pre94 from by unfold mrow ms; rfl]; exact pre94_l1
  · rw [show mrow 95 = pre95 from by unfold mrow ms; rfl]; exact pre95_l1
  · rw [show mrow 96 = pre96 from by unfold mrow ms; rfl]; exact pre96_l1
  · rw [show mrow 97 = pre97 from by unfold mrow ms; rfl]; exact pre97_l1
  · rw [show mrow 98 = pre98 from by unfold mrow ms; rfl]; exact pre98_l1
  · rw [show mrow 99 = pre99 from by unfold mrow ms; rfl]; exact pre99_l1
  · rw [show mrow 100 = pre100 from by unfold mrow ms; rfl]; exact pre100_l1
  · rw [show mrow 101 = pre101 from by unfold mrow ms; rfl]; exact pre101_l1
  · rw [show mrow 102 = pre102 from by unfold mrow ms; rfl]; exact pre102_l1
  · rw [show mrow 103 = pre103 from by unfold mrow ms; rfl]; exact pre103_l1
  · rw [show mrow 104 = pre104 from by unfold mrow ms; rfl]; exact pre104_l1
  · rw [show mrow 105 = pre105 from by unfold mrow ms; rfl]; exact pre105_l1
  · rw [show mrow 106 = pre106 from by unfold mrow ms; rfl]; exact pre106_l1
  · rw [show mrow 107 = pre107 from by unfold mrow ms; rfl]; exact pre107_l1
  · rw [show mrow 108 = pre108 from by unfold mrow ms; rfl]; exact pre108_l1
  · rw [show mrow 109 = pre109 from by unfold mrow ms; rfl]; exact pre109_l1
  · rw [show mrow 110 = pre110 from by unfold mrow ms; rfl]; exact pre110_l1
  · rw [show mrow 111 = pre111 from by unfold mrow ms; rfl]; exact pre111_l1
  · rw [show mrow 112 = pre112 from by unfold mrow ms; rfl]; exact pre112_l1
  · rw [show mrow 113 = pre113 from by unfold mrow ms; rfl]; exact pre113_l1
  · rw [show mrow 114 = pre114 from by unfold mrow ms; rfl]; exact pre114_l1
  · rw [show mrow 115 = pre115 from by unfold mrow ms; rfl]; exact pre115_l1
  · rw [show mrow 116 = pre116 from by unfold mrow ms; rfl]; exact pre116_l1
  · rw [show mrow 117 = pre117 from by unfold mrow ms; rfl]; exact pre117_l1
  · rw [show mrow 118 = pre118 from by unfold mrow ms; rfl]; exact pre118_l1
  · rw [show mrow 119 = pre119 from by unfold mrow ms; rfl]; exact pre119_l1
  · rw [show mrow 120 = pre120 from by unfold mrow ms; rfl]; exact pre120_l1
  · rw [show mrow 121 = pre121 from by unfold mrow ms; rfl]; exact pre121_l1
  · rw [show mrow 122 = pre122 from by unfold mrow ms; rfl]; exact pre122_l1
  · rw [show mrow 123 = pre123 from by unfold mrow ms; rfl]; exact pre123_l1
  · rw [show mrow 124 = pre124 from by unfold mrow ms; rfl]; exact pre124_l1
  · rw [show mrow 125 = pre125 from by unfold mrow ms; rfl]; exact pre125_l1
  · rw [show mrow 126 = pre126 from by unfold mrow ms; rfl]; exact pre126_l1
  · rw [show mrow 127 = pre127 from by unfold mrow ms; rfl]; exact pre127_l1
  · rw [show mrow 128 = pre128 from by unfold mrow ms; rfl]; exact pre128_l1
  · rw [show mrow 129 = pre129 from by unfold mrow ms; rfl]; exact pre129_l1
  · rw [show mrow 130 = pre130 from by unfold mrow ms; rfl]; exact pre130_l1
  · rw [show mrow 131 = pre131 from by unfold mrow ms; rfl]; exact pre131_l1
  · rw [show mrow 132 = pre132 from by unfold mrow ms; rfl]; exact pre132_l1
  · rw [show mrow 133 = pre133 from by unfold mrow ms; rfl]; exact pre133_l1
  · rw [show mrow 134 = pre134 from by unfold mrow ms; rfl]; exact pre134_l1
  · rw [show mrow 135 = pre135 from by unfold mrow ms; rfl]; exact pre135_l1
  · rw [show mrow 136 = pre136 from by unfold mrow ms; rfl]; exact pre136_l1
  · rw [show mrow 137 = pre137 from by unfold mrow ms; rfl]; exact pre137_l1
  · rw [show mrow 138 = pre138 from by unfold mrow ms; rfl]; exact pre138_l1
  · rw [show mrow 139 = pre139 from by unfold mrow ms; rfl]; exact pre139_l1
  · rw [show mrow 140 = pre140 from by unfold mrow ms; rfl]; exact pre140_l1
  · rw [show mrow 141 = pre141 from by unfold mrow ms; rfl]; exact pre141_l1
  · rw [show mrow 142 = pre142 from by unfold mrow ms; rfl]; exact pre142_l1
  · rw [show mrow 143 = pre143 from by unfold mrow ms; rfl]; exact pre143_l1
  · rw [show mrow 144 = pre144 from by unfold mrow ms; rfl]; exact pre144_l1
  · rw [show mrow 145 = pre145 from by unfold mrow ms; rfl]; exact pre145_l1
  · rw [show mrow 146 = pre146 from by unfold mrow ms; rfl]; exact pre146_l1
  · rw [show mrow 147 = pre147 from by unfold mrow ms; rfl]; exact pre147_l1
  · rw [show mrow 148 = pre148 from by unfold mrow ms; rfl]; exact pre148_l1
  · rw [show mrow 149 = pre149 from by unfold mrow ms; rfl]; exact pre149_l1
  · rw [show mrow 150 = pre150 from by unfold mrow ms; rfl]; exact pre150_l1
  · rw [show mrow 151 = pre151 from by unfold mrow ms; rfl]; exact pre151_l1
  · rw [show mrow 152 = pre152 from by unfold mrow ms; rfl]; exact pre152_l1
  · rw [show mrow 153 = pre153 from by unfold mrow ms; rfl]; exact pre153_l1
  · rw [show mrow 154 = pre154 from by unfold mrow ms; rfl]; exact pre154_l1
  · rw [show mrow 155 = pre155 from by unfold mrow ms; rfl]; exact pre155_l1
  · rw [show mrow 156 = pre156 from by unfold mrow ms; rfl]; exact pre156_l1
  · rw [show mrow 157 = pre157 from by unfold mrow ms; rfl]; exact pre157_l1
  · rw [show mrow 158 = pre158 from by unfold mrow ms; rfl]; exact pre158_l1
  · rw [show mrow 159 = pre159 from by unfold mrow ms; rfl]; exact pre159_l1
  · rw [show mrow 160 = pre160 from by unfold mrow ms; rfl]; exact pre160_l1
  · rw [show mrow 161 = pre161 from by unfold mrow ms; rfl]; exact pre161_l1
  · rw [show mrow 162 = pre162 from by unfold mrow ms; rfl]; exact pre162_l1
  · rw [show mrow 163 = pre163 from by unfold mrow ms; rfl]; exact pre163_l1
  · rw [show mrow 164 = pre164 from by unfold mrow ms; rfl]; exact pre164_l1
  · rw [show mrow 165 = pre165 from by unfold mrow ms; rfl]; exact pre165_l1
  · rw [show mrow 166 = pre166 from by unfold mrow ms; rfl]; exact pre166_l1
  · rw [show mrow 167 = pre167 from by unfold mrow ms; rfl]; exact pre167_l1
  · rw [show mrow 168 = pre168 from by unfold mrow ms; rfl]; exact pre168_l1
  · rw [show mrow 169 = pre169 from by unfold mrow ms; rfl]; exact pre169_l1
  · rw [show mrow 170 = pre170 from by unfold mrow ms; rfl]; exact pre170_l1
  · rw [show mrow 171 = pre171 from by unfold mrow ms; rfl]; exact pre171_l1
  · rw [show mrow 172 = pre172 from by unfold mrow ms; rfl]; exact pre172_l1
  · rw [show mrow 173 = pre173 from by unfold mrow ms; rfl]; exact pre173_l1
  · rw [show mrow 174 = pre174 from by unfold mrow ms; rfl]; exact pre174_l1
  · rw [show mrow 175 = pre175 from by unfold mrow ms; rfl]; exact pre175_l1
  · rw [show mrow 176 = pre176 from by unfold mrow ms; rfl]; exact pre176_l1
  · rw [show mrow 177 = pre177 from by unfold mrow ms; rfl]; exact pre177_l1
  · rw [show mrow 178 = pre178 from by unfold mrow ms; rfl]; exact pre178_l1
  · rw [show mrow 179 = pre179 from by unfold mrow ms; rfl]; exact pre179_l1
  · rw [show mrow 180 = pre180 from by unfold mrow ms; rfl]; exact pre180_l1
  · rw [show mrow 181 = pre181 from by unfold mrow ms; rfl]; exact pre181_l1
  · rw [show mrow 182 = pre182 from by unfold mrow ms; rfl]; exact pre182_l1
  · rw [show mrow 183 = pre183 from by unfold mrow ms; rfl]; exact pre183_l1
  · rw [show mrow 184 = pre184 from by unfold mrow ms; rfl]; exact pre184_l1
  · rw [show mrow 185 = pre185 from by unfold mrow ms; rfl]; exact pre185_l1
  · rw [show mrow 186 = pre186 from by unfold mrow ms; rfl]; exact pre186_l1
  · rw [show mrow 187 = pre187 from by unfold mrow ms; rfl]; exact pre187_l1
  · rw [show mrow 188 = pre188 from by unfold mrow ms; rfl]; exact pre188_l1
  · rw [show mrow 189 = pre189 from by unfold mrow ms; rfl]; exact pre189_l1
  · rw [show mrow 190 = pre190 from by unfold mrow ms; rfl]; exact pre190_l1
  · rw [show mrow 191 = pre191 from by unfold mrow ms; rfl]; exact pre191_l1
  · rw [show mrow 192 = pre192 from by unfold mrow ms; rfl]; exact pre192_l1
  · rw [show mrow 193 = pre193 from by unfold mrow ms; rfl]; exact pre193_l1

theorem mrow_len (j : Nat) (hj : j < 194) : (mrow j).length = 61 := by
  interval_cases j
  · rw [show mrow 0 = pre0 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 1 = pre1 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 2 = pre2 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 3 = pre3 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 4 = pre4 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 5 = pre5 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 6 = pre6 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 7 = pre7 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 8 = pre8 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 9 = pre9 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 10 = pre10 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 11 = pre11 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 12 = pre12 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 13 = pre13 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 14 = pre14 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 15 = pre15 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 16 = pre16 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 17 = pre17 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 18 = pre18 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 19 = pre19 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 20 = pre20 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 21 = pre21 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 22 = pre22 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 23 = pre23 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 24 = pre24 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 25 = pre25 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 26 = pre26 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 27 = pre27 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 28 = pre28 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 29 = pre29 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 30 = pre30 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 31 = pre31 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 32 = pre32 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 33 = pre33 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 34 = pre34 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 35 = pre35 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 36 = pre36 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 37 = pre37 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 38 = pre38 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 39 = pre39 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 40 = pre40 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 41 = pre41 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 42 = pre42 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 43 = pre43 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 44 = pre44 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 45 = pre45 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 46 = pre46 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 47 = pre47 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 48 = pre48 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 49 = pre49 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 50 = pre50 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 51 = pre51 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 52 = pre52 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 53 = pre53 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 54 = pre54 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 55 = pre55 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 56 = pre56 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 57 = pre57 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 58 = pre58 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 59 = pre59 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 60 = pre60 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 61 = pre61 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 62 = pre62 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 63 = pre63 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 64 = pre64 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 65 = pre65 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 66 = pre66 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 67 = pre67 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 68 = pre68 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 69 = pre69 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 70 = pre70 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 71 = pre71 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 72 = pre72 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 73 = pre73 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 74 = pre74 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 75 = pre75 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 76 = pre76 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 77 = pre77 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 78 = pre78 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 79 = pre79 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 80 = pre80 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 81 = pre81 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 82 = pre82 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 83 = pre83 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 84 = pre84 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 85 = pre85 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 86 = pre86 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 87 = pre87 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 88 = pre88 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 89 = pre89 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 90 = pre90 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 91 = pre91 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 92 = pre92 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 93 = pre93 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 94 = pre94 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 95 = pre95 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 96 = pre96 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 97 = pre97 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 98 = pre98 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 99 = pre99 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 100 = pre100 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 101 = pre101 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 102 = pre102 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 103 = pre103 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 104 = pre104 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 105 = pre105 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 106 = pre106 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 107 = pre107 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 108 = pre108 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 109 = pre109 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 110 = pre110 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 111 = pre111 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 112 = pre112 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 113 = pre113 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 114 = pre114 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 115 = pre115 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 116 = pre116 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 117 = pre117 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 118 = pre118 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 119 = pre119 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 120 = pre120 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 121 = pre121 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 122 = pre122 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 123 = pre123 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 124 = pre124 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 125 = pre125 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 126 = pre126 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 127 = pre127 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 128 = pre128 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 129 = pre129 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 130 = pre130 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 131 = pre131 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 132 = pre132 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 133 = pre133 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 134 = pre134 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 135 = pre135 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 136 = pre136 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 137 = pre137 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 138 = pre138 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 139 = pre139 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 140 = pre140 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 141 = pre141 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 142 = pre142 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 143 = pre143 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 144 = pre144 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 145 = pre145 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 146 = pre146 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 147 = pre147 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 148 = pre148 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 149 = pre149 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 150 = pre150 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 151 = pre151 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 152 = pre152 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 153 = pre153 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 154 = pre154 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 155 = pre155 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 156 = pre156 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 157 = pre157 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 158 = pre158 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 159 = pre159 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 160 = pre160 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 161 = pre161 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 162 = pre162 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 163 = pre163 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 164 = pre164 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 165 = pre165 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 166 = pre166 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 167 = pre167 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 168 = pre168 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 169 = pre169 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 170 = pre170 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 171 = pre171 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 172 = pre172 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 173 = pre173 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 174 = pre174 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 175 = pre175 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 176 = pre176 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 177 = pre177 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 178 = pre178 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 179 = pre179 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 180 = pre180 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 181 = pre181 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 182 = pre182 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 183 = pre183 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 184 = pre184 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 185 = pre185 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 186 = pre186 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 187 = pre187 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 188 = pre188 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 189 = pre189 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 190 = pre190 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 191 = pre191 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 192 = pre192 from by unfold mrow ms; rfl]; rfl
  · rw [show mrow 193 = pre193 from by unfold mrow ms; rfl]; rfl

theorem pre_l1 (j : Nat) (hj : j < 194) (p : Nat) (hp : p < 61) :
    rowL1 ((mrow j)[p]?.getD (0,0)) ≤ 2^63 := by
  have hall := mrow_all_l1 j hj
  have hlen := mrow_len j hj
  have hmem : (mrow j)[p]?.getD (0,0) ∈ mrow j := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem (by omega)
  have htest := List.all_eq_true.mp hall _ hmem
  exact of_decide_eq_true htest

theorem pre_l1_intermediate {b : Table} {j : Nat} (hj : j < 194)
    (he : mrow j = back 514 (intermediate b))
    (hm : ∀ k < 514, ∀ p < 61, |intermediate b k p| ≤ (2^61 : Int)) :
    ∀ p < 61, ∑ k ∈ Finset.range 514, (intermediate b k p).natAbs ≤ 2^63 := by
  intro p hp
  have hrow : (mrow j)[p]?.getD (0,0) = right 514 p (intermediate b) := by
    rw [he]
    simp [back, List.getElem?_map, List.getElem?_range hp]
  have h := pre_l1 j hj p hp
  rw [hrow, rowL1_right p (intermediate b) hp hm] at h
  exact h

theorem angular_hmL1 {b : Table} {j : Nat} (hj : j < 194)
    (hb : ∀ k < 1026, ∀ p < 61, |b k p| ≤ (2^60 + 1 : ℤ))
    (hm : ∀ k < 514, ∀ p < 61, |intermediate b k p| ≤ (2^61 : ℤ))
    (hy : yrow j = back 1026 b)
    (hmid : intermediateOK (yrow j) = true) :
    ∀ p < 61, ∑ k ∈ Finset.range 514, (intermediate b k p).natAbs ≤ 2^63 := by
  have hposy : positive (yrow j) = true := offset_at offsets_ok.2.2.1 j
  have hp : positive (back 1026 b) = true := by rw [← hy]; exact hposy
  have hmid' : intermediateOK (back 1026 b) = true := by rw [← hy]; exact hmid
  have eq : mrow j = back 514 (intermediate b) :=
    (at_angle j).trans ((congrArg precontract hy).trans (intermediate_eq b hb hp hmid'))
  exact pre_l1_intermediate hj eq hm

end Stage8Universal.D512.Basis
