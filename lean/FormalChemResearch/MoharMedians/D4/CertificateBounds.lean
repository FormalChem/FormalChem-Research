module

public import FormalChemResearch.MoharMedians.D4.CertificateBoundsMid

@[expose] public section

open Polynomial
open scoped BigOperators

namespace FormalChemResearch.MoharMedians.D4

-- The closed rational goals below are checked by Lean. This file is generated
-- by generate_bounds.py, which is not part of the proof's trusted base.
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

local macro "cert_num" : tactic => `(tactic|
  norm_num [q, pForm, qForm, Quartic.eval, Quartic.shift, Quartic.width, combinedShift,
    weight, Fin.sum_univ_succ])

local macro "log_certificate" a:term : tactic => `(tactic|
  apply log_le_numeric $a <;>
    norm_num [pForm, Quartic.eval, Quartic.shift, Quartic.width, expLower,
      Finset.sum_range_succ, Nat.factorial])

theorem leaf81 : GoodInterval 2.83567718125 2.925240475 := by
  intro x hx hn
  apply interval_crude 2.880458828125 0.044781646875 0
    ![1.7150642, 1.5943732, 3.2860831, (-0.459196), 3.2563783]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.11314741571
    · log_certificate 1.10478232542
    · log_certificate 1.22799185088
    · log_certificate 0.97170817605
    · log_certificate 1.22571413762
  · cert_num

theorem leaf82 : GoodInterval 2.925240475 3.28349365 := by
  intro x hx hn
  apply interval_tangent 3.1043670625 0.1791265875 0
    ![1.8926744, 1.6300965, 3.4764731, 0.4270491, 3.6621931]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.12557289945
    · log_certificate 1.10725173553
    · log_certificate 1.24269147101
    · log_certificate 1.02704995223
    · log_certificate 1.25720005341
  · cert_num

theorem leaf83 : GoodInterval 3.28349365 3.641746825 := by
  intro x hx hn
  apply interval_tangent 3.4626202375 0.1791265875 0
    ![2.1960839, 1.6979286, 3.8194781, 1.2604813, 4.322181]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.14712090659
    · log_certificate 1.11195590081
    · log_certificate 1.26961966698
    · log_certificate 1.08196635121
    · log_certificate 1.31014302591
  · cert_num

theorem leaf84 : GoodInterval 3.641746825 4 := by
  intro x hx hn
  apply interval_crude 3.8208734125 0.1791265875 0
    ![2.5649494, 1.7917595, 4.2626799, 1.9459102, 5.0937503]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.17387393803
    · log_certificate 1.11849604812
    · log_certificate 1.30527988978
    · log_certificate 1.12932418506
    · log_certificate 1.37487028657
  · cert_num

theorem continuous_bounds (x : ℝ) (hx : |x| ≤ 4) (hn : ∀ i, (pR i).eval x ≠ 0) :
    0 ≤ net x := by
  exact join_intervals (join_intervals leaf0 (join_intervals leaf1 (join_intervals leaf2 (join_intervals (join_intervals (join_intervals leaf3 leaf4) (join_intervals leaf5 (join_intervals leaf6 (join_intervals leaf7 leaf8)))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals leaf9 (join_intervals (join_intervals leaf10 leaf11) (join_intervals leaf12 leaf13))) (join_intervals (join_intervals leaf14 leaf15) leaf16)) (join_intervals leaf17 (join_intervals leaf18 leaf19))) (join_intervals leaf20 (join_intervals leaf21 leaf22))) (join_intervals (join_intervals (join_intervals leaf23 (join_intervals leaf24 leaf25)) (join_intervals (join_intervals leaf26 leaf27) (join_intervals (join_intervals leaf28 (join_intervals leaf29 (join_intervals leaf30 leaf31))) (join_intervals (join_intervals (join_intervals leaf32 leaf33) leaf34) leaf35)))) (join_intervals (join_intervals (join_intervals leaf36 leaf37) leaf38) (join_intervals leaf39 leaf40)))))))) (join_intervals (join_intervals leaf41 (join_intervals leaf42 (join_intervals (join_intervals leaf43 leaf44) (join_intervals (join_intervals leaf45 (join_intervals leaf46 (join_intervals leaf47 (join_intervals leaf48 (join_intervals leaf49 leaf50))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals leaf51 leaf52) leaf53) leaf54) leaf55) (join_intervals leaf56 leaf57)))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals leaf58 leaf59) leaf60) (join_intervals leaf61 leaf62)) (join_intervals (join_intervals leaf63 leaf64) (join_intervals (join_intervals (join_intervals leaf65 leaf66) (join_intervals leaf67 leaf68)) (join_intervals (join_intervals (join_intervals leaf69 leaf70) (join_intervals (join_intervals leaf71 (join_intervals leaf72 leaf73)) (join_intervals (join_intervals leaf74 leaf75) leaf76))) (join_intervals leaf77 leaf78))))) (join_intervals (join_intervals (join_intervals leaf79 (join_intervals leaf80 leaf81)) leaf82) (join_intervals leaf83 leaf84)))) x (abs_le.mp hx) hn

theorem packet0_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.73205081) (-1.73205080))
    (hz : (pR 0).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    14.1346423 ≤ net x := by
  refine le_trans ?_ (interval_packet 0 (-1.732050805) 0.000000005 0
    ![0, (-1.3169578), (-1.3169577), (-1.3169577), (-1.3169578)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · log_certificate 0.92098653528
    · log_certificate 0.92098654104
    · log_certificate 0.92098654104
    · log_certificate 0.92098653528

theorem packet0_1 {x : ℝ} (hx : x ∈ Set.Icc 1.73205080 1.73205081)
    (hz : (pR 0).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0576155 ≤ net x := by
  refine le_trans ?_ (interval_packet 0 1.732050805 0.000000005 0
    ![0, 1.3169579, 1.316958, 1.316958, 1.3169579]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · log_certificate 1.08579221078
    · log_certificate 1.08579221756
    · log_certificate 1.08579221756
    · log_certificate 1.08579221078

theorem packet1_0 {x : ℝ} (hx : x ∈ Set.Icc (-2) (-2))
    (hz : (pR 1).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    0.000136 ≤ net x := by
  refine le_trans ?_ (interval_packet 1 (-2) 0 (-15.836145)
    ![0, 0, 0, 0, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1
    · exact (hk rfl).elim
    · log_certificate 1
    · log_certificate 1
    · log_certificate 1

theorem packet2_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.80193774) (-1.80193773))
    (hz : (pR 2).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    (-0.2323165) ≤ net x := by
  refine le_trans ?_ (interval_packet 2 (-1.801937735) 0.000000005 (-15.836145)
    ![(-1.3984494), (-1.6191738), 0, (-3.0176229), (-1.987312)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.91630766901
    · log_certificate 0.90375374425
    · exact (hk rfl).elim
    · log_certificate 0.8281165022
    · log_certificate 0.88319700017

theorem packet2_1 {x : ℝ} (hx : x ∈ Set.Icc (-0.44504187) (-0.44504186))
    (hz : (pR 2).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    4.1373 ≤ net x := by
  refine le_trans ?_ (interval_packet 2 (-0.445041865) 0.000000005 0
    ![1.0303113, 0.4414487, 0, 1.4717599, 1.8398982]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.06651300852
    · log_certificate 1.02797468757
    · exact (hk rfl).elim
    · log_certificate 1.09634836987
    · log_certificate 1.12186629967

theorem packet2_2 {x : ℝ} (hx : x ∈ Set.Icc 1.24697960 1.24697961)
    (hz : (pR 2).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.008564 ≤ net x := by
  refine le_trans ?_ (interval_packet 2 1.246979605 0.000000005 0
    ![0.3681384, 1.1777253, 0, 1.5458636, 0.1474141]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.02327539084
    · log_certificate 1.07638459831
    · exact (hk rfl).elim
    · log_certificate 1.10143786364
    · log_certificate 1.00925595509

theorem packet3_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.79128785) (-1.79128784))
    (hz : (pR 3).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    (-0.0855601) ≤ net x := by
  refine le_trans ?_ (interval_packet 3 (-1.791287845) 0.000000005 (-15.836145)
    ![(-1.5667991), (-1.5667992), (-3.1335977), 0, (-1.8008925)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.90671695597
    · log_certificate 0.9067169503
    · log_certificate 0.82213566383
    · exact (hk rfl).elim
    · log_certificate 0.89354750252

theorem packet3_1 {x : ℝ} (hx : x ∈ Set.Icc 2.79128784 2.79128785)
    (hz : (pR 3).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0858314 ≤ net x := by
  refine le_trans ?_ (interval_packet 3 2.791287845 0.000000005 0
    ![1.5667993, 1.5667993, 3.1335985, 0, 2.8995051]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.10288001775
    · log_certificate 1.10288001775
    · log_certificate 1.21634432583
    · exact (hk rfl).elim
    · log_certificate 1.1986777433

theorem packet4_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.84291577) (-1.84291576))
    (hz : (pR 4).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    (-0.1682981) ≤ net x := by
  refine le_trans ?_ (interval_packet 4 (-1.842915765) 0.000000005 (-15.836145)
    ![(-0.9254865), (-1.850973), (-1.7316294), (-1.4302282), 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.94379820059
    · log_certificate 0.89075504343
    · log_certificate 0.89742400392
    · log_certificate 0.9144895278
    · exact (hk rfl).elim

theorem packet4_1 {x : ℝ} (hx : x ∈ Set.Icc (-1.51861040) (-1.51861039))
    (hz : (pR 4).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    12.294821 ≤ net x := by
  refine le_trans ?_ (interval_packet 4 (-1.518610395) 0.000000005 0
    ![(-0.3655391), (-0.7310783), (-0.1729101), 0.1614487, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.97741280441
    · log_certificate 0.95533578425
    · log_certificate 0.9892513033
    · log_certificate 1.01014162495
    · exact (hk rfl).elim

theorem packet4_2 {x : ℝ} (hx : x ∈ Set.Icc 1.11174865 1.11174866)
    (hz : (pR 4).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0301206 ≤ net x := by
  refine le_trans ?_ (interval_packet 4 1.111748655 0.000000005 0
    ![0.5675925, 1.1351849, (-0.4887257), 1.5842768, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.03611125933
    · log_certificate 1.073526535
    · log_certificate 0.96991643929
    · log_certificate 1.10408540007
    · exact (hk rfl).elim

theorem packet4_3 {x : ℝ} (hx : x ∈ Set.Icc 2.24977751 2.24977752)
    (hz : (pR 4).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0711005 ≤ net x := by
  refine le_trans ?_ (interval_packet 4 2.249777515 0.000000005 0
    ![0.7234334, 1.4468667, 2.3932656, 0.7831153, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.04625234849
    · log_certificate 1.09464396989
    · log_certificate 1.16134532958
    · log_certificate 1.05016228172
    · exact (hk rfl).elim

theorem packet_root (i : Fin 5) {x : ℝ} (h : x ∈ (pR i).roots) :
    (pR i).eval x = 0 :=
  (mem_roots (auxPoly_monic i).ne_zero).mp h

theorem packet_bounds (i : Fin 5) : 0 ≤ ((pR i).roots.map net).sum := by
  fin_cases i
  · change 0 ≤ ((pR 0).roots.map net).sum
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    have hlow : (1.73205080 : ℝ) ≤ Real.sqrt 3 := by nlinarith
    have hup : Real.sqrt 3 ≤ (1.73205081 : ℝ) := by nlinarith
    rw [roots_0]
    have ha := packet0_0 (x := -Real.sqrt 3) ⟨by linarith, by linarith⟩
      (packet_root 0 (by rw [roots_0]; simp))
      (by simpa using phi_lower_right (x := -Real.sqrt 3) le_rfl)
    have hb := packet0_1 ⟨hlow, hup⟩
      (packet_root 0 (by rw [roots_0]; simp))
      (by simpa using phi_lower_right (x := Real.sqrt 3) (by linarith))
    simp
    linarith
  · change 0 ≤ ((pR 1).roots.map net).sum
    rw [roots_1]
    have h := packet1_0 (x := -2) ⟨le_rfl, le_rfl⟩
      (packet_root 1 (by rw [roots_1]; simp))
      (by simpa [tailPenalty] using phi_lower_left (-2))
    simp
    linarith
  · change 0 ≤ ((pR 2).roots.map net).sum
    obtain ⟨x0, x1, x2, h0, h1, h2, he⟩ := roots_2
    rw [he]
    have hb0 := packet2_0 h0 (packet_root 2 (x := x0) (by rw [he]; simp))
      (by simpa [tailPenalty] using phi_lower_left x0)
    have hb1 := packet2_1 h1 (packet_root 2 (x := x1) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x1) (split_bound.le.trans (by linarith [h1.1])))
    have hb2 := packet2_2 h2 (packet_root 2 (x := x2) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x2) (split_bound.le.trans (by linarith [h2.1])))
    simp
    linarith
  · change 0 ≤ ((pR 3).roots.map net).sum
    obtain ⟨x0, x1, h0, h1, he⟩ := roots_3
    rw [he]
    have hb0 := packet3_0 h0 (packet_root 3 (x := x0) (by rw [he]; simp))
      (by simpa [tailPenalty] using phi_lower_left x0)
    have hb1 := packet3_1 h1 (packet_root 3 (x := x1) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x1) (split_bound.le.trans (by linarith [h1.1])))
    simp
    linarith
  · change 0 ≤ ((pR 4).roots.map net).sum
    obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, he⟩ := roots_4
    rw [he]
    have hb0 := packet4_0 h0 (packet_root 4 (x := x0) (by rw [he]; simp))
      (by simpa [tailPenalty] using phi_lower_left x0)
    have hb1 := packet4_1 h1 (packet_root 4 (x := x1) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x1) (split_bound.le.trans (by linarith [h1.1])))
    have hb2 := packet4_2 h2 (packet_root 4 (x := x2) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x2) (split_bound.le.trans (by linarith [h2.1])))
    have hb3 := packet4_3 h3 (packet_root 4 (x := x3) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x3) (split_bound.le.trans (by linarith [h3.1])))
    simp
    linarith

end FormalChemResearch.MoharMedians.D4
