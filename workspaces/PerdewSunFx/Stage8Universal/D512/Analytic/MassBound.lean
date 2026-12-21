import Stage8Universal.D512.Analytic.MassCheck_0
import Stage8Universal.D512.Analytic.MassCheck_1
import Stage8Universal.D512.Analytic.MassCheck_2
import Stage8Universal.D512.Analytic.MassCheck_3
import Stage8Universal.D512.Analytic.MassCheck_4
import Stage8Universal.D512.Analytic.MassCheck_5
import Stage8Universal.D512.Analytic.MassCheck_6
import Stage8Universal.D512.Analytic.MassCheck_7
import Stage8Universal.D512.Analytic.MassCheck_8
import Stage8Universal.D512.Analytic.MassCheck_9
import Stage8Universal.D512.Analytic.MassCheck_10
import Stage8Universal.D512.Analytic.MassCheck_11
import Stage8Universal.D512.Analytic.MassCheck_12
import Stage8Universal.D512.Analytic.MassCheck_13
import Stage8Universal.D512.Analytic.MassCheck_14
import Stage8Universal.D512.Analytic.MassCheck_15
import Stage8Universal.D512.Analytic.MassCheck_16
import Stage8Universal.D512.Analytic.MassCheck_17
import Stage8Universal.D512.Analytic.MassCheck_18
import Stage8Universal.D512.Analytic.MassCheck_19
import Stage8Universal.D512.Analytic.MassCheck_20
import Stage8Universal.D512.Analytic.MassCheck_21
import Stage8Universal.D512.Analytic.MassCheck_22
import Stage8Universal.D512.Analytic.MassCheck_23
import Stage8Universal.D512.Analytic.MassCheck_24
import Stage8Universal.D512.Analytic.MassCheck_25
import Stage8Universal.D512.Analytic.MassCheck_26
import Stage8Universal.D512.Analytic.MassCheck_27
import Stage8Universal.D512.Analytic.MassCheck_28
import Stage8Universal.D512.Analytic.MassCheck_29
import Stage8Universal.D512.Analytic.MassCheck_30
import Stage8Universal.D512.Analytic.MassCheck_31
import Stage8Universal.D512.Analytic.MassCheck_32
import Stage8Universal.D512.Analytic.MassCheck_33
import Stage8Universal.D512.Analytic.MassCheck_34
import Stage8Universal.D512.Analytic.MassCheck_35
import Stage8Universal.D512.Analytic.MassCheck_36
import Stage8Universal.D512.Analytic.MassCheck_37
import Stage8Universal.D512.Analytic.MassCheck_38
import Stage8Universal.D512.Analytic.MassCheck_39
import Stage8Universal.D512.Analytic.MassCheck_40
import Stage8Universal.D512.Analytic.MassCheck_41
import Stage8Universal.D512.Analytic.MassCheck_42
import Stage8Universal.D512.Analytic.MassCheck_43
import Stage8Universal.D512.Analytic.MassCheck_44
import Stage8Universal.D512.Analytic.MassCheck_45
import Stage8Universal.D512.Analytic.MassCheck_46
import Stage8Universal.D512.Analytic.MassCheck_47
import Stage8Universal.D512.Analytic.MassCheck_48
import Stage8Universal.D512.Analytic.MassCheck_49
import Stage8Universal.D512.Analytic.MassCheck_50
import Stage8Universal.D512.Analytic.MassCheck_51
import Stage8Universal.D512.Analytic.MassCheck_52
import Stage8Universal.D512.Analytic.MassCheck_53
import Stage8Universal.D512.Analytic.MassCheck_54
import Stage8Universal.D512.Analytic.MassCheck_55
import Stage8Universal.D512.Analytic.MassCheck_56
import Stage8Universal.D512.Analytic.MassCheck_57
import Stage8Universal.D512.Analytic.MassCheck_58
import Stage8Universal.D512.Analytic.MassCheck_59
import Stage8Universal.D512.Analytic.MassCheck_60
import Stage8Universal.D512.Analytic.MassCheck_61
import Stage8Universal.D512.Analytic.MassCheck_62
import Stage8Universal.D512.Analytic.MassCheck_63
import Stage8Universal.D512.Analytic.MassCheck_64
import Stage8Universal.Analytic.Laurent

namespace Stage8Universal.D512
open Stage8Universal.Core Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem foldl_range_sum (g : Nat → Nat) (n : Nat) :
    List.foldl (fun a j => a + g j) 0 (List.range n) = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [Finset.sum_range_succ]

private theorem colL1_eq_sum (v : Int) :
    colL1 v = ∑ j ∈ Finset.range 514, (decode v j).natAbs := by
  unfold colL1
  exact foldl_range_sum (fun j => (decode v j).natAbs) 514

private theorem sum_range_getD (l : List Int) (f : Int → Nat) :
    (∑ k ∈ Finset.range l.length, f (l[k]?.getD 0)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have he : (∑ k ∈ Finset.range xs.length, f ((x :: xs)[k + 1]?.getD 0)) =
        ∑ k ∈ Finset.range xs.length, f (xs[k]?.getD 0) := rfl
    rw [he, ih]
    simp [Nat.add_comm]

theorem ctab_l1_eq :
    (∑ j ∈ Finset.range 514, ∑ k ∈ Finset.range 1026, (Ctab j (k+1)).natAbs) =
      1680045819790954273845 := by
  have h1 : ∀ k ∈ Finset.range 1026,
      (∑ j ∈ Finset.range 514, (Ctab j (k+1)).natAbs) = colL1 (columns[k]?.getD 0) := by
    intro k hk
    simp only [Ctab, Nat.add_sub_cancel]
    exact (colL1_eq_sum _).symm
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl h1]
  have h2 : (∑ k ∈ Finset.range 1026, colL1 (columns[k]?.getD 0)) =
      (columns.map colL1).sum := by
    have h := sum_range_getD columns colL1
    rw [columns_length] at h
    exact h
  rw [h2]
  have hsplit : columns = colsChunk0 ++ colsChunk1 ++ colsChunk2 ++ colsChunk3 ++ colsChunk4 ++ colsChunk5 ++ colsChunk6 ++ colsChunk7 ++ colsChunk8 ++ colsChunk9 ++ colsChunk10 ++ colsChunk11 ++ colsChunk12 ++ colsChunk13 ++ colsChunk14 ++ colsChunk15 ++ colsChunk16 ++ colsChunk17 ++ colsChunk18 ++ colsChunk19 ++ colsChunk20 ++ colsChunk21 ++ colsChunk22 ++ colsChunk23 ++ colsChunk24 ++ colsChunk25 ++ colsChunk26 ++ colsChunk27 ++ colsChunk28 ++ colsChunk29 ++ colsChunk30 ++ colsChunk31 ++ colsChunk32 ++ colsChunk33 ++ colsChunk34 ++ colsChunk35 ++ colsChunk36 ++ colsChunk37 ++ colsChunk38 ++ colsChunk39 ++ colsChunk40 ++ colsChunk41 ++ colsChunk42 ++ colsChunk43 ++ colsChunk44 ++ colsChunk45 ++ colsChunk46 ++ colsChunk47 ++ colsChunk48 ++ colsChunk49 ++ colsChunk50 ++ colsChunk51 ++ colsChunk52 ++ colsChunk53 ++ colsChunk54 ++ colsChunk55 ++ colsChunk56 ++ colsChunk57 ++ colsChunk58 ++ colsChunk59 ++ colsChunk60 ++ colsChunk61 ++ colsChunk62 ++ colsChunk63 ++ colsChunk64 := rfl
  rw [hsplit]
  simp only [List.map_append, List.sum_append]
  rw [chunkSum0, chunkSum1, chunkSum2, chunkSum3, chunkSum4, chunkSum5, chunkSum6, chunkSum7, chunkSum8, chunkSum9, chunkSum10, chunkSum11, chunkSum12, chunkSum13, chunkSum14, chunkSum15, chunkSum16, chunkSum17, chunkSum18, chunkSum19, chunkSum20, chunkSum21, chunkSum22, chunkSum23, chunkSum24, chunkSum25, chunkSum26, chunkSum27, chunkSum28, chunkSum29, chunkSum30, chunkSum31, chunkSum32, chunkSum33, chunkSum34, chunkSum35, chunkSum36, chunkSum37, chunkSum38, chunkSum39, chunkSum40, chunkSum41, chunkSum42, chunkSum43, chunkSum44, chunkSum45, chunkSum46, chunkSum47, chunkSum48, chunkSum49, chunkSum50, chunkSum51, chunkSum52, chunkSum53, chunkSum54, chunkSum55, chunkSum56, chunkSum57, chunkSum58, chunkSum59, chunkSum60, chunkSum61, chunkSum62, chunkSum63, chunkSum64]

theorem coefficientMass_eq :
    Laguerre.coefficientMass 512 Ctab = (1680045819790954273845 : ℝ) / 2^56 := by
  have hL1 := ctab_l1_eq
  unfold Laguerre.coefficientMass
  change (∑ j ∈ Finset.range 514, ∑ k ∈ Finset.range 1026,
      |((Ctab j (k+1) : ℤ) : ℝ) / 2^56|) = _
  have hterm : ∀ (j k : Nat),
      |((Ctab j (k+1) : ℤ) : ℝ) / 2^56| = ((Ctab j (k+1)).natAbs : ℝ) / 2^56 := by
    intro j k
    set x : Int := Ctab j (k+1)
    have hx : |(x : ℝ)| = (x.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^56)]
    rw [hx]
  have hstep : ∀ j ∈ Finset.range 514,
      (∑ k ∈ Finset.range 1026, |((Ctab j (k+1) : ℤ) : ℝ) / 2^56|) =
      (∑ k ∈ Finset.range 1026, ((Ctab j (k+1)).natAbs : ℝ)) / 2^56 := by
    intro j hj
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    exact hterm j k
  have hnum : (∑ j ∈ Finset.range 514, ∑ k ∈ Finset.range 1026,
      ((Ctab j (k+1)).natAbs : ℝ)) = (1680045819790954273845 : ℝ) := by
    have hcast : (∑ j ∈ Finset.range 514, ∑ k ∈ Finset.range 1026,
        ((Ctab j (k+1)).natAbs : ℝ)) =
        ((∑ j ∈ Finset.range 514, ∑ k ∈ Finset.range 1026,
          (Ctab j (k+1)).natAbs : Nat) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.cast_sum]
    rw [hcast, hL1]
    norm_num
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.sum_div]
  rw [hnum]
end Stage8Universal.D512
