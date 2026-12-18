import Phase5R5Master
import RadixSoundness
import BinaryEdgeStrict
import AffinePoly
import SweepCorrectness

/-! # Track 5B R5 statement module

Explicit `theorem` restatements of every declared result of the R5 shared
layer, for `./scripts/verify_axioms.sh --statement-module`.  Each statement is
written out in full (never `def … : Prop`), with binder order matching the
certified declaration exactly, so the auditor's `isDefEq` check binds it to the
kernel type.

-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace RefinedBMV.Phase5R5.Spec

noncomputable section

/-! ## Radix / bit-packing soundness -/

theorem horner_append (b : ℤ) (l r : List ℤ) :
    RefinedBMV.Phase5R5.horner b (l ++ r) =
      RefinedBMV.Phase5R5.horner b l + b ^ l.length * RefinedBMV.Phase5R5.horner b r :=
  RefinedBMV.Phase5R5.horner_append b l r

theorem horner_merge (b : ℤ) (c0 c1 : ℤ) :
    RefinedBMV.Phase5R5.horner (b * b) [c0 + b * c1] =
      RefinedBMV.Phase5R5.horner b [c0, c1] :=
  RefinedBMV.Phase5R5.horner_merge b c0 c1

theorem horner_zero {b : ℤ} {ds : List ℤ} (hz : ∀ d ∈ ds, d = 0) :
    RefinedBMV.Phase5R5.horner b ds = 0 :=
  RefinedBMV.Phase5R5.horner_zero hz

theorem horner_drop_zero_high {b : ℤ} {rest zeros : List ℤ}
    (hz : ∀ d ∈ zeros, d = 0) :
    RefinedBMV.Phase5R5.horner b (rest ++ zeros) = RefinedBMV.Phase5R5.horner b rest :=
  RefinedBMV.Phase5R5.horner_drop_zero_high hz

theorem packLE_mod_base (w : ℕ) (v rest : ℕ) (hv : v < 2 ^ w) :
    (v + 2 ^ w * rest) % (2 ^ w) = v :=
  RefinedBMV.Phase5R5.packLE_mod_base w v rest hv

theorem packLE_div_base (w : ℕ) (v rest : ℕ) (hv : v < 2 ^ w) :
    (v + 2 ^ w * rest) / (2 ^ w) = rest :=
  RefinedBMV.Phase5R5.packLE_div_base w v rest hv

theorem packLE_lt_pow (w : ℕ) {vals : List ℕ} (hb : ∀ v ∈ vals, v < 2 ^ w) :
    RefinedBMV.Phase5R5.packLE w vals < (2 ^ w) ^ vals.length :=
  RefinedBMV.Phase5R5.packLE_lt_pow w hb

theorem signedDigit_mem (w : ℕ) (n : ℕ) :
    (0 : ℤ) ≤ (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) :=
  RefinedBMV.Phase5R5.signedDigit_mem w n

theorem signedDigit_lt_base (w : ℕ) (n : ℕ) :
    (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) - (2 ^ w / 2 : ℕ) < (2 ^ w : ℤ) :=
  RefinedBMV.Phase5R5.signedDigit_lt_base w n

/-! ## Binary edge strict positivity -/

theorem chain_nonneg {rates : List ℝ} {f : ℝ → ℝ}
    (h : RefinedBMV.Phase5R5.Chain rates f) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  RefinedBMV.Phase5R5.chain_nonneg h hx

theorem chain_strict {rates : List ℝ} {f : ℝ → ℝ}
    (h : RefinedBMV.Phase5R5.Chain rates f) (hf0 : 0 < f 0) {x : ℝ} (hx : 0 < x) :
    0 < f x :=
  RefinedBMV.Phase5R5.chain_strict h hf0 hx

theorem w1_constant_term_pos : (276480 : ℤ) > 0 :=
  RefinedBMV.Phase5R5.w1_constant_term_pos

theorem det_constant_term_pos : (42807066624000 : ℤ) > 0 :=
  RefinedBMV.Phase5R5.det_constant_term_pos

theorem w1_pivot_strict {M : ℝ} (hM : 0 < M) :
    0 < (276480 : ℝ) + (631296 : ℝ) * M + (518400 : ℝ) * M ^ 2 +
        (195840 : ℝ) * M ^ 3 + (34560 : ℝ) * M ^ 4 + (2304 : ℝ) * M ^ 5 :=
  RefinedBMV.Phase5R5.w1_pivot_strict hM

theorem det_pivot_strict {M : ℝ} (hM : 0 < M) :
    0 < (42807066624000 : ℝ) + (195485604249600 : ℝ) * M +
        (383705898024960 : ℝ) * M ^ 2 + (427178852352000 : ℝ) * M ^ 3 +
        (299664329932800 : ℝ) * M ^ 4 + (138855422361600 : ℝ) * M ^ 5 +
        (43172710318080 : ℝ) * M ^ 6 + (8918138880000 : ℝ) * M ^ 7 +
        (1174221619200 : ℝ) * M ^ 8 + (89181388800 : ℝ) * M ^ 9 +
        (2972712960 : ℝ) * M ^ 10 :=
  RefinedBMV.Phase5R5.det_pivot_strict hM

/-! ## Affine advance algebra -/

theorem polyVal_adv_aux (X : ℝ) (s o : ℤ) :
    ∀ (c : List ℤ) (prev : ℤ),
      RefinedBMV.Phase5R5.polyVal X (RefinedBMV.Phase5R5.adv s o c prev) =
        ((s : ℝ) * X + ((s : ℝ) + (o : ℝ))) * RefinedBMV.Phase5R5.polyVal X c +
          (s : ℝ) * (prev : ℝ) :=
  RefinedBMV.Phase5R5.polyVal_adv_aux X s o

theorem polyVal_adv (X : ℝ) (s o : ℤ) (c : List ℤ) :
    RefinedBMV.Phase5R5.polyVal X (RefinedBMV.Phase5R5.adv s o c 0) =
      ((s : ℝ) * X + ((s : ℝ) + (o : ℝ))) * RefinedBMV.Phase5R5.polyVal X c :=
  RefinedBMV.Phase5R5.polyVal_adv X s o c

theorem factor_nonneg {X : ℝ} {s o : ℤ} (hX : 0 ≤ X) (hs : 0 ≤ s) (hos : 0 ≤ o + s) :
    0 ≤ (s : ℝ) * X + ((s : ℝ) + (o : ℝ)) :=
  RefinedBMV.Phase5R5.factor_nonneg hX hs hos

theorem polyVal_nonneg {X : ℝ} {c : List ℤ} (hX : 0 ≤ X)
    (h : ∀ v ∈ c, (0 : ℤ) ≤ v) :
    0 ≤ RefinedBMV.Phase5R5.polyVal X c :=
  RefinedBMV.Phase5R5.polyVal_nonneg hX h

theorem adv_nonneg {s o : ℤ} (hs : 0 ≤ s) (hos : 0 ≤ o + s) :
    ∀ (c : List ℤ) (prev : ℤ), (0 : ℤ) ≤ prev → (∀ v ∈ c, (0 : ℤ) ≤ v) →
      ∀ v ∈ RefinedBMV.Phase5R5.adv s o c prev, (0 : ℤ) ≤ v :=
  RefinedBMV.Phase5R5.adv_nonneg hs hos

/-! ## Sweep correctness -/

theorem zipAdd_nil_left (d : List ℤ) : RefinedBMV.Phase5R5.zipAdd [] d = d := rfl

theorem sweep_sound {n : ℕ} {cells : List RefinedBMV.Phase5R5.Cell}
    (h : RefinedBMV.Phase5R5.sweep n cells = true) :
    ∀ z ∈ RefinedBMV.Phase5R5.trace n cells, ∀ v ∈ z, (0 : ℤ) ≤ v :=
  RefinedBMV.Phase5R5.sweep_sound h

theorem row_sign {n : ℕ} {cells : List RefinedBMV.Phase5R5.Cell}
    (h : RefinedBMV.Phase5R5.sweep n cells = true) :
    ∀ z ∈ RefinedBMV.Phase5R5.trace n cells, ∀ M : ℝ, 0 ≤ M →
      0 ≤ RefinedBMV.Phase5R5.polyVal M z :=
  RefinedBMV.Phase5R5.row_sign h

open Phase5R3
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem quartic_d3_all_n_hermitian :
    ∀ n : ℕ, 1 ≤ n → ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.IsHermitian →
      (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (RefinedBMV.wordAvg n 4 A B).re :=
  RefinedBMV.Phase5R5.quartic_d3_all_n_hermitian

theorem conjectureE_d3_all_n_quartic :
    ∀ n : ℕ, 1 ≤ n → RefinedBMV.ConjectureE 3 n 4 :=
  RefinedBMV.Phase5R5.conjectureE_d3_all_n_quartic

theorem conjectureL_d3_all_n_quartic :
    ∀ n : ℕ, 1 ≤ n → RefinedBMV.ConjectureL 3 n 4 :=
  RefinedBMV.Phase5R5.conjectureL_d3_all_n_quartic

theorem conjectureL_d3_all_m_quartic :
    ∀ m : ℕ, 1 ≤ m → RefinedBMV.ConjectureL 3 4 m :=
  RefinedBMV.Phase5R5.conjectureL_d3_all_m_quartic

theorem quartic_d3_continuum_hermitian :
    ∀ H B : Matrix (Fin 3) (Fin 3) ℂ, H.IsHermitian → B.IsHermitian →
      0 ≤ RefinedBMV.Phase5R3.continuousDefect 4 H B :=
  RefinedBMV.Phase5R5.quartic_d3_continuum_hermitian

theorem target_r5_d3_quartic :
    (∀ H B : Matrix (Fin 3) (Fin 3) ℂ, H.IsHermitian → B.IsHermitian →
      0 ≤ RefinedBMV.Phase5R3.continuousDefect 4 H B) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.IsHermitian →
        (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (RefinedBMV.wordAvg n 4 A B).re) ∧
      RefinedBMV.ConjectureE 3 n 4 ∧ RefinedBMV.ConjectureL 3 n 4 :=
  RefinedBMV.Phase5R5.target_r5_d3_quartic

theorem source_identity (n : ℕ) : SourceIdentity n :=
  RefinedBMV.Phase5R5.source_identity n

theorem certified_rows : AllCertified := RefinedBMV.Phase5R5.certified_rows

theorem binary_edge_posDef {n : ℕ} (hn : 1 ≤ n) {a : V}
    (ha : ∀ i, 0 < a i) (hi : Function.Injective a)
    {B : B3} (hB : ∀ i j, i ≠ j → B i j ≠ 0) : (edgeM (slots n a) B).PosDef :=
  RefinedBMV.Phase5R5.binary_edge_posDef hn ha hi hB

theorem direct_sound {s : AffineSource} {k B K d : ℕ}
    (h : directCheck s k B K d = true) :
    checkColumn B K d (projected s k) = true :=
  RefinedBMV.Phase5R5.direct_sound h

theorem laneCheck_sound {b d z : ℕ} {cs : List ℤ} (hb : 2 ≤ b)
    (he : horner b cs = (z : ℤ))
    (hbnd : ∀ a ∈ cs, 2 * a.natAbs < b)
    (h : laneCheck b (b / 2) d z = true) :
    ∀ a ∈ cs, 0 ≤ a :=
  RefinedBMV.Phase5R5.laneCheck_sound hb he hbnd h

end

end RefinedBMV.Phase5R5.Spec
