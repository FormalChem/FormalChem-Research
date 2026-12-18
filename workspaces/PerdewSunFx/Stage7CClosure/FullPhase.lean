import Stage7CClosure.FullEval
import Stage7CClosure.FullHermite
import Stage7CClosure.FullYukawa
import Stage7CClosure.FactoredTime

noncomputable section
namespace Stage7C.Full
open Signed Factored PerdewSunSchurPSD6
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {w : Table} {t : ℝ}

theorem range_has (hw : w.ok = true) (hd : |displacement w.m t| ≤ val w.r)
    {f : Family} (hf : ratesOK f = true) (i : ℕ) :
    Has (phaseRange w f i) (combined f i t) := by
  obtain ⟨c,hc,he⟩ := approximation hw hd hf i
  have hx : Has ⟨-w.r,w.r⟩ (displacement w.m t) := by
    simpa only [Has,val,Int.cast_neg,neg_div] using abs_le.mp hd
  have hp := (eval_models (f := c) (F := term f w.m w.r w.rows.length i)
    (constant (δ := 0) hx) 0 w.rows.length (fun j _ hj => hc j (by simpa using hj))).base
  have eq (a n : ℕ) : (evalJ (constJ (Range.mk (-w.r) w.r))
      (term f w.m w.r w.rows.length i) a n).base =
      horner ⟨-w.r,w.r⟩ (term f w.m w.r w.rows.length i) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [evalJ,Jet.add,Jet.mul,ih,horner]; rfl
  rw [he]
  simpa only [phaseRange,series,eq,Nat.zero_add] using hp

theorem herm_wave (b : Fin blocksE.length) (j : Fin 8) (t : ℝ) :
    wave hermite j.val b.val t =
      ∑ l : Fin 7, (entry (block blocksE b.val) 0 (Dyad.here j.val l.val) t +
        ∑ i : Fin 8, entry (block blocksE b.val) (Dyad.here i.val 0) (Dyad.here j.val l.val) t) *
          Dyad.lagZero l.val := by
  have h := each_lt (each_lt hermite_ok b.isLt) j.isLt
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  simp only [wave,coord,hermite,Family.freq,h.1,h.2,projectE,isum_fin,Finset.sum_div,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [entry,leftE,isum_fin,Int.cast_mul,Int.cast_natCast,Int.cast_add,Dyad.lagZero,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div]
  ring

theorem herm_combined (t : ℝ) (j : Fin 8) :
    combined hermite j.val t = eCoeff t j := by
  change (∑ b : Fin blocksE.length, wave hermite _ b.val t) = _
  simp_rw [herm_wave]
  rw [Finset.sum_comm,eCoeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_comm (f := fun b : Fin blocksE.length =>
    fun i : Fin 8 => entry (block blocksE b.val) (Dyad.here i.val 0) (Dyad.here j.val l.val) t)]
  rfl

def pack (b i : ℕ) (s : Bool) := packedY (highY b) (lowY b) s i

def waveY (b i : ℕ) (t : ℝ) :=
  (wave high i b t * 2^64 + wave low i b t) / 2^58

def cumulative (t : ℝ) (i : ℕ) :=
  (combined high i t * 2^64 + combined low i t) / 2^58

theorem wave_packed (b i : ℕ) (t : ℝ) :
    waveY b i t =
    let θ := ((block blocksY b).freq : ℝ)/8 * Real.log t
    Real.cos θ * ((pack b i false : ℝ)/2^174) - Real.sin θ * ((pack b i true : ℝ)/2^174) := by
  simp only [waveY,wave,coord,high,low,Family.freq,pack,packedY,Int.cast_add,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

theorem project_wave (b : Fin blocksY.length) (i : Option YI) (t : ℝ) :
    let r := Dyad.slot Fin.val i
    let B := block blocksY b.val
    let θ := (B.freq : ℝ)/8 * Real.log t
    Real.cos θ * ((projectY false B r : ℝ)/2^174) -
    Real.sin θ * ((projectY true B r : ℝ)/2^174) =
      ∑ j : YI, entry B r (j.val+1) t * rateY j ^ 2 := by
  simp only [projectY,isum_fin,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [entry,rateY,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  ring

theorem cumulative_sum (t : ℝ) (i : ℕ) :
    cumulative t i = ∑ b : Fin blocksY.length, waveY b.val i t := by
  change ((∑ b : Fin blocksY.length, wave high i b.val t) * 2^64 +
    (∑ b : Fin blocksY.length, wave low i b.val t)) / 2^58 = _
  rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_div]; rfl

theorem yCoeff_eq (t : ℝ) (i : Option YI) :
    yCoeff t i = ∑ b : Fin blocksY.length,
      ∑ j : YI, entry (block blocksY b.val) (Dyad.slot Fin.val i) (j.val+1) t * rateY j ^ 2 := by
  simp only [yCoeff,field,matrix,Finset.sum_mul]
  exact Finset.sum_comm

theorem cumulative_last (t : ℝ) : cumulative t 14 = yCoeff t none := by
  rw [cumulative_sum,yCoeff_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := each_lt yukawa_ok b.isLt
  simp only [matchY,Bool.and_eq_true,beq_iff_eq] at h
  rw [wave_packed,← project_wave]
  simp only [Dyad.slot,pack,h.1.1,h.1.2]

theorem cumulative_step (t : ℝ) (i : YI) :
    cumulative t i.val - cumulative t (i.val+1) = yCoeff t (some i) := by
  rw [cumulative_sum,cumulative_sum,← Finset.sum_sub_distrib,yCoeff_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := each_lt yukawa_ok b.isLt
  rw [matchY,Bool.and_eq_true] at h
  have hi := each_lt h.2 i.isLt
  simp only [Bool.and_eq_true,beq_iff_eq] at hi
  rw [wave_packed,wave_packed,← project_wave]
  simp only [Dyad.slot,pack,← hi.1,← hi.2,Int.cast_sub]
  ring

theorem caps_le {h : Caps} (hw : w.ok = true) (hd : |displacement w.m t| ≤ val w.r)
    (hc : checkCaps w h = true) :
    (∑ j : Fin 8, eCoeff t j * s6Pi32 (rateE j)) + 382000 ≤ (h.g : ℝ) ∧
    ∀ i : Fin 15, cumulative t i.val / (4*Real.pi) ≤ val (h.amplitude i.val) := by
  rw [checkCaps,Bool.and_eq_true,decide_eq_true_eq] at hc
  constructor
  · have he : Has (hermRange w) (∑ j : Fin 8, eCoeff t j * s6Pi32 (rateE j)) :=
      has_sum fun j => (herm_combined t j ▸ range_has hw hd
        (f := hermite) gaussian_freq j.val : Has (phaseRange w hermite j.val) (eCoeff t j)).mul (pref_has j)
    refine (add_le_add he.2 le_rfl).trans ?_
    have ht := Int.cast_le (R := ℝ) |>.mpr hc.1
    rw [val,← le_sub_iff_add_le]
    push_cast at ht
    rw [div_le_iff₀ upos]
    linarith only [ht]
  · intro i
    let k := i.val
    have hy := (((range_has hw hd (f := high) yukawa_freq k).scale (2^64)).add
      (range_has hw hd (f := low) yukawa_freq k)).down (by decide : 0 < 2^58)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hy
    have hm : cumulative t k ≤ val (yukRange w k).hi := hy.2
    have hn := of_decide_eq_true (each_lt hc.2 i.isLt)
    have hk : val (yukRange w k).hi ≤ val (h.amplitude k)*12 := by
      rw [val,val,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ upos.le
      exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    refine (hm.trans hk).trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) upos.le))
    linarith only [Real.pi_gt_three]

end Stage7C.Full
