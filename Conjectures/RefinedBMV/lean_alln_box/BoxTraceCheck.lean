import BoxMass
import BoxMergedBounds
import BoxInputBinding
import BoxIntegerPlaneSound
import BoxHardQSource

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private theorem positive_comp (c : ℚ) (hc : 0 ≤ c) (k d u : ℕ) :
    boxAxisPositive c k d u = (boxAxisPoly c k d u).comp (C (-1)*X) := by
  ext j
  rw [comp_C_mul_X_coeff,box_axis_poly_coeff,← box_axis_entry_abs c hc]
  rw [boxAxisPositive,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases h : j≤k-d <;> simp [h,boxAxisEntry,Nat.lt_succ_iff]

private theorem major_comp (a : BoxAtom) (k l : ℕ) (hb : 0 ≤ a.betaThirds) (hq : 0 ≤ a.qThirds) :
    a.majorPoly k l = (a.majorSigned.powerPoly k l).comp (C (-1)*X) := by
  unfold BoxAtom.majorPoly BoxAtom.powerPoly
  rw [positive_comp (a.betaThirds/3) (by positivity : 0 ≤ (a.betaThirds:ℚ)/3),
    positive_comp (a.qThirds/3) (by positivity : 0 ≤ (a.qThirds:ℚ)/3)]
  simp only [BoxAtom.majorSigned,mul_comp,pow_comp,C_comp,X_comp,neg_comp,one_comp,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_abs,map_mul,map_pow,map_neg,map_one]
  have hsign : ((-1:Polynomial ℚ)^a.epsDegree)*(-1)^a.epsDegree = 1 := by rw [← mul_pow]; norm_num
  simp only [mul_pow]
  linear_combination -(C |(a.weight:ℚ)| * X^a.epsDegree*(C (1/22:ℚ))^a.epsDegree*
    (boxAxisPoly (a.betaThirds/3) k a.betaDegree a.betaStep).comp ((-1)*X)*
    (boxAxisPoly (a.qThirds/3) l a.qDegree a.qStep).comp ((-1)*X)) * hsign

theorem box_major_coeff (s : List BoxAtom) (k l j : ℕ) (hs : ∀ a ∈ s, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) :
    (boxAtomsMajor s k l).coeff j = (boxAtomsPoly (s.map BoxAtom.majorSigned) k l).coeff j * (-1)^j := by
  have H : boxAtomsMajor s k l = (boxAtomsPoly (s.map BoxAtom.majorSigned) k l).comp (C (-1)*X) := by
    induction s with
    | nil => simp [boxAtomsMajor,boxAtomsPoly]
    | cons a t ih =>
      have h := hs a (by simp)
      simpa only [boxAtomsMajor,boxAtomsPoly,List.map_cons,List.sum_cons,add_comp,major_comp a k l h.1 h.2]
        using congrArg ((a.majorSigned.powerPoly k l).comp (C (-1)*X) + ·) (ih (fun b hb => hs b (by simp [hb])))
  rw [H,comp_C_mul_X_coeff]

theorem box_major_seed_sound (s : List BoxAtom) (kb lb prec k l j : ℕ)
    (hk : k ≤ kb) (hl : l ≤ lb) (hs : ∀ a ∈ s, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) :
    let m := (boxAtomsMajor s k l).coeff j * boxSeedScale kb lb prec k l
    0 ≤ boxMajorSeed s kb lb prec k l j ∧ (boxMajorSeed s kb lb prec k l j:ℚ) ≤ m ∧
      m < (boxMajorSeed s kb lb prec k l j:ℚ)+1 := by
  let n := boxRaw (s.map BoxAtom.majorSigned) kb lb k l j * (2^prec*kb^k*lb^l:ℕ)
  let den := boxSeedDen kb lb k l j
  have hd : 0 < den := by dsimp [den,boxSeedDen]; positivity
  have hq : (0:ℚ) < den := by exact_mod_cast hd
  have hn := box_scaled_raw_ratio (s.map BoxAtom.majorSigned) kb lb prec k l j hk hl
  change (n:ℚ)/(den:ℚ) = _ at hn
  have h : (boxAtomsMajor s k l).coeff j * boxSeedScale kb lb prec k l =
      (((-1)^j*n:ℤ):ℚ)/den := by
    rw [box_major_coeff s k l j hs,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    linear_combination -((-1:ℚ)^j)*hn
  have hp : 0 ≤ (boxAtomsMajor s k l).coeff j := (abs_nonneg _).trans (box_atoms_majorizes s k l j)
  have hx : 0 ≤ (((-1)^j*n:ℤ):ℚ)/den := by rw [← h]; unfold boxSeedScale; positivity
  have hnq : (0:ℚ) ≤ (((-1)^j*n:ℤ):ℚ) := by simpa using (le_div_iff₀ hq).1 hx
  have hn' : (0:ℤ) ≤ (-1)^j*n := by exact_mod_cast hnq
  change 0 ≤ ((-1)^j*n)/(den:ℤ) ∧ _ ≤ _ ∧ _ < _
  rw [h]
  refine ⟨Int.ediv_nonneg hn' (by exact_mod_cast hd.le),?_,?_⟩
  · apply (le_div_iff₀ hq).2
    exact_mod_cast Int.ediv_mul_le ((-1)^j*n) (by exact_mod_cast hd.ne' : (den:ℤ) ≠ 0)
  · apply (div_lt_iff₀ hq).2
    exact_mod_cast Int.lt_ediv_add_one_mul_self (a := (-1)^j*n) (by exact_mod_cast hd : (0:ℤ)<den)

end
end RefinedBMV.AllNCubic.Interior

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

/-- Restrict the input planes to the finite convolution rectangle.
All values used by a certified output point are within this rectangle. -/
def boxRestrict {α : Type*} [Zero α] (kb lb : ℕ) (f : ℕ → ℕ → α) (i j : ℕ) : α :=
  if i≤kb ∧ j≤lb then f i j else 0

private theorem scale_nonneg (kb lb prec k l : ℕ) : 0 ≤ boxSeedScale kb lb prec k l := by
  unfold boxSeedScale
  positivity

private def full (s : List BoxAtom) (kb lb prec : ℕ) : BoxPolyPlane :=
  boxRestrict kb lb fun i j => C (boxSeedScale kb lb prec i j)*boxAtomsPoly s i j

private def major (s : List BoxAtom) (kb lb prec : ℕ) : BoxPolyPlane :=
  boxRestrict kb lb fun i j => C (boxSeedScale kb lb prec i j)*boxAtomsMajor s i j

private def rounded (s : List BoxAtom) (kb lb prec i j n : ℕ) : ℚ :=
  boxRestrict kb lb (fun k l => (boxSeed s kb lb prec k l n:ℚ)) i j

private def kept (s : List BoxAtom) (kb lb prec d i j : ℕ) : Polynomial ℚ :=
  boxRestrict kb lb (fun k l => boxPrefix d (fun n => (boxMajorSeed s kb lb prec k l n:ℚ))) i j

def boxRoundedFactor (s : List BoxAtom) (kb lb prec d : ℕ)
    (hs : ∀ a ∈ s, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds)
    (delta : ℕ → ℕ → ℚ)
    (hd : ∀ k ≤ kb, ∀ l ≤ lb, ∀ n ≤ d,
      |(boxAtomsPoly s k l).coeff n * boxSeedScale kb lb prec k l-(boxSeed s kb lb prec k l n:ℚ)| ≤ delta k l) :
    BoxRoundedFactor d where
  full := full s kb lb prec
  major := major s kb lb prec
  signed := fun k l => boxPrefix d (rounded s kb lb prec k l)
  kept := kept s kb lb prec d
  norm := fun k l => boxPrefix d (fun n => |rounded s kb lb prec k l n|)
  upperNorm := fun k l => boxPrefix d (fun n => |rounded s kb lb prec k l n| + boxRestrict kb lb delta k l)
  majorizes := by
    intro k l n
    by_cases h : k≤kb ∧ l≤lb
    · simp only [full,major,boxRestrict,if_pos h,coeff_C_mul,abs_mul,abs_of_nonneg (scale_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (box_atoms_majorizes s k l n) (scale_nonneg ..)
    · simp [full,major,boxRestrict,h]
  retained := by
    intro k l
    by_cases h : k≤kb ∧ l≤lb
    · simp only [kept,major,boxRestrict,if_pos h]
      apply box_prefix_under
      · intro j
        rw [coeff_C_mul]
        exact mul_nonneg (scale_nonneg ..) ((abs_nonneg _).trans (box_atoms_majorizes s k l j))
      · intro j _
        rw [coeff_C_mul,mul_comm]
        have z := box_major_seed_sound s kb lb prec k l j h.1 h.2 hs
        exact ⟨z.1,z.2.1⟩
    · intro n; simp [kept,major,boxRestrict,h]
  rounded := by
    intro k l
    dsimp only
    by_cases h : k≤kb ∧ l≤lb
    · have R : rounded s kb lb prec k l = fun n => (boxSeed s kb lb prec k l n:ℚ) := by
        funext n; simp [rounded,boxRestrict,h]
      simp only [R,full,boxRestrict,if_pos h]
      apply box_rounded_input (C (boxSeedScale kb lb prec k l)*boxAtomsPoly s k l)
        (fun n => boxSeed s kb lb prec k l n) d (delta k l)
      intro n hn
      rw [coeff_C_mul,mul_comm]
      exact hd k h.1 l h.2 n hn
    · have R : rounded s kb lb prec k l = fun _ => (0:ℚ) := by
        funext n; simp [rounded,boxRestrict,h]
      simp only [R,full,boxRestrict,if_neg h]
      apply box_rounded_input (0 : Polynomial ℚ) (fun _ => 0) d 0
      intro n _; simp

theorem box_factor_full (s : List BoxAtom) (kb lb prec d : ℕ) (hs delta hd)
    (k l : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) :
    (boxRoundedFactor s kb lb prec d hs delta hd).full k l =
      C (boxSeedScale kb lb prec k l)*boxAtomsPoly s k l := by
  simp [boxRoundedFactor,full,boxRestrict,hk,hl]

theorem box_factor_major_mass (s : List BoxAtom) (kb lb prec d : ℕ) (hs delta hd)
    (k l : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) :
    ((boxRoundedFactor s kb lb prec d hs delta hd).major k l).eval 1 ≤
      (boxMassUpper s kb lb prec k l:ℚ) := by
  simpa [boxRoundedFactor,major,boxRestrict,hk,hl] using
    box_major_mass_upper s kb lb prec k l hs

theorem box_factor_signed_coeff (s : List BoxAtom) (kb lb prec d : ℕ) (hs delta hd)
    (k l j : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) (hj : j ≤ d) :
    ((boxRoundedFactor s kb lb prec d hs delta hd).signed k l).coeff j =
      (boxSeed s kb lb prec k l j : ℚ) := by
  simp [boxRoundedFactor,box_prefix_coeff,rounded,boxRestrict,hk,hl,hj]

theorem box_factor_kept_coeff (s : List BoxAtom) (kb lb prec d : ℕ) (hs delta hd)
    (k l j : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) (hj : j ≤ d) :
    ((boxRoundedFactor s kb lb prec d hs delta hd).kept k l).coeff j =
      (boxMajorSeed s kb lb prec k l j : ℚ) := by
  simp [boxRoundedFactor,box_prefix_coeff,kept,boxRestrict,hk,hl,hj]

theorem box_factor_norms (s : List BoxAtom) (kb lb prec d : ℕ) (hs delta hd)
    (k l : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) :
    ((boxRoundedFactor s kb lb prec d hs delta hd).norm k l).eval 1 =
        ∑ j ∈ range (d+1), |(boxSeed s kb lb prec k l j : ℚ)| ∧
    ((boxRoundedFactor s kb lb prec d hs delta hd).upperNorm k l).eval 1 =
        (∑ j ∈ range (d+1), |(boxSeed s kb lb prec k l j : ℚ)|)+(d+1:ℕ)*delta k l := by
  simp [boxRoundedFactor,boxPrefix,rounded,boxRestrict,hk,hl,eval_finsetSum,
    sum_add_distrib,nsmul_eq_mul]

theorem box_factor_mass_nonneg (s : List BoxAtom) (kb lb prec d : ℕ) (hs delta hd)
    (k l : ℕ) : 0 ≤ ((boxRoundedFactor s kb lb prec d hs delta hd).major k l).eval 1 := by
  exact (abs_nonneg _).trans (box_majorant_bounds_coeff
    ((boxRoundedFactor s kb lb prec d hs delta hd).majorizes k l) 0)

theorem box_unit_rounding (s : List BoxAtom) (kb lb prec k l j : ℕ) (hk : k≤kb) (hl : l≤lb) :
    |(boxAtomsPoly s k l).coeff j * boxSeedScale kb lb prec k l - (boxSeed s kb lb prec k l j:ℚ)| ≤ 1 := by
  have h := box_seed_rounds_down s kb lb prec k l j hk hl
  apply abs_le.mpr
  constructor <;> linarith [h.1,h.2]

end
end RefinedBMV.AllNCubic.Interior

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private theorem cauchy_congr_of_le (k l : ℕ) {a b p q : BoxPolyPlane}
    (ha : ∀ i ≤ k, ∀ j ≤ l, a i j = p i j) (hb : ∀ i ≤ k, ∀ j ≤ l, b i j = q i j) :
    boxPolyCauchy a b k l = boxPolyCauchy p q k l := by
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  rw [ha i (by simpa using hi) j (by simpa using hj),hb _ (Nat.sub_le ..) _ (Nat.sub_le ..)]

private theorem triple_congr (k l : ℕ) {a b p q : BoxPolyPlane}
    (ha : ∀ i ≤ k, ∀ j ≤ l, a i j = p i j) (hb : ∀ i ≤ k, ∀ j ≤ l, b i j = q i j) :
    boxTriplePlane a b k l = boxTriplePlane p q k l := by
  apply cauchy_congr_of_le _ _ _ hb
  intro i hi j hj
  apply cauchy_congr_of_le <;> exact fun v hv w hw => ha v (hv.trans hi) w (hw.trans hj)

def BoxFactorIdentity {d : ℕ} (f : BoxRoundedFactor d) (p : BoxExpr) (kb lb prec : ℕ) :=
  ∀ i ≤ kb, ∀ j ≤ lb, f.full i j = C (boxSeedScale kb lb prec i j)*p.poly i j

theorem box_rounded_identity {s : List BoxAtom} {p : BoxExpr} (kb lb prec d : ℕ) (hs delta hd)
    (hb : ∀ i j, boxAtomsPoly s i j = p.poly i j) :
    BoxFactorIdentity (boxRoundedFactor s kb lb prec d hs delta hd) p kb lb prec := by
  intro i hi j hj
  rw [box_factor_full _ _ _ _ _ _ _ _ _ _ hi hj,hb]

theorem box_merged_scaled {kb lb k l prec d : ℕ} (g h p q : BoxRoundedFactor d)
    (hg : BoxFactorIdentity g boxGExpr kb lb prec) (hh : BoxFactorIdentity h boxHExpr kb lb prec)
    (hp : BoxFactorIdentity p boxPExpr kb lb prec) (hq : BoxFactorIdentity q boxQExpr kb lb prec)
    (hk : k ≤ kb) (hl : l ≤ lb) :
    boxTriplePlane g.full h.full k l - boxTriplePlane p.full q.full k l =
      C (((2:ℚ)^prec)^3*((kb:ℚ)/21)^k*((lb:ℚ)/4)^l)*boxExactPoly k l := by
  have eqn (f t : BoxRoundedFactor d) (a b : BoxExpr)
      (hf : BoxFactorIdentity f a kb lb prec) (ht : BoxFactorIdentity t b kb lb prec) :
      boxTriplePlane f.full t.full k l =
        boxScalePlane (((2:ℚ)^prec)^3) ((kb:ℚ)/21) ((lb:ℚ)/4) (boxTriplePlane a.poly b.poly) k l := by
    trans boxTriplePlane (boxScalePlane ((2:ℚ)^prec) ((kb:ℚ)/21) ((lb:ℚ)/4) a.poly)
      (boxScalePlane ((2:ℚ)^prec) ((kb:ℚ)/21) ((lb:ℚ)/4) b.poly) k l
    · exact triple_congr k l (fun i hi j hj => hf i (hi.trans hk) j (hj.trans hl))
        (fun i hi j hj => ht i (hi.trans hk) j (hj.trans hl))
    · exact box_scale_triple .. 
  rw [eqn _ _ _ _ hg hh,eqn _ _ _ _ hp hq]
  unfold boxScalePlane
  rw [←mul_sub]
  rfl

end
end RefinedBMV.AllNCubic.Interior

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

structure BoxNumbersMatch {d : ℕ} (f : BoxRoundedFactor d) (t : BoxInputNumbers) (K L : ℕ) : Prop where
  signed : BoxPlaneCoeffMatches f.signed t.signed K L d
  kept : BoxPlaneCoeffMatches f.kept t.kept K L d
  norm : BoxPlaneEvalMatches f.norm t.norm K L
  upperNorm : BoxPlaneEvalMatches f.upperNorm t.upperNorm K L
  mass : BoxPlaneMassBound f.major t.mass K L

theorem box_integer_trace_pos {d k l : ℕ} (g h p q : BoxRoundedFactor d) (a b c v : BoxInputNumbers)
    (hg : BoxNumbersMatch g a k l) (hh : BoxNumbersMatch h b k l)
    (hp : BoxNumbersMatch p c k l) (hq : BoxNumbersMatch q v k l)
    (r : BoxIntegerJet) (hs : ∀ j ≤ d, r.atDegree j = boxOutputJet a b c v k l j)
    (he : boxOutputError a b c v d k l ≤ r.err) (hcheck : r.signCheck d = true)
    (e : ℝ) (hr : InRange 22 e) :
    0 < evalRat (boxTriplePlane g.full h.full k l-boxTriplePlane p.full q.full k l) (22*e) := by
  let U : ℤ := boxScalarTriple a.mass b.mass k l+boxScalarTriple c.mass v.mass k l
  apply box_merged_margin g h p q k l r (U:ℚ) _ _ _ hcheck e hr
  · intro j hj
    rw [hs j hj,boxOutputJet,coeff_sub,Int.cast_sub,
      box_triple_coeff_matches hg.signed hh.signed k (le_refl _) l (le_refl _) j hj,
      box_triple_coeff_matches hp.signed hq.signed k (le_refl _) l (le_refl _) j hj]
  · rw [eval_add]
    exact_mod_cast add_le_add (box_triple_mass_bound hg.mass hh.mass k (le_refl _) l (le_refl _)).2
      (box_triple_mass_bound hp.mass hq.mass k (le_refl _) l (le_refl _)).2
  · have hlo (j : ℕ) (hj : j ∈ range (d+1)) :
        (boxTriplePlane g.kept h.kept k l+boxTriplePlane p.kept q.kept k l).coeff j =
        ((boxJetTriple a.kept b.kept k l j+boxJetTriple c.kept v.kept k l j:ℤ):ℚ) := by
      simp only [coeff_add,Int.cast_add]
      rw [box_triple_coeff_matches hg.kept hh.kept k (le_refl _) l (le_refl _) j (by simpa using hj),
        box_triple_coeff_matches hp.kept hq.kept k (le_refl _) l (le_refl _) j (by simpa using hj)]
    rw [sum_congr rfl hlo,
      box_triple_eval_matches hg.norm hh.norm k (le_refl _) l (le_refl _),
      box_triple_eval_matches hp.norm hq.norm k (le_refl _) l (le_refl _),
      box_triple_eval_matches hg.upperNorm hh.upperNorm k (le_refl _) l (le_refl _),
      box_triple_eval_matches hp.upperNorm hq.upperNorm k (le_refl _) l (le_refl _)]
    have E : (boxOutputError a b c v d k l:ℚ) ≤ (r.err:ℚ) := by exact_mod_cast he
    simp only [boxOutputError,Int.cast_sub,Int.cast_add,Int.cast_sum] at E
    dsimp [U]; push_cast; linarith only [E]

end
end RefinedBMV.AllNCubic.Interior

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

theorem box_realizes_input (s : List BoxAtom) (kb lb prec d : ℕ) (hs) (delta : BoxScalarTable) (hd)
    (K L : ℕ) (hk : K≤kb) (hl : L≤lb) :
    BoxNumbersMatch (boxRoundedFactor s kb lb prec d hs (fun k l => (delta k l : ℚ)) hd)
      (boxInputNumbers s kb lb prec d delta) K L where
  signed i hi l hj j h := box_factor_signed_coeff _ _ _ _ _ _ _ _ _ _ _ (hi.trans hk) (hj.trans hl) h
  kept i hi l hj j h := box_factor_kept_coeff _ _ _ _ _ _ _ _ _ _ _ (hi.trans hk) (hj.trans hl) h
  norm i hi l hj := by
    simpa [boxInputNumbers] using
      (box_factor_norms s kb lb prec d hs (fun k l => (delta k l:ℚ)) hd i l (hi.trans hk) (hj.trans hl)).1
  upperNorm i hi l hj := by
    simpa [boxInputNumbers] using
      (box_factor_norms s kb lb prec d hs (fun k l => (delta k l:ℚ)) hd i l (hi.trans hk) (hj.trans hl)).2
  mass i hi l hj := ⟨box_factor_mass_nonneg ..,
    box_factor_major_mass _ _ _ _ _ _ _ _ _ _ (hi.trans hk) (hj.trans hl)⟩

def boxQDelta (k l : ℕ) : ℤ := if k=0 ∧ 4≤l then 1 else 0

theorem box_q_rounding (kb lb prec k l j : ℕ) (hk : k≤kb) (hl : l≤lb) :
    |(boxAtomsPoly boxInputQ k l).coeff j * boxSeedScale kb lb prec k l -
        (boxSeed boxInputQ kb lb prec k l j:ℚ)| ≤ (boxQDelta k l:ℚ) := by
  by_cases h : k=0 ∧ 4≤l
  · simpa [boxQDelta,h] using box_unit_rounding boxInputQ kb lb prec k l j hk hl
  · have hq : k≠0 ∨ l≠j+4 := by omega
    have H := box_scaled_raw_ratio boxInputQ kb lb prec k l j hk hl
    rw [box_q_raw_support kb lb k l j hq] at H
    simp only [zero_mul,Int.cast_zero,zero_div] at H
    simp [boxQDelta,h,box_q_seed_support kb lb prec k l j hq,←H]

end
end RefinedBMV.AllNCubic.Interior

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial

private def unitCharge : BoxScalarTable := fun _ _ => 1

def boxTraceCheck (kb lb prec d k l : ℕ) (r : BoxIntegerJet) : Bool :=
  let g := boxInputNumbers boxInputG kb lb prec d unitCharge
  let h := boxInputNumbers boxInputH kb lb prec d unitCharge
  let p := boxInputNumbers boxInputP kb lb prec d unitCharge
  let q := boxInputNumbers boxInputQ kb lb prec d boxQDelta
  (List.range (d+1)).all (fun j => decide (r.atDegree j = boxOutputJet g h p q k l j)) &&
    decide (boxOutputError g h p q d k l ≤ r.err) && r.signCheck d

private theorem source_rates :
    (∀ a ∈ boxInputG, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) ∧
    (∀ a ∈ boxInputH, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) ∧
    (∀ a ∈ boxInputP, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) ∧
    (∀ a ∈ boxInputQ, 0 ≤ a.betaThirds ∧ 0 ≤ a.qThirds) := by
  set_option maxRecDepth 40000 in decide +kernel

theorem box_trace_check_nonneg {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (kb lb prec d k l : ℕ) (hk : k≤kb) (hl : l≤lb) (hkb : 0<kb) (hlb : 0<lb)
    (r : BoxIntegerJet) (hc : boxTraceCheck kb lb prec d k l r = true)
    (e : ℝ) (he : InRange 22 e) : 0 ≤ coeff univ term 20 4 k l e := by
  let D (s : List BoxAtom) (δ : BoxScalarTable) :=
    ∀ i ≤ kb, ∀ l ≤ lb, ∀ j ≤ d,
      |(boxAtomsPoly s i l).coeff j * boxSeedScale kb lb prec i l-(boxSeed s kb lb prec i l j:ℚ)| ≤ (δ i l:ℚ)
  have one (s : List BoxAtom) : D s unitCharge :=
    fun i hi l hl j _ => box_unit_rounding s kb lb prec i l j hi hl
  have qs : D boxInputQ boxQDelta := fun i hi l hl j _ => box_q_rounding kb lb prec i l j hi hl
  let g := boxRoundedFactor boxInputG kb lb prec d source_rates.1 _ (one boxInputG)
  let h := boxRoundedFactor boxInputH kb lb prec d source_rates.2.1 _ (one boxInputH)
  let p := boxRoundedFactor boxInputP kb lb prec d source_rates.2.2.1 _ (one boxInputP)
  let q := boxRoundedFactor boxInputQ kb lb prec d source_rates.2.2.2 _ qs
  simp only [boxTraceCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have hp := box_integer_trace_pos g h p q _ _ _ _
    (box_realizes_input _ _ _ _ _ _ unitCharge (one boxInputG) k l hk hl)
    (box_realizes_input _ _ _ _ _ _ unitCharge (one boxInputH) k l hk hl)
    (box_realizes_input _ _ _ _ _ _ unitCharge (one boxInputP) k l hk hl)
    (box_realizes_input _ _ _ _ _ _ boxQDelta qs k l hk hl)
    r (fun j hj => hc.1.1 j (List.mem_range.mpr (by omega))) hc.1.2 hc.2 e he
  rw [box_merged_scaled g h p q
    (box_rounded_identity kb lb prec d _ _ _ (fun i j => (box_input_polynomials i j).1))
    (box_rounded_identity kb lb prec d _ _ _ (fun i j => (box_input_polynomials i j).2.1))
    (box_rounded_identity kb lb prec d _ _ _ (fun i j => (box_input_polynomials i j).2.2.1))
    (box_rounded_identity kb lb prec d _ _ _ (fun i j => (box_input_polynomials i j).2.2.2)) hk hl] at hp
  exact (box_scaled_coeff_pos term hrep k l _ (by positivity) e he hp).le

end RefinedBMV.AllNCubic.Interior
