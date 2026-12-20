import Phase4ASourceBounds
import Phase4ASourceSlices
import Phase4APhysicalPoly
import Phase4AValueSound
import Phase4AWordSound

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial Phase4ASource Finset
noncomputable section

structure SpanInfo where
  start : Nat
  count : Nat
  m : Nat
  r : Nat
  cost : Nat

def SpanInfo.key (b : SpanInfo) : Key := (b.m,b.r)
def SpanInfo.group (b : SpanInfo) : Group := (b.m,b.r,span b.start b.count)

structure SpanInfo.Verified (b : SpanInfo) : Prop where
  shape : Phase4ASpanRecord b.start b.count b.m b.r b.cost
  reserve : (3530824909056:ℤ)+b.cost < packingBase
  identity : _root_.Phase4A.sourceSlice _root_.Phase4A.z2a _root_.Phase4A.b3
    _root_.Phase4A.pTiny _root_.Phase4A.gap4 b.m b.r = (phase4aRun b.start b.count).packed

theorem SpanInfo.coeff_eq (b : SpanInfo) (ok : b.Verified) :
    sourceSquare.coeff b.key = span b.start b.count := by
  apply span_of_checked_integer
  · intro i
    exact (degreeOf_sub_le ..).trans_lt
      (max_lt (source_slice_degree b.key i) (span_degree ok.shape i))
  · intro d _
    calc
      _ ≤ |(sourceSquare.coeff b.key).coeff d|+|(span b.start b.count).coeff d| := by
        change |(sourceSquare.coeff b.key).coeff d - (span b.start b.count).coeff d| ≤ _
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le ((sourceSquare.coeff b.key).coeff d) (-(span b.start b.count).coeff d)
      _ ≤ mass (sourceSquare.coeff b.key)+mass (span b.start b.count) :=
        add_le_add (coeff_le_mass _ _) (coeff_le_mass _ _)
      _ ≤ 3530824909056+(b.cost:ℤ) := add_le_add (source_slice_mass _) (span_mass ok.shape)
      _ < _ := ok.reserve
  · exact (packed_source_coeff ..).trans ok.identity

theorem source_zero_of_pack (m r : Nat) (h : _root_.Phase4A.sourceSlice _root_.Phase4A.z2a
    _root_.Phase4A.b3 _root_.Phase4A.pTiny _root_.Phase4A.gap4 m r = 0) :
    sourceSquare.coeff (m,r) = 0 := by
  apply eval_injective_on_box _ packingBase (by decide +kernel) (source_slice_degree (m,r))
  · intro d _
    exact ((coeff_le_mass _ d).trans (source_slice_mass _)).trans_lt (by decide +kernel)
  · exact (packed_source_coeff m r).trans h

theorem source_outside (m r : Nat) (h : 18 < m ∨ 9 < r) : sourceSquare.coeff (m,r) = 0 := by
  let p := squarePresentation
  rw [← p.poly]
  apply no_row
  intro ht
  obtain ⟨g,hg,hkey⟩ := List.mem_map.mp ht
  obtain ⟨hm,hr,_⟩ := p.bounds g hg
  have meq : g.1=m := congrArg Prod.fst hkey
  have req : g.2.1=r := congrArg Prod.snd hkey
  change g.1 ≤ 18 at hm
  change g.2.1 ≤ 9 at hr
  omega

private theorem extract_spans (xs : List SpanInfo) (valid : ∀ b ∈ xs, b.Verified) :
    extract sourceSquare (xs.map SpanInfo.key) = xs.map SpanInfo.group := by
  simp only [extract,List.map_map]
  apply List.map_congr_left
  intro b hb
  change (b.m,b.r,sourceSquare.coeff b.key) = (b.m,b.r,span b.start b.count)
  rw [b.coeff_eq (valid b hb)]

theorem assemble_spans (xs : List SpanInfo) (nd : (xs.map SpanInfo.key).Nodup)
    (valid : ∀ b ∈ xs, b.Verified)
    (other : ∀ m r : Nat, m ≤ 18 → r ≤ 9 → (m,r) ∉ xs.map SpanInfo.key →
      _root_.Phase4A.sourceSlice _root_.Phase4A.z2a _root_.Phase4A.b3 _root_.Phase4A.pTiny
        _root_.Phase4A.gap4 m r = 0) :
    layers (xs.map SpanInfo.group) = sourceSquare := by
  rw [← extract_spans xs valid]
  ext1
  apply Finsupp.ext
  rintro ⟨m,r⟩
  rw [extract_at _ _ nd]
  split
  · rfl
  · rename_i miss
    symm
    by_cases hm : m ≤ 18
    · by_cases hr : r ≤ 9
      · exact source_zero_of_pack _ _ (other _ _ hm hr miss)
      · exact source_outside m r (Or.inr (by omega))
    · exact source_outside m r (Or.inl (by omega))

def rangeValue (e β q : ℝ) (s n : Nat) :=
  ((phase4aSpanWords s n).map fun w => (phase4aDecode w).value e β q).sum

private theorem inner_at (e β q : ℝ) (w : Nat) :
    eval₂Hom (Int.castRingHom ℝ) (coords e β q) (inner w) *
      root β^(phase4aWordDigit w 0)*root q^(phase4aWordDigit w 1) = (phase4aDecode w).value e β q := by
  rw [phase4a_value_of_word]
  simp only [inner,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom]
  change (phase4aWordCoefficient w:ℝ)*e^phase4aWordDigit w 6*gapL e q^phase4aWordDigit w 5*
    gapL e β^phase4aWordDigit w 4*step e q^phase4aWordDigit w 3*step e β^phase4aWordDigit w 2*
    root β^phase4aWordDigit w 0*root q^phase4aWordDigit w 1 = _
  unfold atChart phase4aWordValue
  change _ = (phase4aWordCoefficient w:ℝ)*e^phase4aWordDigit w 6*gapL e q^phase4aWordDigit w 5*
    gapL e β^phase4aWordDigit w 4*step e q^phase4aWordDigit w 3*step e β^phase4aWordDigit w 2*
    root q^phase4aWordDigit w 1*root β^phase4aWordDigit w 0
  ring

theorem physical_span (e β q : ℝ) (b : SpanInfo) (h : b.Verified) :
    physical e β q (layer b.group) = rangeValue e β q b.start b.count := by
  change physical e β q (layer (b.m,b.r,span b.start b.count)) = _
  rw [physical_layer,span_eq]
  change (eval₂Hom (Int.castRingHom ℝ) (coords e β q) _)*_ = _
  rw [map_list_sum]
  unfold rangeValue
  have hall := h.shape.exponents
  generalize phase4aSpanWords b.start b.count = ws at hall ⊢
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp hall
    obtain ⟨hm,hr,_⟩ := of_decide_eq_true hw
    simp only [List.map_cons,List.sum_cons,add_mul,ih ht]
    congr 1
    simpa only [hm,hr,mul_assoc] using inner_at e β q w

theorem rangeValue_add (e β q : ℝ) (s n m : Nat) :
    rangeValue e β q s (n+m) = rangeValue e β q s n + rangeValue e β q (s+n) m := by
  simp [rangeValue,phase4aSpanWords,← List.range'_append_1]

theorem rangeValue_total (words : Phase4ACheckedWords) (e β q : ℝ) :
    rangeValue e β q 0 149732 = ∑ i, (phase4aTerm i).value e β q := by
  let f (i : Nat) := (phase4aDecode (phase4aOrigWord i)).value e β q
  have finite (k : Nat) : ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
    rw [← List.sum_toFinset _ (List.nodup_range (n := k)),List.toFinset_range]
    exact (Fin.sum_univ_eq_sum_range f k).symm
  simp only [phase4a_term_word words,rangeValue,phase4aSpanWords,← List.range_eq_range',
    List.map_map,Function.comp_def]
  exact finite 149732

def consecutive : Nat → List SpanInfo → Bool
  | _, [] => true
  | s, b::bs => b.start == s && consecutive (s+b.count) bs

theorem physical_consecutive (xs : List SpanInfo) (s : Nat) (e β q : ℝ)
    (order : consecutive s xs = true) (verified : ∀ b ∈ xs, b.Verified) :
    physical e β q (layers (xs.map SpanInfo.group)) =
      rangeValue e β q s ((xs.map SpanInfo.count).sum) := by
  induction xs generalizing s with
  | nil => simp [layers,rangeValue,phase4aSpanWords]
  | cons b xs ih =>
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp order
    have hb : b.start=s := eq_of_beq eq
    change physical e β q (layer b.group+layers (xs.map SpanInfo.group)) =
      rangeValue e β q s (b.count+(xs.map SpanInfo.count).sum)
    rw [map_add,physical_span _ _ _ b (verified b (by simp)),hb,
      ih (s+b.count) rest (fun a ha => verified a (by simp [ha])),rangeValue_add]

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
