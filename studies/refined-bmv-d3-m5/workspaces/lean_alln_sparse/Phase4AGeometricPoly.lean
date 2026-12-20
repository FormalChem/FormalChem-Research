import Phase4ARateTransform
import Phase4ARunSound
import Phase4AMassSound
import Phase4APackedSound
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open MvPolynomial Phase4AKronecker Finset
noncomputable section
abbrev Geom := MvPolynomial (Fin 2) ℤ

def monomialAt (b q : Nat) (c : ℤ) : Geom := C c * X 0^b * X 1^q
def geomWord (w : Nat) : Geom :=
  let d := phase4aWordDigit w
  monomialAt (d 2) (d 3) (phase4aWordCoefficient w) * (1-X 0)^(d 4) * (1-X 1)^(d 5)

def fromWords (ws : List Nat) (h : Nat) : Geom :=
  (ws.map fun w => if degreeAtInfinity w = h then geomWord w else 0).sum

def fromRates (cs : List Cell) (h : Nat) : Geom :=
  (cs.map fun c => monomialAt (c.beta.offset.natAbs/3) (c.gap.offset.natAbs/3) (c.coefficients[h]?.getD 0)).sum

def geometricPack : Geom →+* ℤ := eval ![geometricBase,geometricBase^35]

private theorem monomialAt_pack (u v : Nat) (c : ℤ) :
    geometricPack (monomialAt u v c) = Phase4A.shift c (80*(u+35*v)) := by
  simp only [geometricPack,monomialAt,map_mul,map_pow,eval_C,eval_X,phase4a_shift_eq]
  change c*geometricBase^u*(geometricBase^35)^v = c*2^(80*(u+35*v))
  rw [← pow_mul,mul_assoc,← pow_add]
  exact congrArg (c*·) (pow_mul (2:ℤ) 80 (u+35*v)).symm

theorem pack_from_words (s n h : Nat) : geometricPack (fromWords (phase4aSpanWords s n) h) =
    transformedSource s n h := by
  unfold fromWords transformedSource
  rw [map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  by_cases hw : degreeAtInfinity w=h
  · simp only [hw,ite_true,Function.comp_apply,geomWord,map_mul,map_pow,map_sub,map_one,
      monomialAt_pack,transformAt,phase4a_shift_eq]
    have X0 : geometricPack (X 0) = geometricBase := by simp [geometricPack]
    have X1 : geometricPack (X 1) = geometricBase^35 := by simp [geometricPack]
    rw [X0,X1]
    ac_rfl
  · simp [hw]

theorem pack_from_rates (cs : List Cell) (h : Nat) : geometricPack (fromRates cs h) =
    transformedTarget cs h := by
  simp [fromRates,transformedTarget,map_list_sum,List.map_map,Function.comp_def,monomialAt_pack]

theorem mono_eq (u v : Nat) (c : ℤ) :
    monomialAt u v c = monomial (Finsupp.single 0 u+Finsupp.single 1 v) c := by
  simp only [monomialAt,C_apply,X_pow_eq_monomial,monomial_mul_monomial,zero_add,mul_one]

theorem mass_geom_word (w : Nat) :
    mass (geomWord w) ≤ |phase4aWordCoefficient w| * (2:ℤ)^(phase4aWordDigit w 4 + phase4aWordDigit w 5) := by
  have oneGap (i : Fin 2) : mass (1-X i : Geom) ≤ 2 := by
    have h := mass_add_le (1:Geom) (-X i)
    simpa [sub_eq_add_neg,mass,X,support_monomial] using h
  have power (p : Geom) (k : Nat) : mass (p^k) ≤ (mass p)^k := by
    induction k with
    | zero => simp [mass]
    | succ k ih => rw [pow_succ,pow_succ]; exact (mass_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg _))
  have raised (i : Fin 2) (k : Nat) : mass ((1-X i : Geom)^k) ≤ (2:ℤ)^k :=
    (power _ _).trans (pow_le_pow_left₀ (mass_nonneg _) (oneGap i) _)
  unfold geomWord
  apply (mass_mul_le ..).trans
  rw [pow_add,← mul_assoc]
  apply mul_le_mul _ (raised ..) (mass_nonneg _) (by positivity)
  apply (mass_mul_le ..).trans
  rw [mono_eq,mass_monomial]
  exact mul_le_mul_of_nonneg_left (raised ..) (abs_nonneg _)

theorem degree_word (w : Nat) : (geomWord w).degreeOf 0 ≤
    phase4aWordDigit w 2 + phase4aWordDigit w 4 := by
  let d := phase4aWordDigit w
  have md : (monomialAt (d 2) (d 3) (phase4aWordCoefficient w)).degreeOf 0 ≤ d 2 := by
    rw [mono_eq]
    by_cases h : phase4aWordCoefficient w = 0
    · simp [h]
    · rw [degreeOf_monomial_eq _ _ h]; simp
  have gb := degreeOf_sub_le (0 : Fin 2) (1:Geom) (X 0)
  have gq := degreeOf_sub_le (0 : Fin 2) (1:Geom) (X 1)
  simp [degreeOf_X] at gb gq
  have hb := degreeOf_pow_le (0:Fin 2) ((1:Geom)-X 0) (d 4)
  have hq := degreeOf_pow_le (0:Fin 2) ((1:Geom)-X 1) (d 5)
  have gb' : ((1:Geom)-X 0).degreeOf 0 ≤ 1 := gb
  have gq' : ((1:Geom)-X 1).degreeOf 0 = 0 := by omega
  rw [gq',Nat.mul_zero] at hq
  have hbp : ((1-X 0:Geom)^(d 4)).degreeOf 0 ≤ d 4 :=
    hb.trans (by simpa using Nat.mul_le_mul_left (d 4) gb')
  exact (degreeOf_mul_le ..).trans (by
    have hh := degreeOf_mul_le (0:Fin 2) (monomialAt (d 2) (d 3) (phase4aWordCoefficient w)) ((1-X 0)^d 4)
    change (monomialAt (d 2) (d 3) (phase4aWordCoefficient w)*(1-X 0:Geom)^d 4).degreeOf 0+
      ((1-X 1:Geom)^d 5).degreeOf 0 ≤ d 2+d 4
    omega)

theorem equal_of_geometric_pack (p q : Geom) (d : (p-q).degreeOf 0 < 35)
    (bound : ∀ t ∈ (p-q).support, |(p-q).coeff t| < geometricBase)
    (check : geometricPack p = geometricPack q) : p=q := by
  classical
  let f := p-q
  have zero : geometricPack f = 0 := by simp [f,map_sub,check]
  have hpack : ∑ t ∈ f.support, f.coeff t * geometricBase^(t 0+35*t 1) = 0 := by
    simpa [geometricPack,MvPolynomial.eval_eq',Fin.prod_univ_succ,←pow_mul,←pow_add] using zero
  have inj : Set.InjOn (fun t : Fin 2 →₀ Nat => t 0+35*t 1) (f.support : Set _) := by
    intro a ha b hb eq
    have ha' := (monomial_le_degreeOf (0:Fin 2) ha).trans_lt d
    have hb' := (monomial_le_degreeOf (0:Fin 2) hb).trans_lt d
    apply Finsupp.ext
    intro j; fin_cases j <;> dsimp at eq ⊢ <;> omega
  have hz := phase4a_packing_unique f.support (fun t => t 0+35*t 1) f.coeff (fun _ => 0)
    (B := geometricBase) (by decide +kernel) inj (by intro i hi; simpa only [sub_zero] using bound i hi) (by simpa using hpack)
  apply sub_eq_zero.mp
  change f=0
  ext t
  by_cases ht : t ∈ f.support
  · simpa using hz t ht
  · simpa using (notMem_support_iff.mp ht)

end
end RefinedBMV.AllNCubic.Interior.LowOrders
