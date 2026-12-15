import Phase4AJetMatrixExpression
import Phase4AJetEnclosure
import Phase4AProjectionLayout
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
open Finset
noncomputable section

def weightValue (rev : Bool) (s : Segment) (x : ℝ) :=
  (s.ids.map fun i => let w := rawWord rev i; (rawCoefficient w:ℝ)*x^phase4aWordDigit w 6).sum

private theorem fold_sum_bound {α : Type} (xs : List α) (f : α→ℝ) (w : α→Nat)
    (bound : ∀ i∈xs,|f i|≤w i) : |(xs.map f).sum| ≤ ((xs.map w).sum:Nat) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (bound i (by simp)) (ih (fun j hj => bound j (by simp [hj]))))

theorem seg_bounds {s : Segment} {rev : Bool} {fixed n : Nat} {bases : Nat→Basis}
    (h : s.check rev fixed n bases=true) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    |weightValue rev s x|≤(s.mass:ℝ) := by
  obtain ⟨_,vals⟩ := Bool.and_eq_true_iff.mp h
  have eq := (of_decide_eq_true vals).2
  rw [←eq]
  apply fold_sum_bound
  intro i _
  let w := rawWord rev i
  have base : |(rawCoefficient w:ℝ)|=(rawMass w:ℝ) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    simp [rawCoefficient,rawMass,Int.natAbs_mul,Int.natAbs_pow]
  change |(rawCoefficient w:ℝ)*x^phase4aWordDigit w 6|≤_
  rw [abs_mul,base,abs_of_nonneg (pow_nonneg hx.1 _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hx.1 hx.2)

private theorem at_label (rev : Bool) (s : Nat) (b : Basis) (i : Nat)
    (h : segmentedShape rev s b i=true) :
    (atomAxis rev (rawWord rev i)).base s=(b.rate:ℝ)/3 ∧
    (atomAxis rev (rawWord rev i)).step=b.step ∧ (atomAxis rev (rawWord rev i)).degree=b.degree ∧
    phase4aWordDigit (rawWord rev i) 6 ≤ 14 := by
  obtain ⟨r,u,d,e⟩ := of_decide_eq_true h
  refine ⟨?_,u,d,e⟩
  let w := rawWord rev i
  change (s:ℝ)+(((fields rev w).1.1:Int):ℝ)/3=(b.rate:ℝ)/3
  have z : 3*(s:ℝ)+((fields rev w).1.1:ℝ)=b.rate := by exact_mod_cast r
  linarith

private theorem seg_physical {seg : Segment} {rev : Bool} {s n : Nat} {bases : Nat→Basis}
    (h : seg.check rev s n bases=true) (k peak : Nat) (e : ℝ) :
    weightValue rev seg (22*e)*(normal peak k*gapMoment k (bases seg.axis).degree
      (((bases seg.axis).rate:ℝ)/3) e (bases seg.axis).step) =
    normal peak k*22^14*(seg.ids.map (fun i => fixedValue rev s k e (rawWord rev i))).sum := by
  obtain ⟨pair,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,all⟩ := Bool.and_eq_true_iff.mp pair
  unfold weightValue
  rw [←List.sum_map_mul_right,←List.sum_map_mul_left]
  apply congrArg List.sum; apply List.map_congr_left
  intro i hi
  obtain ⟨base,u,d,ex⟩ := at_label rev s _ i (List.all_eq_true.mp all i hi)
  let w := rawWord rev i
  have pow : (22:ℝ)^(14-phase4aWordDigit w 6)*22^(phase4aWordDigit w 6)=22^14 := by
    rw [←pow_add,Nat.sub_add_cancel ex]
  simp only [fixedValue,Axis.moment,base,d,u,rawCoefficient,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_pow]
  linear_combination (phase4aWordCoefficient w:ℝ)*e^(phase4aWordDigit w 6)*
    (normal peak k*gapMoment k (bases seg.axis).degree (((bases seg.axis).rate:ℝ)/3) e (bases seg.axis).step)*pow

private theorem flat_sum {α β : Type} (xs : List α) (f : α→List β) (v : β→ℝ) :
    ((xs.flatMap f).map v).sum=(xs.map fun x => ((f x).map v).sum).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem physical_sum (rev : Bool) (shift n k peak : Nat) (g : Group) (target : Target)
    (bases : Nat→Basis) (valid : g.check target rev shift n bases=true) (e : ℝ) :
    (g.segments.map fun seg => weightValue rev seg (22*e)*(normal peak k*gapMoment k
      (bases seg.axis).degree (((bases seg.axis).rate:ℝ)/3) e (bases seg.axis).step)).sum =
      normal peak k*22^14*groupValue rev target shift k e := by
  obtain ⟨ids,segs⟩ := Bool.and_eq_true_iff.mp valid
  let v := fun i => fixedValue rev shift k e (rawWord rev i)
  have gr : groupValue rev target shift k e=(target.ids.map v).sum := (flat_sum target.blocks Block.ids v).symm
  rw [gr,←of_decide_eq_true ids,flat_sum,←List.sum_map_mul_left]
  apply congrArg List.sum; apply List.map_congr_left
  intro seg h
  exact seg_physical (List.all_eq_true.mp segs _ h) k peak e

theorem scaled_eq (k peak : Nat) (h : 0 < peak) : normal peak k*22^14=2*scale k peak := by
  unfold normal scale
  have z : (66:ℝ)^k=22^k*3^k := by rw [←mul_pow]; norm_num
  simp only [div_pow,mul_pow,z]
  field_simp [(Nat.cast_pos.mpr h : (0:ℝ) < peak).ne']

private theorem sum_mono {α : Type} (xs : List α) (f h : α→ℝ)
    (w : ∀i∈xs, f i ≤ h i) : (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact add_le_add (w i (by simp)) (ih (fun j hj => w j (by simp [hj])))

theorem controlled_sum (rev : Bool) (shift n k peak : Nat) (g : Group) (target : Target)
    (bases : Nat→Basis) (jets : Nat→Jet) (valid : g.check target rev shift n bases=true)
    (vb : ∀ i < n,(bases i).valid=true) (vj : ∀ i < n,(jets i).check (bases i) k peak=true)
    (e : ℝ) (he : InRange 22 e) :
    (g.segments.map (fun s => weightValue rev s (22*e)*(jets s.axis).approx (22*e))).sum-
      (matrixError g.segments jets:ℝ) ≤ normal peak k*22^14*groupValue rev target shift k e := by
  have hx : 0 ≤ 22*e ∧ 22*e ≤ 1 := ⟨by have := he.1; positivity, by have := he.2; linarith⟩
  obtain ⟨_,segments⟩ := Bool.and_eq_true_iff.mp valid
  rw [←physical_sum rev shift n k peak g target bases valid e]
  let actual (s : Segment) := normal peak k*gapMoment k (bases s.axis).degree (((bases s.axis).rate:ℝ)/3) e (bases s.axis).step
  let approximated (s : Segment) := (jets s.axis).approx (22*e)
  let err (s : Segment) : ℝ := s.mass*(jets s.axis).error
  let w (s : Segment) := weightValue rev s (22*e)
  have point (s : Segment) (hs : s∈g.segments) : w s*approximated s-err s ≤ w s*actual s := by
    have ok := List.all_eq_true.mp segments _ hs
    have idx := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have a := axis_encloses (bases s.axis) (jets s.axis) k peak (vb _ idx) (vj _ idx) (22*e) hx
    rw [show 22*e/22=e by ring] at a
    have d : |w s*(actual s-approximated s)|≤err s := by
      rw [abs_mul]
      exact mul_le_mul (seg_bounds ok _ hx) a (abs_nonneg _) (Nat.cast_nonneg _)
    have := (abs_le.mp d).1
    linarith only [this]
  have joined := sum_mono g.segments _ _ point
  have sub (xs : List Segment) : (xs.map (fun s => w s*approximated s-err s)).sum =
      (xs.map (fun s => w s*approximated s)).sum-(matrixError xs jets:ℝ) := by
    induction xs with
    | nil => simp [matrixError]
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,matrixError,Nat.cast_add,Nat.cast_mul,err]
      ring
  rw [sub] at joined
  exact joined

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
