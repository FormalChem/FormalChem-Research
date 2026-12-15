import NewtonProjection
import ResidualPieces
import CollectTerms

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 1600000

def part (i j a b c d : ℕ) (p : Powers) : List Entry :=
  if i = a ∧ j = b then [⟨p,.times c (.pow .X d)⟩] else []

theorem part_val (f : Format) (M s v w : ℝ) (i j a b c d : ℕ) (p : Powers) :
    value f M s v w (part i j a b c d p) =
      delta a b (c*M^d*p.eval s v w) i j := by
  unfold part delta
  split <;> simp [value, Entry.value, Form.val]

def move (i j : ℕ) (q : Donor) :=
  part i j (q.k-1) q.leftY q.a q.ld q.left ++
  part i j (q.k+1) q.rightY q.b q.rd q.right ++
  (part i j q.k q.l q.c q.d q.center).map Entry.neg

theorem moves_val (f : Format) (M s v w : ℝ) (i j : ℕ) (qs : List Donor) :
    value f M s v w (qs.flatMap (move i j)) =
      (qs.map (fun q => q.charge M s v w i j)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, value_append, ih, move, value_append, value_append, value_neg,
      part_val, part_val, part_val, List.map_cons, List.sum_cons, Donor.charge, sub_eq_add_neg]

def rescaled (stage : ℕ) (e : Powers) (a : Entry) : Entry :=
  let k := e.s*a.powers.s + e.v*a.powers.v + e.w*a.powers.w
  ⟨a.powers, a.coeff * (degreeForm stage)^k⟩

theorem rescaled_val (f : Format) (M s v w : ℝ) (stage : ℕ) (e : Powers) (l : List Entry) :
    value f M s v w (l.map (rescaled stage e)) =
      value f M (order stage M ^ e.s * s) (order stage M ^ e.v * v)
        (order stage M ^ e.w * w) l := by
  have vm (a b : Form) : (a*b).val f ⟨M,0⟩ = a.val f ⟨M,0⟩ * b.val f ⟨M,0⟩ := rfl
  have vp (a : Form) (k : ℕ) : (a^k).val f ⟨M,0⟩ = a.val f ⟨M,0⟩ ^ k := rfl
  unfold value
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Entry.value, Function.comp_apply, rescaled, Powers.eval, vm, vp, degreeForm_val,
    pow_add, pow_mul, mul_pow]
  ring

def scaleAt (stage : ℕ) (q : Chart) (k : BoundaryIndex) (i j : ℕ) : Powers :=
  if stage = 51 then rescale q k i j else ⟨0,0,0⟩

def remainder (stage : ℕ) (q : Chart) (k : BoundaryIndex) (i j : ℕ) :=
  let r := selectRecord (tables q k) stage
  let charges := r.moves.flatMap (move i j)
  (collect 20 (projection q k stage i j) ++ charges.map Entry.neg).map (rescaled stage (scaleAt stage q k i j))

theorem remainder_val (f : Format) (M s v w : ℝ) (stage : ℕ) (q : Chart) (k : BoundaryIndex)
    (i j : ℕ) :
    let r := selectRecord (tables q k) stage
    let n := order stage M
    let e := scaleAt stage q k i j
    let a := n^e.s*s
    let b := n^e.v*v
    let c := n^e.w*w
    value f M s v w (remainder stage q k i j) =
      residual (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
        (atomList (source q k n a b c)) r.moves M a b c i j := by
  dsimp only [remainder]
  rw [rescaled_val, value_append, value_neg, collect_val, projection_val, moves_val, residual, sub_eq_add_neg]

/-- All quantifiers in the remaining check range over finite sets of indices
or finite witness data. In particular the witness is independent of M. -/
def Certified (stage : ℕ) : Prop :=
  ∀ q k, let r := selectRecord (tables q k) stage
    ∀ i < r.xs.length, ∀ j < r.ys.length,
      ∃ c : Certificate, c.check (remainder stage q k i j) = true

theorem stage_of_certified {stage : ℕ} (hj : stage ∈ stages) (h : Certified stage)
    {M : ℝ} (hM : 0 ≤ M) : Stage stage (order stage M) M := by
  intro q k
  refine ⟨fun s v w _ _ _ => covered hj q k M s v w, ?_⟩
  intro i hi j hj' e s v w hs hv hw
  rw [List.length_map] at hi hj'
  obtain ⟨c,hc⟩ := h q k i hi j hj'
  have he := c.nonneg _ hc hM hs hv hw
  rw [remainder_val] at he
  exact he

theorem finite_of_certified (h : ∀ j : ℕ, 26 ≤ j → j ≤ 49 → ¬ 5 ∣ j → Certified j) :
    ∀ j : ℕ, 26 ≤ j → j ≤ 49 → ¬ 5 ∣ j → Stage j j 0 := by
  intro j lo hi nd
  simpa only [order, ite_eq_right (show j ≠ 51 by omega)] using
    stage_of_certified (finite_mem lo hi nd) (h j lo hi nd) (M:=0) le_rfl

theorem tail_of_certified (h : Certified 51) :
    ∀ M : ℝ, 0 ≤ M → Stage 51 (51 + M) M :=
  fun _ hM => stage_of_certified (by decide) h hM

#print axioms remainder_val
#print axioms stage_of_certified

end RefinedBMV.Phase7H.Newton.Code
