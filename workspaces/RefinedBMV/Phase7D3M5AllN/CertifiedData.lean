import RateData
import SourceReduction
import Prefix
import Multiples
import Rates113_0
import Rates122_0
import Rates131_0
import Rates212_0
import Rates221_0
import Rates311_0
import Rates113_1
import Rates122_1
import Rates131_1
import Rates212_1
import Rates221_1
import Rates311_1
import Rates113_102
import Rates122_102
import Rates131_102
import Rates212_102
import Rates221_102
import Rates311_102
import Rates113_120
import Rates122_120
import Rates131_120
import Rates212_120
import Rates221_120
import Rates311_120
import Rates113_201
import Rates122_201
import Rates131_201
import Rates212_201
import Rates221_201
import Rates311_201
import Rates113_210
import Rates122_210
import Rates131_210
import Rates212_210
import Rates221_210
import Rates311_210
import Rates113_021
import Rates122_021
import Rates131_021
import Rates212_021
import Rates221_021
import Rates311_021

namespace RefinedBMV.Phase7H.Newton

def tables : Chart → BoundaryIndex → List Record
  | .first, .r113 => rates113_0
  | .first, .r122 => rates122_0
  | .first, .r131 => rates131_0
  | .first, .r212 => rates212_0
  | .first, .r221 => rates221_0
  | .first, .r311 => rates311_0
  | .second, .r113 => rates113_1
  | .second, .r122 => rates122_1
  | .second, .r131 => rates131_1
  | .second, .r212 => rates212_1
  | .second, .r221 => rates221_1
  | .second, .r311 => rates311_1
  | .c102, .r113 => rates113_102
  | .c102, .r122 => rates122_102
  | .c102, .r131 => rates131_102
  | .c102, .r212 => rates212_102
  | .c102, .r221 => rates221_102
  | .c102, .r311 => rates311_102
  | .c120, .r113 => rates113_120
  | .c120, .r122 => rates122_120
  | .c120, .r131 => rates131_120
  | .c120, .r212 => rates212_120
  | .c120, .r221 => rates221_120
  | .c120, .r311 => rates311_120
  | .c201, .r113 => rates113_201
  | .c201, .r122 => rates122_201
  | .c201, .r131 => rates131_201
  | .c201, .r212 => rates212_201
  | .c201, .r221 => rates221_201
  | .c201, .r311 => rates311_201
  | .c210, .r113 => rates113_210
  | .c210, .r122 => rates122_210
  | .c210, .r131 => rates131_210
  | .c210, .r212 => rates212_210
  | .c210, .r221 => rates221_210
  | .c210, .r311 => rates311_210
  | .c021, .r113 => rates113_021
  | .c021, .r122 => rates122_021
  | .c021, .r131 => rates131_021
  | .c021, .r212 => rates212_021
  | .c021, .r221 => rates221_021
  | .c021, .r311 => rates311_021

theorem valid_tables (q : Chart) (k : BoundaryIndex) : checkRecords (tables q k) = true := by
  cases q <;> cases k
  · exact valid113_0
  · exact valid122_0
  · exact valid131_0
  · exact valid212_0
  · exact valid221_0
  · exact valid311_0
  · exact valid113_1
  · exact valid122_1
  · exact valid131_1
  · exact valid212_1
  · exact valid221_1
  · exact valid311_1
  · exact valid113_102
  · exact valid122_102
  · exact valid131_102
  · exact valid212_102
  · exact valid221_102
  · exact valid311_102
  · exact valid113_120
  · exact valid122_120
  · exact valid131_120
  · exact valid212_120
  · exact valid221_120
  · exact valid311_120
  · exact valid113_201
  · exact valid122_201
  · exact valid131_201
  · exact valid212_201
  · exact valid221_201
  · exact valid311_201
  · exact valid113_210
  · exact valid122_210
  · exact valid131_210
  · exact valid212_210
  · exact valid221_210
  · exact valid311_210
  · exact valid113_021
  · exact valid122_021
  · exact valid131_021
  · exact valid212_021
  · exact valid221_021
  · exact valid311_021

def rescale : Chart → BoundaryIndex → ℕ → ℕ → Powers
  | .c102, .r113, 82, 6 => ⟨1,1,0⟩
  | .c102, .r113, 82, 7 => ⟨1,1,0⟩
  | .c102, .r122, 82, 6 => ⟨1,1,0⟩
  | .c102, .r122, 82, 7 => ⟨1,1,0⟩
  | .c102, .r131, 82, 6 => ⟨1,1,0⟩
  | .c102, .r212, 67, 6 => ⟨1,1,0⟩
  | .c102, .r212, 67, 7 => ⟨1,1,0⟩
  | .c102, .r221, 67, 6 => ⟨1,1,0⟩
  | .c102, .r311, 52, 6 => ⟨1,1,0⟩
  | .c102, .r311, 52, 7 => ⟨1,1,0⟩
  | .c120, .r113, 82, 6 => ⟨1,0,0⟩
  | .c120, .r113, 82, 7 => ⟨1,0,0⟩
  | .c120, .r113, 82, 8 => ⟨1,0,0⟩
  | .c120, .r122, 82, 6 => ⟨1,0,0⟩
  | .c120, .r122, 82, 7 => ⟨1,0,0⟩
  | .c120, .r131, 82, 6 => ⟨1,0,0⟩
  | .c120, .r212, 67, 6 => ⟨1,0,0⟩
  | .c120, .r212, 67, 7 => ⟨1,0,0⟩
  | .c120, .r212, 67, 8 => ⟨1,0,0⟩
  | .c120, .r221, 67, 6 => ⟨1,0,0⟩
  | .c120, .r311, 52, 6 => ⟨1,0,0⟩
  | .c120, .r311, 52, 7 => ⟨1,0,0⟩
  | .c120, .r311, 52, 8 => ⟨1,0,0⟩

  | _, _, _, _ => ⟨0,0,0⟩

noncomputable section

def Record.Obligations (r : Record) (q : Chart) (k : BoundaryIndex) (stage : ℕ) (n M : ℝ) : Prop :=
  let xs := r.xs.map (rateValue M)
  let ys := r.ys.map (rateValue M)
  let terms := fun s v w => atomList (source q k n s v w)
  (∀ s v w, 0 ≤ s → 0 ≤ v → 0 ≤ w → Covered xs ys (terms s v w)) ∧
  ∀ i < xs.length, ∀ j < ys.length,
    let e := if stage = 51 then rescale q k i j else ⟨0,0,0⟩
    On (fun s v w =>
      let a := n^e.s*s
      let b := n^e.v*v
      let c := n^e.w*w
      0 ≤ residual xs ys (terms a b c) r.moves M a b c i j)

def Stage (stage : ℕ) (n M : ℝ) : Prop :=
  ∀ q k, (selectRecord (tables q k) stage).Obligations q k stage n M

theorem rows_of_stage {stage : ℕ} {n M : ℝ} (hn : 0 < n) (hs : 1 ≤ stage)
    (hi : stage ≤ 51) (h : Stage stage n M) : AllRows n M := by
  intro q k
  let r := selectRecord (tables q k) stage
  have hr : r.check stage = true := checkRecords_sound _ (valid_tables q k) hs hi
  refine ⟨_,_,r.moves, Record.valid hr M, ?_⟩
  intro s v w hs' hv hw
  obtain ⟨h1,h2⟩ := h q k
  refine ⟨h1 _ _ _ hs' hv hw, ?_⟩
  intro i hi j hj
  let e : Powers := if stage = 51 then rescale q k i j else ⟨0,0,0⟩
  have hp (m : ℕ) : (n^m) ≠ 0 := (pow_pos hn m).ne'
  have ht := h2 i hi j hj (s/n^e.s) (v/n^e.v) (w/n^e.w)
    (by positivity) (by positivity) (by positivity)
  dsimp only at ht
  rw [mul_div_cancel₀ _ (hp e.s), mul_div_cancel₀ _ (hp e.v), mul_div_cancel₀ _ (hp e.w)] at ht
  exact ht

theorem claims_of_stages
    (finite : ∀ j : ℕ, 26 ≤ j → j ≤ 49 → ¬ 5 ∣ j → Stage j j 0)
    (tail : ∀ M : ℝ, 0 ≤ M → Stage 51 (51+M) M) : QuinticClaims := by
  apply claims_of_strictRows
  intro n hn
  by_cases h : n ≤ 25
  · exact strictRows_prefix n hn h
  by_cases hi : n ≤ 50
  · by_cases hdiv : 5 ∣ n
    · obtain ⟨m,rfl⟩ := hdiv
      exact strictRows_five (by omega) (fiveRows_large (by omega) (by omega))
    apply strictRows_of_cleared _ hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have h49 : n ≤ 49 := by
      have hne : n ≠ 50 := by rintro rfl; exact hdiv (by decide)
      omega
    exact cleared_of_rows le_rfl (rows_of_stage hp hn (by omega) (finite n (by omega) h49 hdiv))
  · apply strictRows_of_cleared _ hn
    have hp : (51:ℝ) ≤ n := by exact_mod_cast (show 51 ≤ n by omega)
    have hM := sub_nonneg.mpr hp
    have he := cleared_of_rows hM (rows_of_stage (by positivity : 0 < (51:ℝ) + (n - 51))
      (by decide : 1 ≤ 51) le_rfl (tail _ hM))
    rwa [show (51:ℝ) + (n - 51) = n by ring] at he

#print axioms valid_tables
#print axioms claims_of_stages

end
end RefinedBMV.Phase7H.Newton
