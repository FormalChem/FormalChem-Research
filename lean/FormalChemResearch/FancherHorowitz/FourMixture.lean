module

public import FormalChemResearch.FancherHorowitz.FourChart
import all Mathlib.Data.List.Sort

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
def sortedPolynomial {ι : Type} (base : ℕ) (key : ι → ℕ) (xs : List (List ι)) :=
  let code := fun l : List ι => l.foldl (fun n i => n * base + key i) 0
  (xs.map fun l => l.insertionSort (fun i j => key i ≤ key j)).insertionSort
    (fun m n => code m ≤ code n)

noncomputable section
def evalMonomial {ι : Type} (x : ι → ℝ) := fun l : List ι => List.prod (l.map x)
def evalPolynomial {ι : Type} (x : ι → ℝ) :=
  fun p : List (List ι) => List.sum (p.map (evalMonomial x))

private theorem eval_sortedPolynomial {ι : Type} (x : ι → ℝ)
    (base : ℕ) (key : ι → ℕ) (terms : List (List ι)) :
    evalPolynomial x (sortedPolynomial base key terms) = evalPolynomial x terms := by
  unfold evalPolynomial sortedPolynomial
  dsimp only
  rw [((List.perm_insertionSort _ _).map (evalMonomial x)).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  exact ((List.perm_insertionSort _ m).map x).prod_eq

private theorem sum_flatMap {ι : Type} (l : List ι) (f : ι → List ℝ) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sum_append, ih]

end
abbrev FamilyIndex := Fin 78
def familyRow : FamilyIndex → Vertex → Fin 16 :=
  fun k r => (#v[
#v[15, 15, 15, 15],
#v[15, 15, 13, 15],
#v[14, 13, 13, 14],
#v[12, 12, 13, 13],
#v[11, 14, 14, 12],
#v[12, 12, 10, 13],
#v[8, 8, 7, 11],
#v[13, 11, 11, 7],
#v[9, 11, 8, 7],
#v[9, 9, 8, 6],
#v[8, 8, 7, 6],
#v[10, 10, 9, 5],
#v[8, 8, 7, 5],
#v[15, 6, 15, 15],
#v[11, 6, 14, 12],
#v[6, 6, 12, 10],
#v[12, 0, 10, 13],
#v[8, 0, 7, 11],
#v[0, 0, 4, 8],
#v[13, 2, 11, 7],
#v[12, 0, 10, 7],
#v[10, 2, 9, 5],
#v[8, 0, 7, 5],
#v[2, 2, 6, 4],
#v[0, 0, 4, 4],
#v[15, 6, 0, 15],
#v[14, 3, 0, 14],
#v[12, 0, 0, 13],
#v[11, 6, 0, 12],
#v[11, 3, 0, 12],
#v[8, 3, 0, 11],
#v[8, 0, 0, 11],
#v[6, 6, 0, 10],
#v[3, 3, 0, 9],
#v[0, 0, 0, 8],
#v[12, 1, 10, 1],
#v[12, 0, 10, 1],
#v[9, 1, 8, 1],
#v[8, 0, 7, 1],
#v[1, 1, 5, 1],
#v[0, 0, 4, 1],
#v[15, 7, 3, 3],
#v[15, 6, 3, 3],
#v[13, 7, 3, 3],
#v[13, 2, 3, 3],
#v[15, 7, 1, 3],
#v[15, 6, 0, 3],
#v[14, 4, 1, 2],
#v[14, 3, 0, 2],
#v[12, 1, 1, 1],
#v[12, 0, 0, 1],
#v[9, 7, 1, 3],
#v[9, 4, 1, 2],
#v[8, 3, 0, 2],
#v[9, 1, 1, 1],
#v[8, 0, 0, 1],
#v[11, 6, 2, 0],
#v[11, 6, 0, 0],
#v[11, 5, 2, 0],
#v[11, 3, 0, 0],
#v[10, 5, 2, 0],
#v[8, 3, 0, 0],
#v[10, 2, 2, 0],
#v[8, 0, 0, 0],
#v[7, 7, 3, 3],
#v[6, 6, 3, 3],
#v[7, 7, 1, 3],
#v[6, 6, 0, 3],
#v[4, 4, 1, 2],
#v[3, 3, 0, 2],
#v[1, 1, 1, 1],
#v[0, 0, 0, 1],
#v[6, 6, 2, 0],
#v[6, 6, 0, 0],
#v[5, 5, 2, 0],
#v[3, 3, 0, 0],
#v[2, 2, 2, 0],
#v[0, 0, 0, 0]
  ].get k).get r
def certificateFamily : FamilyIndex → Profile K4 :=
  fun k i => rootedTreeK4 i (familyRow k i)
def logRate (k : FamilyIndex) (a : Arc) : ℕ :=
  (#v[
#v[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
#v[0, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0, 1, 1, 2, 0, 0],
#v[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0],
#v[0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0],
#v[0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
#v[0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0],
#v[0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0],
#v[0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0],
#v[0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 2, 0, 0],
#v[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0],
#v[0, 0, 2, 0, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0],
#v[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
#v[0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 2, 0, 2, 0],
#v[0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0],
#v[0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0],
#v[0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0],
#v[0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0],
#v[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 2, 0],
#v[0, 0, 2, 0, 0, 0, 0, 1, 3, 0, 0, 2, 2, 0, 0, 0],
#v[0, 1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0],
#v[0, 1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0],
#v[0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
#v[0, 2, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 0, 0],
#v[0, 1, 0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 0],
#v[0, 2, 0, 3, 0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0],
#v[0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0],
#v[0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 2, 0, 0, 0],
#v[0, 1, 0, 1, 0, 0, 2, 0, 1, 2, 0, 0, 1, 0, 0, 0],
#v[0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0],
#v[0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 2, 0, 0],
#v[0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 1, 2, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0],
#v[0, 2, 3, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 0, 0],
#v[0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
#v[0, 2, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0],
#v[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0],
#v[0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 2, 0],
#v[0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 0],
#v[0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 1, 2, 0, 0],
#v[0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 0, 0],
#v[0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 3, 0, 0],
#v[0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 1, 0, 3, 0, 0],
#v[0, 1, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 2, 0, 0],
#v[0, 2, 0, 0, 0, 0, 2, 0, 2, 3, 0, 0, 1, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0],
#v[0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 2, 0],
#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 1, 0],
#v[0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0],
#v[0, 2, 0, 0, 0, 0, 3, 0, 1, 2, 0, 0, 1, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
#v[0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0],
#v[0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0],
#v[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0],
#v[0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0],
#v[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
#v[0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
#v[0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 2, 1, 0, 2, 0],
#v[0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
#v[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0],
#v[0, 2, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0],
#v[0, 2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
#v[0, 3, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0]
  ].get k).get ⟨4*a.fst.val+a.snd.val,by omega⟩
def logScore (k : FamilyIndex) (i : Vertex) (t : Fin 16) :=
  let cost := fun j => logRate k (treeArc i t j)
  cost 0 + cost 1 + cost 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem logScore_strict : ∀ (i : FamilyIndex) (r : Vertex) (j : Fin 16),
    j ≠ familyRow i r → logScore i r j < logScore i r (familyRow i r) := by
  decide +kernel

abbrev CertificateTerm := FamilyIndex × List (Fin 9)
def certificateTerms : List CertificateTerm :=
  let table : List (List (Fin 9) × List FamilyIndex) := [
  ([8, 8, 8], [57]),
  ([7, 8, 8], [46, 57]),
  ([7, 7, 8], [46]),
  ([6, 8, 8], [57, 63]),
  ([6, 7, 8], [46, 55, 63]),
  ([6, 7, 7], [50]),
  ([6, 6, 8], [63]),
  ([6, 6, 7], [55]),
  ([5, 8, 8], [56]),
  ([5, 7, 8], [42, 56]),
  ([5, 7, 7], [42]),
  ([5, 6, 8], [56, 62]),
  ([5, 6, 7], [44, 56]),
  ([5, 6, 6], [62]),
  ([4, 8, 8], [45]),
  ([4, 7, 8], [45]),
  ([4, 6, 8], [49, 51]),
  ([4, 6, 7], [49]),
  ([4, 6, 6], [54]),
  ([4, 5, 8], [41]),
  ([4, 5, 7], [41]),
  ([4, 5, 6], [43]),
  ([3, 8, 8], [59]),
  ([3, 7, 8], [48, 59]),
  ([3, 7, 7], [48]),
  ([3, 6, 8], [61]),
  ([3, 6, 7], [53]),
  ([3, 5, 8], [58]),
  ([3, 5, 7], [58]),
  ([3, 5, 6], [60]),
  ([3, 4, 8], [47]),
  ([3, 4, 7], [47]),
  ([3, 4, 6], [52]),
  ([2, 8, 8], [28]),
  ([2, 7, 8], [25]),
  ([2, 6, 8], [28, 31]),
  ([2, 6, 7], [27]),
  ([2, 6, 6], [31]),
  ([2, 5, 8], [14]),
  ([2, 5, 7], [13]),
  ([2, 5, 6], [14]),
  ([2, 4, 8], [1]),
  ([2, 4, 6], [3]),
  ([2, 4, 5], [0]),
  ([2, 3, 8], [29]),
  ([2, 3, 7], [26]),
  ([2, 3, 6], [30]),
  ([2, 3, 5], [4]),
  ([2, 3, 4], [2]),
  ([1, 8, 8], [22]),
  ([1, 7, 8], [20, 38]),
  ([1, 7, 7], [36]),
  ([1, 6, 8], [22]),
  ([1, 6, 7], [38]),
  ([1, 5, 8], [21]),
  ([1, 5, 7], [19]),
  ([1, 5, 6], [21]),
  ([1, 4, 8], [8, 35]),
  ([1, 4, 7], [35]),
  ([1, 4, 6], [37]),
  ([1, 4, 5], [7]),
  ([1, 3, 8], [12]),
  ([1, 3, 7], [10]),
  ([1, 3, 5], [11]),
  ([1, 3, 4], [9]),
  ([1, 2, 8], [17]),
  ([1, 2, 7], [16]),
  ([1, 2, 6], [17]),
  ([1, 2, 4], [5]),
  ([1, 2, 3], [6]),
  ([0, 8, 8], [73]),
  ([0, 7, 8], [67]),
  ([0, 6, 8], [77]),
  ([0, 6, 7], [71]),
  ([0, 5, 8], [72]),
  ([0, 5, 7], [65]),
  ([0, 5, 6], [76]),
  ([0, 4, 8], [66]),
  ([0, 4, 6], [70]),
  ([0, 4, 5], [64]),
  ([0, 3, 8], [75]),
  ([0, 3, 7], [69]),
  ([0, 3, 5], [74]),
  ([0, 3, 4], [68]),
  ([0, 2, 8], [32]),
  ([0, 2, 6], [34]),
  ([0, 2, 5], [15]),
  ([0, 2, 3], [33]),
  ([0, 1, 8], [24]),
  ([0, 1, 7], [40]),
  ([0, 1, 5], [23]),
  ([0, 1, 4], [39]),
  ([0, 1, 2], [18]) ]
  table.flatMap fun row => row.snd.map (fun k => (k,row.fst))
def selectTerms (ts : List CertificateTerm) (ok : FamilyIndex → Bool) :=
  ts.filterMap fun t => if ok t.fst then some t.snd else none
def treeSelected (i : Vertex) (j : Fin 16) (a : Option Arc) :=
  match a with
  | none => true
  | some e => decide (e.fst ≠ i ∧ k4Parents i j e.fst = e.snd)
def familySelected (i : Vertex) (a : Option Arc) :=
  fun k => treeSelected i (familyRow k i) a
def expandCubic (us vs ws : List (Fin 9)) :=
  us.flatMap (fun u => vs.flatMap (fun v => ws.map (fun w => [u,v,w])))
def treeExpansion (i : Vertex) (j : Fin 16) :=
  let z := fun k => chartArcs (treeArc i j k).1 (treeArc i j k).2
  expandCubic (z 0) (z 1) (z 2)
def chartExpansion (i : Vertex) (a : Option Arc) :=
  List.flatMap (fun j => if treeSelected i j a then treeExpansion i j else []) (List.finRange 16)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem chart_coefficients (r : Vertex) :
    (∀ u v : Vertex,
      sortedPolynomial 9 Fin.val (selectTerms certificateTerms (familySelected r (some (u, v)))) =
        sortedPolynomial 9 Fin.val (chartExpansion r (some (u, v)))) ∧
    sortedPolynomial 9 Fin.val (selectTerms certificateTerms (familySelected r none)) =
      sortedPolynomial 9 Fin.val (chartExpansion r none) := by
  fin_cases r <;> decide +kernel

noncomputable section

private theorem certificateFamily_dominant (i : FamilyIndex) :
    Strict K4 (certificateFamily i) := by
  let W (u v : Vertex) : ℝ := 2 ^ logRate i (u, v)
  refine ⟨W, fun u v _ => pow_pos (by norm_num) _, ?_⟩
  intro r T hT
  obtain ⟨j, rfl⟩ := (k4TreeEquiv r).surjective T
  have hj : j ≠ familyRow i r := fun h => hT (congrArg (rootedTreeK4 r) h)
  have hweight (j : Fin 16) : rowMass W (rootedTreeK4 r j) = (2 : ℝ) ^ logScore i r j := by
    rw [k4TreeWeight]
    simp only [W, logScore, treeArc, pow_add,rootedTreeK4,Row.ofSteps]
  change rowMass W (rootedTreeK4 r j) < rowMass W (rootedTreeK4 r (familyRow i r))
  rw [hweight, hweight]
  exact pow_lt_pow_right₀ (by norm_num) (logScore_strict i r j hj)

private theorem eval_selected (x : ChartVars) (terms : List CertificateTerm)
    (p : FamilyIndex → Bool) :
    evalPolynomial x (selectTerms terms p) =
      (terms.map fun (i, m) => if p i then evalMonomial x m else 0).sum := by
  induction terms with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨i, m⟩ := a
    cases hp : p i <;>
      simp [selectTerms, evalPolynomial, hp, ← ih]

def thetaNumerator (x : ChartVars) :=
  fun k : FamilyIndex => evalPolynomial x (selectTerms certificateTerms (fun j => decide (j = k)))

private theorem thetaNumerator_nonneg (x : ChartVars) (hx : ∀ i, 0 ≤ x i) (i : FamilyIndex) :
    0 ≤ thetaNumerator x i := by
  have hm (m : List (Fin 9)) : 0 ≤ evalMonomial x m := by
    induction m with
    | nil => exact zero_le_one
    | cons a m ih => exact mul_nonneg (hx a) ih
  unfold thetaNumerator evalPolynomial
  generalize selectTerms certificateTerms (fun j => decide (j = i)) = terms
  induction terms with
  | nil => exact le_rfl
  | cons a ts ih => exact add_nonneg (hm a) ih

set_option maxRecDepth 4096 in
private theorem sum_families (x : ChartVars) (p : FamilyIndex → Bool) :
    (∑ i, thetaNumerator x i * (if p i then 1 else 0)) =
      evalPolynomial x (selectTerms certificateTerms p) := by
  simp only [thetaNumerator, eval_selected, decide_eq_true_eq]
  generalize certificateTerms = ts
  induction ts with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨i, m⟩ := a
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    have h (j : FamilyIndex) :
        (if i = j then evalMonomial x m else 0) * (if p j then 1 else 0) =
          if j = i then (if p i then evalMonomial x m else 0) else 0 := by
      by_cases hj : j = i
      · subst j
        cases p i <;> simp
      · simp [hj, Ne.symm hj]
    simp [h]

private theorem eval_expandCubic (x : ChartVars) (a b c : List (Fin 9)) :
    evalPolynomial x (expandCubic a b c) = (a.map x).sum * (b.map x).sum * (c.map x).sum := by
  simp only [evalPolynomial, expandCubic, List.map_flatMap, sum_flatMap, List.map_map,
    Function.comp_def, evalMonomial, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.sum_map_mul_left, List.sum_map_mul_right, mul_assoc]

private theorem eval_treeExpansion (x : ChartVars) (r : Vertex) (j : Fin 16) :
    evalPolynomial x (treeExpansion r j) = rowMass (balancedFluxChartK4 x) (rootedTreeK4 r j) := by
  rw [treeExpansion, eval_expandCubic, k4TreeWeight]
  rfl

private theorem eval_chartExpansion (x : ChartVars) (r : Vertex) (e : Option Arc) :
    evalPolynomial x (chartExpansion r e) =
      ∑ j : Fin 16, if treeSelected r j e then rowMass (balancedFluxChartK4 x) (rootedTreeK4 r j) else 0 := by
  unfold evalPolynomial chartExpansion
  rw [List.map_flatMap, sum_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  split
  · exact eval_treeExpansion x r j
  · rfl

private theorem chart_identity (x : ChartVars) (r : Vertex) (e : Option Arc) :
    (∑ i, thetaNumerator x i * (if familySelected r e i then 1 else 0)) =
      ∑ T : Row K4 r,
        if e.elim true T.usesEdge then rowMass (balancedFluxChartK4 x) T else 0 := by
  have h : sortedPolynomial 9 Fin.val (selectTerms certificateTerms (familySelected r e)) =
      sortedPolynomial 9 Fin.val (chartExpansion r e) := by
    rcases e with _ | ⟨u, v⟩
    · exact (chart_coefficients r).2
    · exact (chart_coefficients r).1 u v
  have he := congrArg (evalPolynomial x) h
  rw [eval_sortedPolynomial, eval_sortedPolynomial] at he
  rw [sum_families, he, eval_chartExpansion, ← (k4TreeEquiv r).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  cases e <;> rfl

private theorem chart_mass (x : ChartVars) (r : Vertex) :
    (∑ i, thetaNumerator x i) = partition K4 (balancedFluxChartK4 x) r := by
  simpa [familySelected, treeSelected, partition] using chart_identity x r none

private theorem chart_marginal (x : ChartVars) (r : Vertex) (e : Arc) :
    (∑ i, thetaNumerator x i * entry (certificateFamily i) r e) =
      ∑ T : Row K4 r, if T.usesEdge e then rowMass (balancedFluxChartK4 x) T else 0 :=
  chart_identity x r (some e)

private theorem prod_tree_pos {n : ℕ} {G : Fin n → Fin n → Prop}
    {W : Fin n → Fin n → ℝ} (hW : ∀ u v, G u v → 0 < W u v) {r : Fin n}
    (T : Row G r) : 0 < rowMass W T :=
  by unfold rowMass Exchange.productScore; exact Finset.prod_pos fun u hu => hW u _ (T.valid_edge u (Finset.mem_erase.mp hu).1)

private theorem treeSum_pos_from_tree {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    {W : Fin n → Fin n → ℝ} (hW : ∀ u v, G u v → 0 < W u v) {r : Fin n}
    (hT : Nonempty (Row G r)) : 0 < partition G W r := by
  obtain ⟨T⟩ := hT
  exact Finset.sum_pos (fun U _ => prod_tree_pos hW U) ⟨T, Finset.mem_univ _⟩

private theorem treeSum_K4_pos {W : Vertex → Vertex → ℝ} (hW : ∀ u v, K4 u v → 0 < W u v)
    (r : Vertex) : 0 < partition K4 W r :=
  treeSum_pos_from_tree hW ⟨rootedTreeK4 r 0⟩

private theorem P_mat_K4_congr {U W : Vertex → Vertex → ℝ}
    (h : ∀ u v, u ≠ v → U u v = W u v) (r : Vertex) (e : Arc) :
    prob K4 U r e = prob K4 W r e := by
  have hw (T : Row K4 r) : rowMass U T = rowMass W T := by
    unfold rowMass Exchange.productScore
    apply Finset.prod_congr rfl
    intro u hu
    exact h u _ (T.valid_edge u (Finset.mem_erase.mp hu).1)
  simp only [prob, partition, hw]

private theorem iterate_conjugate (π : Equiv.Perm Vertex) (p : Parents) (u : Vertex) :
    ((fun v => π (p (π.symm v)))^[4]) u = π ((p^[4]) (π.symm u)) := by
  have h : Function.Semiconj π p (fun v => π (p (π.symm v))) := by
    intro v
    simp
  simpa only [Equiv.apply_symm_apply] using (h.iterate_right 4 (π.symm u)).symm

def relabelK4Tree (π : Equiv.Perm Vertex) (r : Vertex) : Row K4 (π.symm r) ≃ Row K4 r where
  toFun T := Row.ofSteps (fun u => π (T.parent (π.symm u))) (by simp [T.root_fixed]) (fun u hu => by

      have h := T.valid_edge (π.symm u) (π.symm.injective.ne hu)
      change π.symm u ≠ T.parent (π.symm u) at h
      change u ≠ π (T.parent (π.symm u))
      simpa using π.injective.ne h
    ) (fun u => by simp [iterate_conjugate,T.reaches_root])
  invFun T := Row.ofSteps (fun u => π.symm (T.parent (π u))) (by simp [T.root_fixed]) (fun u hu => by

      have h := T.valid_edge (π u) (by simpa using π.injective.ne hu)
      change π u ≠ T.parent (π u) at h
      change u ≠ π.symm (T.parent (π u))
      simpa using π.symm.injective.ne h
    ) (fun u => by
      exact (iterate_conjugate π.symm T.parent u).trans (congrArg π.symm (T.reaches_root (π u))))
  left_inv T := Row.ext (by funext u; simp [Row.ofSteps])
  right_inv T := Row.ext (by funext u; simp [Row.ofSteps])

private theorem relabelK4Tree_usesEdge (π : Equiv.Perm Vertex) {r : Vertex}
    (T : Row K4 (π.symm r)) (u v : Vertex) :
    ((relabelK4Tree π r) T).usesEdge (u, v) = T.usesEdge (π.symm u, π.symm v) := by
  simp only [Row.usesEdge, relabelK4Tree, Row.ofSteps, Equiv.coe_fn_mk, π.symm.injective.ne_iff]
  congr 1
  rw [← π.eq_symm_apply]

private theorem relabelK4Tree_weight (π : Equiv.Perm Vertex) {r : Vertex}
    (T : Row K4 (π.symm r)) (W : Vertex → Vertex → ℝ) :
    rowMass W ((relabelK4Tree π r) T) = rowMass (fun u v => W (π u) (π v)) T := by
  unfold rowMass Exchange.productScore
  refine Finset.prod_equiv π.symm (fun u => ?_) (fun u _ => ?_)
  · simp [π.symm.injective.ne_iff]
  · simp [relabelK4Tree,Row.ofSteps]

def relabelK4Family (π : Equiv.Perm Vertex) : Profile K4 → Profile K4 :=
  fun t i => relabelK4Tree π i (t (π.symm i))

private theorem relabelK4Family_dominant (π : Equiv.Perm Vertex) {α : Profile K4}
    (h : Strict K4 α) : Strict K4 (relabelK4Family π α) := by
  obtain ⟨W, hp, hm⟩ := h
  refine ⟨fun u v => W (π.symm u) (π.symm v),
    fun u v huv => hp _ _ (π.symm.injective.ne huv), ?_⟩
  intro r T hT
  obtain ⟨U, rfl⟩ := (relabelK4Tree π r).surjective T
  have hne : U ≠ α (π.symm r) := fun h => hT (congrArg (relabelK4Tree π r) h)
  simpa only [relabelK4Family, relabelK4Tree_weight, Equiv.symm_apply_apply]
    using hm (π.symm r) U hne

private theorem P_mat_K4_relabel (π : Equiv.Perm Vertex) (W : Vertex → Vertex → ℝ)
    (r u v : Vertex) :
    prob K4 W r (u, v) =
      prob K4 (fun a b => W (π a) (π b)) (π.symm r) (π.symm u, π.symm v) := by
  unfold prob partition
  rw [← (relabelK4Tree π r).sum_comp, ← (relabelK4Tree π r).sum_comp]
  simp only [relabelK4Tree_usesEdge, relabelK4Tree_weight]

private theorem dom_mixture_K4 {W : Vertex → Vertex → ℝ}
    (F : FamilyIndex → Profile K4) (w : FamilyIndex → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hd : ∀ i, Strict K4 (F i))
    (hm : ∀ r e, prob K4 W r e = ∑ i, w i * entry (F i) r e) : StrictHull K4 W := by
  classical
  let θ (α : Profile K4) := ∑ i, if F i = α then w i else 0
  have hsum (f : Profile K4 → ℝ) : (∑ α, θ α * f α) = ∑ i, w i * f (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨θ, fun α => Finset.sum_nonneg fun i _ => by split <;> simp [hn], ?_, ?_, ?_⟩
  · intro α hα
    have h (i : FamilyIndex) : F i ≠ α := fun he => hα (he ▸ hd i)
    simp [θ, h]
  · simpa only [mul_one, ht] using hsum (fun _ => 1)
  · intro r e
    exact (hm r e).trans (hsum fun α => entry α r e).symm

attribute [local irreducible] partition thetaNumerator

/-- At arbitrary positive rates on the complete four-state graph, the tree-edge
marginals are a convex mixture of strictly dominant tree families. -/
theorem conjectureADom_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) :
    StrictHull (completeDigraph 4) W := by
  let q (u v : Vertex) := partition K4 W u * W u v
  have hq (u v : Vertex) (huv : u ≠ v) : 0 < q u v :=
    mul_pos (treeSum_K4_pos hW u) (hW u v huv)
  obtain ⟨π, x, hx, hchart⟩ := balanced_flux_normal_form_K4 q
    (fun u v h => (hq u v h).le) (kirchhoff_balanced_flux_K4 W)
  have hxpos : ∀ u v, K4 u v → 0 < balancedFluxChartK4 x u v := by
    intro u v huv
    rw [← hchart u v huv]
    exact hq _ _ (π.injective.ne huv)
  let A := ∑ i, thetaNumerator x i
  have hA : 0 < A := by
    rw [show A = partition K4 (balancedFluxChartK4 x) 0 from chart_mass x 0]
    exact treeSum_K4_pos hxpos 0
  let w (i : FamilyIndex) := thetaNumerator x i / A
  have hmass : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hA.ne'
  have hmix (r : Vertex) (e : Arc) :
      prob K4 (balancedFluxChartK4 x) r e = ∑ i, w i * entry (certificateFamily i) r e := by
    rw [prob, ← chart_marginal, ← chart_mass]
    simp only [w, div_mul_eq_mul_div, Finset.sum_div, A]
  refine dom_mixture_K4 (fun i => relabelK4Family π (certificateFamily i)) w
    (fun i => div_nonneg (thetaNumerator_nonneg x hx i) hA.le) hmass
    (fun i => relabelK4Family_dominant π (certificateFamily_dominant i)) ?_
  rintro r ⟨u, v⟩
  rw [← P_mat_scale K4 W (partition K4 W) (treeSum_K4_pos hW),
    P_mat_K4_relabel π q r u v, P_mat_K4_congr hchart, hmix]
  simp only [entry, relabelK4Family, relabelK4Tree_usesEdge]

theorem conjectureA_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) : Hull (completeDigraph 4) W :=
  (conjectureADom_K4 W hW).toConjectureA

theorem conjectureB_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) : CenteredHull (completeDigraph 4) W :=
  (conjectureA_iff_conjectureB (treeSum_K4_pos hW)).mp (conjectureA_K4 W hW)

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
