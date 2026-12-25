module

public import FormalChemResearch.FancherHorowitz.Certificates.Weights6
public import FormalChemResearch.FancherHorowitz.Certificates.Weights7

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.Five

inductive Partition where
  | weights (w : List (Nat × Nat))
  | bisect (row : Bool) (i j : Nat) (a b : Partition)

abbrev Vec := List Int
def basis (n m : Nat) := (List.range n).map fun i =>
  (List.range n).map fun j => if i == j then (if m.testBit (n-1-i) then (-1 : Int) else 1) else 0

def combine (x : List Vec) (i j : Nat) :=
  x.set i (List.zipWith (· + ·) (x[i]?.getD []) (x[j]?.getD []))

/-- Eliminate the zeroth observable coordinate by the zero-sum constraint. -/
def diff (p : Point) (i j : Nat) : Int :=
  (digit p (4+3*i+j) : Int) - digit p (1+j)

def corner (ps : List Point) (p : Point) (w : List (Nat × Nat)) (x y : Vec) :=
  ((x.zipIdx.map fun (a,i) => (y.zipIdx.map fun (b,j) =>
    a*b*((w.map fun (k,t) => (t : Int) *
      (digit p 0 * diff (ps[k]?.getD []) i j - diff p i j)).sum)).sum).sum : Int)

def verifyPartition (ps : List Point) (p : Point) (X Y : List Vec) : Partition → Bool
  | .weights w => !w.isEmpty && w.all (fun (k,t) => k < ps.length && 0 < t) &&
      X.all fun x => Y.all fun y => 0 ≤ corner ps p w x y
  | .bisect row i j l r =>
    i != j && i < (if row then 4 else 3) && j < (if row then 4 else 3) &&
    if row then verifyPartition ps p (combine X i j) Y l && verifyPartition ps p (combine X j i) Y r
    else verifyPartition ps p X (combine Y i j) l && verifyPartition ps p X (combine Y j i) r

def orthants (c : Chart) (p : Point) (parts : List Partition) :=
  let ps := c.points.map fun w => point c w.1
  parts.length == 64 && parts.zipIdx.all fun (t,k) =>
    verifyPartition ps p (basis 4 (k/8)) (basis 3 (k%8)) t

def cells293_0 : List Partition :=
  [(.weights [(0, 28), (1, 19), (3, 35)]),
   (.weights [(1, 9), (2, 38), (3, 25), (4, 10)]),
   (.weights [(0, 38), (1, 19), (6, 25)]),
   (.weights [(1, 9), (2, 42), (4, 6), (9, 21), (10, 4)]),
   (.weights [(0, 47), (3, 35)]),
   (.weights [(0, 9), (2, 38), (3, 35)]),
   (.weights [(6, 1)]),
   (.weights [(2, 57), (6, 9), (9, 16)]),
   (.weights [(0, 28), (1, 15), (3, 35), (7, 4)]),
   (.weights [(1, 5), (2, 38), (3, 25), (4, 10), (7, 4)]),
   (.weights [(0, 42), (1, 15), (6, 21), (7, 4)]),
   (.weights [(1, 4), (2, 42), (6, 5), (9, 16), (10, 15)]),
   (.weights [(0, 43), (1, 4), (3, 24), (4, 11)]),
   (.weights [(0, 5), (1, 4), (2, 38), (3, 24), (4, 11)]),
   (.weights [(0, 42), (1, 4), (4, 11), (6, 25)]),
   (.weights [(2, 46), (6, 9), (9, 12), (11, 15)]),
   (.weights [(0, 40), (1, 4), (2, 23), (4, 15)]),
   (.weights [(0, 5), (1, 4), (2, 23), (4, 35), (9, 15)]),
   (.weights [(2, 22), (4, 35), (6, 24), (12, 1)]),
   (.weights [(2, 22), (3, 20), (4, 15), (6, 9), (9, 12), (10, 4)]),
   (.weights [(0, 55), (1, 4), (2, 23)]),
   (.weights [(0, 5), (1, 4), (2, 23), (3, 35), (9, 15)]),
   (.weights [(1, 3), (2, 41), (3, 70), (6, 45), (12, 5)]),
   (.weights [(1, 4), (2, 18), (3, 35), (6, 5), (9, 20)]),
   (.weights [(0, 40), (1, 4), (2, 23), (4, 11), (7, 4)]),
   (.weights [(0, 5), (2, 23), (3, 14), (4, 15), (7, 4), (9, 21)]),
   (.bisect true 1 2 (.weights [(2, 22), (3, 21), (4, 14), (6, 23), (7, 1), (12, 1)]) (.weights [(0, 18), (1, 4), (4, 11), (6, 45), (7, 4)])),
   (.weights [(2, 7), (3, 35), (6, 9), (9, 12), (10, 19)]),
   (.weights [(0, 44), (1, 15), (2, 23)]),
   (.weights [(1, 9), (2, 23), (3, 29), (4, 6), (9, 15)]),
   (.weights [(1, 3), (2, 11), (3, 35), (6, 21), (12, 12)]),
   (.weights [(1, 4), (2, 11), (3, 35), (6, 5), (9, 16), (11, 11)]),
   (.weights [(1, 4), (2, 22), (3, 24), (4, 11), (6, 5), (9, 16)]),
   (.weights [(1, 3), (2, 22), (3, 24), (4, 11), (5, 1), (6, 21)]),
   (.weights [(1, 3), (2, 41), (3, 70), (6, 15), (11, 30), (12, 5)]),
   (.weights [(0, 19), (1, 15), (2, 23), (6, 21), (7, 4)]),
   (.weights [(2, 22), (3, 20), (4, 15), (6, 5), (7, 4), (9, 16)]),
   (.bisect true 1 2 (.weights [(0, 3), (2, 23), (3, 20), (4, 15), (6, 21)]) (.weights [(0, 22), (3, 20), (4, 15), (6, 21), (7, 4)])),
   (.weights [(10, 1)]),
   (.weights [(0, 19), (1, 4), (2, 23), (6, 21), (7, 15)]),
   (.weights [(1, 4), (2, 22), (3, 35), (6, 5), (9, 16)]),
   (.weights [(1, 3), (2, 22), (3, 35), (5, 1), (6, 21)]),
   (.weights [(1, 4), (2, 23), (3, 30), (6, 1), (7, 4), (9, 20)]),
   (.weights [(0, 30), (1, 4), (2, 23), (6, 21), (7, 4)]),
   (.weights [(2, 23), (4, 38), (6, 9), (9, 12)]),
   (.weights [(1, 3), (2, 23), (4, 35), (6, 21)]),
   (.weights [(11, 1)]),
   (.weights [(0, 19), (1, 4), (2, 23), (4, 11), (6, 21), (7, 4)]),
   (.weights [(2, 46), (4, 15), (6, 9), (9, 12)]),
   (.weights [(0, 46), (1, 4), (4, 11), (6, 21)]),
   (.weights [(2, 22), (3, 35), (6, 9), (11, 15), (12, 1)]),
   (.weights [(0, 18), (1, 4), (3, 24), (4, 11), (6, 21), (7, 4)]),
   (.weights [(1, 4), (2, 42), (4, 11), (6, 1), (7, 4), (9, 20)]),
   (.weights [(0, 42), (1, 15), (6, 21), (7, 4)]),
   (.weights [(1, 3), (2, 41), (3, 70), (6, 15), (10, 30), (12, 5)]),
   (.weights [(0, 7), (1, 15), (3, 35), (6, 21), (7, 4)]),
   (.weights [(2, 61), (6, 9), (9, 12)]),
   (.weights [(0, 61), (6, 21)]),
   (.weights [(2, 22), (3, 35), (6, 6), (7, 3), (9, 15), (12, 1)]),
   (.weights [(0, 22), (3, 35), (6, 21), (7, 4)]),
   (.weights [(1, 4), (2, 42), (4, 15), (6, 5), (9, 16)]),
   (.weights [(0, 42), (1, 19), (6, 21)]),
   (.weights [(1, 7), (2, 15), (3, 35), (6, 2), (10, 15), (12, 8)]),
   (.weights [(0, 7), (1, 15), (3, 35), (6, 21), (7, 4)])]

set_option maxHeartbeats 4000000 in
theorem corners293_0 :
    orthants chart293 (extra293[0]?.getD []) cells293_0 = true := by
  decide +kernel

def cells293_1 : List Partition :=
  [(.weights [(0, 11), (1, 19), (3, 24)]),
   (.weights [(1, 3), (2, 22), (3, 13), (4, 11), (5, 5)]),
   (.weights [(0, 27), (1, 19), (6, 8)]),
   (.weights [(2, 29), (5, 17), (6, 3), (9, 3), (10, 2)]),
   (.weights [(0, 5), (3, 4)]),
   (.weights [(0, 1), (2, 9), (3, 8)]),
   (.weights [(6, 1)]),
   (.weights [(2, 46), (6, 3), (9, 5)]),
   (.weights [(0, 11), (1, 17), (3, 24), (7, 2)]),
   (.weights [(1, 1), (2, 20), (3, 15), (4, 9), (5, 7), (7, 2)]),
   (.weights [(0, 29), (1, 17), (6, 6), (7, 2)]),
   (.weights [(2, 29), (5, 8), (6, 3), (9, 3), (10, 11)]),
   (.weights [(0, 22), (1, 8), (3, 15), (4, 9)]),
   (.weights [(1, 3), (2, 27), (3, 10), (4, 14)]),
   (.weights [(0, 29), (1, 8), (4, 9), (6, 8)]),
   (.weights [(2, 31), (6, 3), (9, 3), (11, 17)]),
   (.weights [(0, 12), (1, 8), (2, 23), (4, 11)]),
   (.weights [(1, 3), (2, 23), (4, 24), (9, 4)]),
   (.weights [(2, 22), (4, 24), (6, 7), (12, 1)]),
   (.weights [(2, 22), (3, 7), (4, 17), (6, 3), (9, 3), (10, 2)]),
   (.weights [(0, 23), (1, 8), (2, 23)]),
   (.weights [(1, 3), (2, 18), (3, 24), (5, 5), (9, 4)]),
   (.weights [(1, 1), (2, 16), (3, 24), (6, 6), (12, 7)]),
   (.weights [(2, 15), (3, 25), (6, 3), (9, 3), (12, 8)]),
   (.weights [(0, 12), (1, 8), (2, 23), (4, 9), (7, 2)]),
   (.weights [(0, 1), (2, 23), (3, 5), (4, 17), (7, 2), (9, 6)]),
   (.bisect true 1 2 (.weights [(2, 22), (3, 8), (4, 16), (6, 7), (12, 1)]) (.weights [(0, 14), (1, 8), (4, 9), (6, 21), (7, 2)])),
   (.weights [(2, 5), (3, 24), (6, 3), (9, 3), (10, 19)]),
   (.weights [(0, 14), (1, 17), (2, 23)]),
   (.weights [(1, 3), (2, 18), (3, 15), (4, 9), (5, 5), (9, 4)]),
   (.weights [(1, 1), (2, 7), (3, 24), (6, 6), (12, 16)]),
   (.weights [(2, 7), (3, 24), (5, 15), (6, 3), (9, 3), (11, 2)]),
   (.weights [(2, 15), (3, 16), (4, 9), (5, 8), (6, 3), (9, 3)]),
   (.weights [(1, 1), (2, 16), (3, 15), (4, 9), (5, 7), (6, 6)]),
   (.weights [(1, 3), (2, 18), (3, 17), (5, 5), (11, 11)]),
   (.weights [(0, 6), (1, 17), (2, 23), (6, 6), (7, 2)]),
   (.weights [(2, 22), (3, 7), (4, 17), (6, 1), (7, 2), (9, 5)]),
   (.bisect true 1 2 (.weights [(0, 1), (2, 23), (3, 7), (4, 17), (6, 6)]) (.weights [(0, 22), (3, 7), (4, 17), (6, 6), (7, 2)])),
   (.weights [(10, 1)]),
   (.weights [(0, 6), (1, 8), (2, 23), (6, 6), (7, 11)]),
   (.weights [(2, 15), (3, 25), (5, 8), (6, 3), (9, 3)]),
   (.weights [(1, 1), (2, 16), (3, 24), (5, 7), (6, 6)]),
   (.weights [(0, 1), (2, 6), (3, 24), (6, 2), (9, 4), (12, 17)]),
   (.weights [(0, 15), (1, 8), (2, 23), (6, 6), (7, 2)]),
   (.weights [(2, 23), (4, 25), (6, 3), (9, 3)]),
   (.weights [(1, 1), (2, 23), (4, 24), (6, 6)]),
   (.weights [(11, 1)]),
   (.weights [(0, 6), (1, 8), (2, 23), (4, 9), (6, 6), (7, 2)]),
   (.weights [(2, 31), (4, 17), (6, 3), (9, 3)]),
   (.weights [(0, 31), (1, 8), (4, 9), (6, 6)]),
   (.weights [(2, 15), (3, 22), (4, 2), (11, 7), (12, 8)]),
   (.weights [(0, 14), (1, 8), (3, 15), (4, 9), (6, 6), (7, 2)]),
   (.weights [(2, 29), (4, 9), (5, 8), (6, 1), (7, 2), (9, 5)]),
   (.weights [(0, 29), (1, 17), (6, 6), (7, 2)]),
   (.weights [(2, 11), (3, 24), (5, 11), (10, 7), (12, 1)]),
   (.weights [(0, 5), (1, 17), (3, 24), (6, 6), (7, 2)]),
   (.weights [(2, 16), (6, 1), (9, 1)]),
   (.weights [(0, 8), (6, 1)]),
   (.weights [(2, 22), (3, 24), (6, 2), (7, 1), (9, 4), (12, 1)]),
   (.weights [(0, 11), (3, 12), (6, 3), (7, 1)]),
   (.weights [(2, 29), (4, 11), (5, 8), (6, 3), (9, 3)]),
   (.weights [(0, 29), (1, 19), (6, 6)]),
   (.weights [(2, 15), (3, 15), (4, 9), (5, 7), (6, 3), (10, 4), (12, 1)]),
   (.weights [(0, 5), (1, 17), (3, 24), (6, 6), (7, 2)])]

set_option maxHeartbeats 4000000 in
theorem corners293_1 :
    orthants chart293 (extra293[1]?.getD []) cells293_1 = true := by
  decide +kernel

def cells300_0 : List Partition :=
  [(.weights [(2, 1), (3, 1), (4, 1), (10, 1)]),
   (.weights [(8, 1)]),
   (.weights [(9, 1)]),
   (.weights [(7, 1)]),
   (.weights [(2, 2), (4, 1), (5, 1)]),
   (.weights [(0, 1), (1, 1), (2, 2)]),
   (.weights [(4, 1)]),
   (.weights [(0, 1)]),
   (.weights [(2, 1), (4, 2), (7, 1)]),
   (.weights [(2, 3), (7, 1)]),
   (.weights [(0, 1), (1, 1), (10, 2)]),
   (.weights [(1, 2), (2, 1), (7, 1)]),
   (.weights [(3, 1), (4, 1)]),
   (.weights [(1, 2), (3, 1), (9, 1)]),
   (.weights [(1, 1), (3, 1), (4, 1), (10, 1)]),
   (.weights [(1, 2), (3, 1), (9, 1)]),
   (.weights [(2, 1), (3, 1), (4, 1), (10, 1)]),
   (.weights [(2, 2), (3, 1), (7, 1)]),
   (.weights [(3, 1), (4, 2), (9, 1)]),
   (.weights [(0, 2), (3, 1), (7, 1)]),
   (.weights [(1, 1), (2, 1), (4, 1), (10, 1)]),
   (.weights [(1, 2), (2, 1), (7, 1)]),
   (.weights [(4, 3), (7, 1)]),
   (.weights [(0, 3), (7, 1)]),
   (.weights [(2, 1), (4, 2), (7, 1)]),
   (.weights [(2, 3), (7, 1)]),
   (.weights [(1, 1), (3, 1), (4, 1), (10, 1)]),
   (.weights [(1, 2), (2, 1), (7, 1)]),
   (.weights [(3, 1), (4, 2), (7, 1)]),
   (.weights [(1, 2), (3, 1), (9, 1)]),
   (.weights [(1, 1), (3, 1), (4, 1), (10, 1)]),
   (.weights [(1, 2), (3, 1), (9, 1)]),
   (.weights [(1, 3), (4, 1), (7, 1), (10, 1), (11, 2)]),
   (.weights [(1, 2), (7, 1), (10, 1)]),
   (.weights [(0, 1), (4, 1), (11, 2)]),
   (.weights [(0, 1), (3, 1), (4, 1), (7, 1)]),
   (.weights [(1, 3), (4, 1), (6, 2), (7, 1), (10, 1)]),
   (.weights [(1, 3), (2, 1), (3, 1), (4, 1), (7, 1), (10, 1)]),
   (.weights [(0, 1), (2, 1), (4, 1), (6, 1)]),
   (.weights [(0, 1), (2, 2), (4, 1)]),
   (.weights [(0, 1), (4, 1), (6, 1), (7, 1)]),
   (.weights [(1, 1), (4, 2), (7, 1)]),
   (.weights [(0, 1), (1, 1), (6, 1), (10, 1)]),
   (.weights [(1, 3), (2, 2), (4, 1), (7, 1), (10, 1)]),
   (.bisect true 0 1 (.bisect true 0 2 (.bisect true 0 3 (.weights [(0, 2), (3, 1), (7, 1)]) (.bisect false 0 1 (.weights [(0, 2), (6, 1), (7, 1)]) (.weights [(0, 1), (2, 1), (6, 1), (7, 1)]))) (.bisect true 0 3 (.bisect true 1 3 (.bisect true 2 3 (.weights [(3, 3), (7, 5)]) (.bisect false 0 1 (.weights [(0, 2), (6, 1), (7, 1)]) (.weights [(3, 8), (6, 5), (7, 3)]))) (.bisect false 0 1 (.weights [(0, 2), (6, 1), (7, 1)]) (.weights [(3, 2), (6, 1), (7, 1)]))) (.bisect false 0 1 (.weights [(0, 2), (6, 1), (7, 1)]) (.weights [(3, 2), (6, 1), (7, 1)])))) (.bisect true 0 3 (.bisect false 0 1 (.weights [(0, 3), (6, 1)]) (.weights [(3, 3), (6, 1)])) (.bisect false 0 1 (.weights [(0, 2), (4, 1), (6, 1)]) (.weights [(0, 1), (3, 1), (4, 1), (6, 1)])))),
   (.weights [(1, 1), (3, 1), (4, 1), (9, 1)]),
   (.weights [(3, 2), (4, 1), (6, 1)]),
   (.weights [(2, 2), (3, 1), (9, 1)]),
   (.bisect true 0 1 (.bisect true 0 2 (.bisect true 0 3 (.bisect true 1 2 (.bisect true 1 3 (.weights [(1, 2), (3, 1), (11, 1)]) (.weights [(1, 1)])) (.bisect true 1 3 (.bisect true 2 3 (.weights [(1, 2), (3, 1), (11, 1)]) (.weights [(1, 1)])) (.weights [(1, 1)]))) (.weights [(0, 1), (1, 2), (11, 1)])) (.weights [(1, 2), (7, 1), (11, 1)])) (.bisect true 1 2 (.bisect true 1 3 (.weights [(1, 1), (3, 1), (5, 1), (11, 1)]) (.weights [(1, 2), (4, 1), (11, 1)])) (.weights [(1, 3), (4, 1), (7, 1), (10, 1), (11, 2)]))),
   (.weights [(1, 3), (3, 2), (4, 1), (7, 1), (10, 1)]),
   (.weights [(1, 1), (3, 1), (4, 1), (11, 1)]),
   (.weights [(0, 1), (3, 1), (4, 1), (7, 1)]),
   (.weights [(1, 3), (4, 1), (6, 2), (7, 1), (10, 1)]),
   (.weights [(1, 3), (2, 1), (3, 1), (4, 1), (7, 1), (10, 1)]),
   (.weights [(2, 1), (4, 1), (6, 1), (7, 1)]),
   (.weights [(0, 1), (2, 1), (4, 1), (7, 1)]),
   (.weights [(0, 1), (4, 1), (6, 1), (7, 1)]),
   (.weights [(1, 1), (4, 2), (7, 1)]),
   (.weights [(0, 1), (1, 1), (6, 1), (10, 1)]),
   (.weights [(1, 3), (2, 2), (4, 1), (7, 1), (10, 1)]),
   (.bisect true 0 1 (.weights [(0, 1), (6, 1), (7, 2)]) (.bisect true 0 3 (.bisect false 0 1 (.weights [(0, 2), (6, 1), (7, 1)]) (.weights [(3, 2), (6, 1), (7, 1)])) (.bisect false 0 1 (.weights [(0, 1), (4, 1), (6, 1), (7, 1)]) (.weights [(3, 1), (4, 1), (6, 1), (7, 1)])))),
   (.weights [(1, 1), (3, 1), (4, 1), (9, 1)]),
   (.weights [(3, 1), (6, 2), (7, 1)]),
   (.weights [(2, 2), (3, 1), (9, 1)])]

set_option maxHeartbeats 4000000 in
theorem corners300_0 :
    orthants chart300 (extra300[0]?.getD []) cells300_0 = true := by
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates.Five
