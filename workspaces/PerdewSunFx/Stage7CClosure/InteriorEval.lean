import Stage7CClosure.TailEval
import Stage7CClosure.FloorData

namespace Stage7C.Dyad

/-- The interior can afford coarser upper bounds than the tail certificate. -/
def fast (x : Nat) :=
  if 260*D ≤ x then 1 else
  if x*1024 ≤ D then D else squares (up (D*D*1024) (D*1024+x)) 10

def shortCost (a b c : Nat) :=
  let e := herm
    (fun i => mul (prefactor i) (fast (half (lowMul (p i) (lsq c)))))
    (fun j => mul (mul (prefactor j) (cube b))
      (fast (half (lowMul (lowMul (p j) (lsq a)) (lsq c)))))
    (fun i j =>
      let f := lowDiv (lowMul (lowMul (p i) (p j)) (lsq a)) (p i + mul (p j) (sq b))
      mul (min (prefactor i) (mul (prefactor j) (cube b))) (fast (half (lowMul f (lsq c)))))
  let v := lowMul (4*piLo) c
  let w := yuk
    (fun i => mul (div (sq (y i)) v) (fast (lowMul (y i) c)))
    (fun j => mul (div (sq (mul (y j) b)) v) (fast (lowMul (lowMul (y j) a) c)))
    (fun i j => mul (div (mul (y i) (sq (mul (y j) b))) (4*piLo))
      (fast (lowMul (min (y i) (lowMul (y j) a)) c)))
  div (e + w) a

def damp := 51222766366769 * 2^306

def corner (r u a K h q : Nat) :=
  decide (q + mul (cube r) (D + mul u (K+K)) ≤
    h + lowMul (lowMul (lsq r) r) (lowMul u (lowMul damp (D+a))))

def inside (a b c d h q : Nat) :=
  let K := shortCost a b c
  decide (0 < lowMul (4*piLo) c) && corner a c a K h q && corner a d a K h q &&
    corner b c a K h q && corner b d a K h q

def radial (v : Nat) := v * 2^335

def originCost (b d : Nat) :=
  let single := fun i => mul d (prefactor i)
  herm single single
    (fun i j => mul d (min (prefactor i) (mul (prefactor j) (cube b)))) +
  yuk (fun i => div (sq (y i)) (4*piLo))
    (fun j => div (sq (mul (y j) b)) (4*piLo))
    (fun i j => div (mul d (mul (y i) (sq (mul (y j) b)))) (4*piLo))

def originCheck (b d h q : Nat) :=
  let K := originCost b d
  decide (b ≤ D) && decide (q + mul (sq b) (b + (K + K)) ≤ h)

def residualCheck (l r lo : Nat) (cell : Cell) (h : Nat) :=
  let q := (cell.negTop-cell.err)*2^252
  if lo = 0 then originCheck (r*2^321) (radial cell.hi) (h*2^232) q
  else inside (l*2^321) (r*2^321) (radial lo) (radial cell.hi) (h*2^232) q

end Stage7C.Dyad
