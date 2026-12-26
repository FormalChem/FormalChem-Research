module

public import FormalChemResearch.FancherHorowitz.Certificates.Chart

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.Five

/-- The mass precedes the fifteen chart coordinates in row-major order. -/
abbrev Point := List Nat
abbrev Rays := List (Nat × List Edge)
abbrev Terms := List (Nat × List (Nat × Nat))

def point (c : Chart) (codes : List Nat) : Point :=
  1 :: codes.flatMap fun x => c.free.map fun (a,b) =>
    if a != b && (decode x)[a]? == some b then 1 else 0

def digit (p : Point) (i : Nat) := p[i]?.getD 0

/-- Coefficient of each v_i d_j, packed into separate 64-bit lanes.
Positive and negative contributions never share an accumulator. -/
def contribution (c : Chart) (p : Point) (e : Edge) : Nat × Nat :=
  let row := (c.free.zipIdx.map fun (f,j) =>
    (digit p (1 + 3*e.1 + j) + (if e == f then digit p 0 else 0)) <<< (64*j)).sum
  (row <<< (192*e.1), row <<< (192*e.2))

def addPair (a b : Nat × Nat) := (a.1+b.1, a.2+b.2)

def vector (c : Chart) (es : List Edge) (p : Point) :=
  (es.map (contribution c p)).foldl addPair (0,0)

def linear (vs : List (Nat × Nat)) (ws : List (Nat × Nat)) :=
  (ws.map fun (i,n) =>
    let x := vs[i]?.getD (0,0)
    (n*x.1,n*x.2)).foldl addPair (0,0)

def productTerms (c : Chart) (ps : List Point) (rs : Rays) (ts : Terms) :=
  rs.flatMap fun (a,es) =>
    let vs := ps.map (vector c es)
    ts.map fun (b,ws) => (a+b,linear vs ws)

def cancellation (xs : List (Nat × Nat × Nat)) (m : Nat) :=
  let t := ((xs.filter fun x => x.1 == m).map Prod.snd).foldl addPair (0,0)
  t.1 == t.2

def balancedRay (c : Chart) (es : List Edge) :=
  !es.isEmpty && es.all c.edges.contains && (List.range 5).all fun i =>
    (es.map Prod.fst).count i == (es.map Prod.snd).count i

/-- Exponent tuples use radix eight. Each factor has at most four digits,
and the componentwise degree bounds exclude carries. -/
def degreeBound (x k : Nat) := x < 4096 &&
  (List.range 4).all fun i => ((x >>> (3*i)) % 8) ≤ k

def convolution (c : Chart) (extra : List Point) (rs : Rays) (ts : Terms) : Bool :=
  let ps := (c.points.map fun w => point c w.1) ++ extra
  let xs := productTerms c ps rs ts
  let edges := (rs.map fun r => r.2.length).sum
  let weights := (ts.flatMap fun t => t.2.map Prod.snd).sum
  let bound := (ps.map fun p => (p.sum + 1)).sum
  !rs.isEmpty && !ts.isEmpty && 2 * edges * weights * bound < 2^64 &&
    ps.all (fun p => p.length == 16 && 0 < digit p 0) &&
    rs.all (fun (m,es) => degreeBound m 1 && balancedRay c es) &&
    ts.all (fun (m,ws) => degreeBound m 4 && !ws.isEmpty &&
      ws.all (fun (i,n) => i < ps.length && 0 < n)) &&
    (xs.map Prod.fst).eraseDups.all (cancellation xs)

end FormalChemResearch.FancherHorowitz.Certificates.Five
