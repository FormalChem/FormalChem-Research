module

public import FormalChemResearch.FancherHorowitz.Certificates.SI1

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.Five

abbrev Edge := Nat × Nat
abbrev Normal := List Int

structure Chart where
  orbit : Nat
  edges : List Edge
  base : List Nat
  free : List Edge
  points : List (List Nat × Normal)

def network (c : Chart) : Network :=
  (List.range 5).map fun i => (c.edges.filter fun e => e.1 == i).map Prod.snd

def decode (x : Nat) := (List.range 5).map fun i => x / 5^i % 5

def value (c : Chart) (n : Normal) (p : List Nat) :=
  ((c.free.zip n).map fun ((a,b),k) =>
    if a != b && p[a]? == some b then k else 0).sum

def verified (c : Chart) : Bool :=
  let rs := (List.range 5).map (rows (network c))
  let bs := c.base.zipIdx.map Prod.swap
  let fs := c.free.filter fun e => e.1 != e.2
  c.base.length == 5 && c.free.length == 3 &&
    (bs ++ fs).eraseDups.length == bs.length + fs.length &&
    (bs ++ fs).all c.edges.contains && c.edges.all (bs ++ fs).contains &&
    !c.points.isEmpty && c.points.all fun (codes,n) =>
      codes.length == 5 && n.length == 3 &&
        (rs.zip codes).all fun (row,x) =>
          let p := decode x
          (row.map Prod.fst).contains p &&
            row.all fun y => y.1 == p || value c n y.1 < value c n p

end FormalChemResearch.FancherHorowitz.Certificates.Five
