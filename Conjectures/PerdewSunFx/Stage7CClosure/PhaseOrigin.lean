import Stage7CClosure.PhaseCheck

namespace Stage7C.Phase
set_option exponentiation.threshold 1024

/-- At u = 0 the two contact columns are the entire scaled kernel. -/
def atZero (t : Box) :=
  let m := amplitude blocksY (waves blocksY t)
  let v := Signed.sum (fun i =>
    (ySingle (screenRate i) (m (i+1) 0)).add
      (ySingle (mul (screenRate i) t) (m 0 (i+1)))) 14
  mul (mul t t) (t.add (v.scale 2))

structure Edge where
  a : Nat
  b : Nat
  yd : Box
  ys : Box
  col : Nat

def edgePanel (e : Edge) : Panel :=
  ⟨0,0,0,⟨point 0,e.yd,point 0,e.ys⟩,Array.ofFn (fun k : Fin 17 => limb e.col 160 k.val)⟩

def onEdge (e : Edge) (i : Nat) :=
  let t := argT e.a e.b i
  let price := e.yd.add (mul (powers t 6) e.ys)
  let err := ((atZero t).sub price).add (collocate (edgePanel e) i 16)
  admissible t && decide (err.radius ≤ 2^160)

end Stage7C.Phase
