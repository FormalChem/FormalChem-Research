import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Fraction

namespace ZZCatacondensedUnimod.Bounds
open Fr

def mix (p u : Fr) := p+(1-p)*u

def quad (x a b z : Fr) := a+x*(b-a)-x*(1-x)*z

/-- Minimise the quadratic of a Bernoulli mixture on a closed interval. -/
def lower (p P a b z : Fr) :=
  let h := a+z-b
  let d := z+z
  if h.le (d*p) then quad p a b z
  else if (d*P).le h then quad P a b z
  else a - divPos h.sq (d+d)

def price (l : ℕ) : Fr := if 16 ≤ l then ⟨1,2,by decide⟩ else
  ⟨↑l,1+2*l,by omega⟩

structure Output where
  pl : Fr
  ph : Fr
  xl : Fr
  xh : Fr
  f : Fr
  h : Fr

def discount (a b : EnclosureRow) (L : ℕ) (x : Fr) :=
  let q : Fr := if a.large = 1 then ⟨1,2,by decide⟩ else ⟨2,5,by decide⟩
  tick (b.fLo+a.hLo+a.chiLo) + x - (⟨10,7,by decide⟩ : Fr)*(q+price L)

def tailLower (a b : EnclosureRow) (J : ℕ) (x : Fr) :=
  let direct := tick (a.fLo+b.fLo) + x - (⟨10,7,by decide⟩ : Fr)*
    (if 16 ≤ J then ⟨1,2,by decide⟩ else ⟨↑(J+1),1+2*(J+1),by omega⟩)
  let first := if a.nodes = 0 then direct else high direct (discount a b J x)
  if b.nodes = 0 then first else high first (discount b a J x)

def interpolate (u U : Fr) (d j : ℕ) :=
  if j = 0 then u else if j = d+1 then U else u+(U-u)*(⟨j,d+1,by omega⟩ : Fr)

def evaluate (sl : Slab) (a b : EnclosureRow) (t T : Fr) (L J d j : ℕ) : Output :=
  let p := oddsToProb (t * tick (100000-a.pHi) * tick (100000-b.pHi))
  let P := oddsToProb (T * tick (100000-a.pLo) * tick (100000-b.pLo))
  let dl := tick (100000-a.chiHi-b.chiHi)
  let dh := tick (100000-a.chiLo-b.chiLo)
  let c := low (p*dl) (P*dl)
  let C := high (p*dh) (P*dh)
  let u₀ := oddsToProb (ofInt L*t*(1-P))
  let U₀ := if J = 16 then 1 else oddsToProb (ofInt J*T*(1-p))
  let u := interpolate u₀ U₀ d j
  let U := interpolate u₀ U₀ d (j+1)
  let x := low (mix c u) (mix c U)
  let X := high (mix C u) (mix C U)
  let F := tick (a.fLo+b.fLo)
  let A := tick sl.a
  let R := lower p P F (tick (sl.a+a.hLo+b.hLo)) (high dl.sq dh.sq)
  let f := if sl.tail then tailLower a b J x else
    lower u U R (A+F) (high (1-c).sq (1-C).sq)
  ⟨mix p u, mix P U, x, X, f, F⟩

def Output.fits (o : Output) (r : EnclosureRow) : Bool :=
  (tick r.pLo).le o.pl && o.ph.le (tick r.pHi) &&
  (tick r.chiLo).le o.xl && o.xh.le (tick r.chiHi) &&
  (tick r.fLo).le o.f && (tick r.hLo).le o.h

end ZZCatacondensedUnimod.Bounds
