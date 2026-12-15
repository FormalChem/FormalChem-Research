import BoxSyntax

namespace RefinedBMV.AllNCubic.Interior
open BoxExpr

namespace BoxChartFormula
abbrev E := BoxExpr

def half : E := .scalar (1/2)
def third : E := .scalar (1/3)
def massE : E := (1+BoxExpr.epsilon)*(1+2*BoxExpr.epsilon)*half
def bA : E := .expRate 0 (-1) 0 0
def vA : E := .expRate 0 0 0 (-1)
def aA : E := .expRate 0 (-1) 0 (-1)
def alphaGap : E := BoxExpr.betaGap + bA * BoxExpr.qGap

structure JetE where
  v : E
  d : E
  dd : E

def jc (c : E) : JetE := ⟨c,0,0⟩
def ja (a b : JetE) : JetE := ⟨a.v+b.v,a.d+b.d,a.dd+b.dd⟩
def js (a b : JetE) : JetE := ⟨a.v-b.v,a.d-b.d,a.dd-b.dd⟩
def jm (a b : JetE) : JetE :=
  ⟨a.v*b.v,a.d*b.v+a.v*b.d,a.dd*b.v+2*a.d*b.d+a.v*b.dd⟩
def jscale (c : E) (a : JetE) : JetE := ⟨c*a.v,c*a.d,c*a.dd⟩
def jr (r v : E) : JetE := ⟨v,r*v,r*(r*v)⟩
def jgap (l t : E) : JetE := ⟨l,t,(-BoxExpr.epsilon)*t⟩

def u (gap tail central : JetE) : JetE :=
  js (js (jc 1) (jm tail (ja (jc 1) (jscale (1+BoxExpr.epsilon) gap))))
    (jscale massE (jm (jm gap gap) central))

def la := jgap alphaGap aA
def lb := jgap BoxExpr.betaGap bA
def lq := jgap BoxExpr.qGap vA
def rTail : E := -1 - BoxExpr.epsilon
def ua := u la (jr rTail (.expRate (-1) (-1) (-1) (-1)))
                       (jr (-2*third) (.expRate (-2/3) 0 (-2/3) 0))
def ub := u lb (jr rTail (.expRate (-1) (-1) 0 0))
                       (jr (-2*third) (.expRate (-2/3) 0 0 0))

structure MixedE where
  v : E
  x : E
  y : E
  xy : E

def atX (a : JetE) : MixedE := ⟨a.v,a.d,0,0⟩
def atB (a : JetE) : MixedE := ⟨a.v,a.d,a.d,a.dd⟩
def atQ (a : JetE) : MixedE := ⟨a.v,0,-a.d,0⟩
def addM (a b : MixedE) : MixedE := ⟨a.v+b.v,a.x+b.x,a.y+b.y,a.xy+b.xy⟩
def scaleM (c : E) (a : MixedE) : MixedE := ⟨c*a.v,c*a.x,c*a.y,c*a.xy⟩
def subM (a b : MixedE) := addM a (scaleM (-1) b)
def mulM (a b : MixedE) : MixedE :=
  ⟨a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y,a.xy*b.v+a.x*b.y+(a.y*b.x+a.v*b.xy)⟩

def mixed : MixedE :=
  let a := atX (jr rTail (.expRate (-1) (-1) (-1) (-1)))
  let b := atB (jr rTail (.expRate (-1) (-1) 0 0))
  let v := atQ (jr (-BoxExpr.epsilon) vA)
  let c := BoxExpr.expRate (-2/3) 0 (-1/3) 0
  let center : MixedE := ⟨c,(-2*third)*c,(-third)*c,(-2*third)*(-third)*c⟩
  subM (addM (subM (atQ lq) (mulM (atX la) b)) (mulM (mulM (atB lb) a) v))
    (scaleM massE (mulM (mulM (mulM (atX la) (atB lb)) (atQ lq)) center))

def z4 : E :=
  let D := mixed
  let shifted := D.x+D.v*half
  let first := alphaGap*BoxExpr.betaGap*shifted-(aA*BoxExpr.betaGap+bA*alphaGap)*D.v
  let firstY := alphaGap*bA*shifted+alphaGap*BoxExpr.betaGap*(D.xy+D.y*half)-
    (aA*bA-BoxExpr.epsilon*bA*alphaGap)*D.v-(aA*BoxExpr.betaGap+bA*alphaGap)*D.y
  4*(BoxExpr.betaGap*BoxExpr.qGap*(firstY+first*half)+(BoxExpr.betaGap*vA-2*bA*BoxExpr.qGap)*first)

def pExpr : E :=
  let va := alphaGap*ua.d-2*aA*ua.v
  let vb := BoxExpr.betaGap*ub.d-2*bA*ub.v
  let wb := BoxExpr.betaGap*BoxExpr.betaGap*ub.dd-4*BoxExpr.betaGap*bA*ub.d+(6*bA*bA+2*BoxExpr.epsilon*bA*BoxExpr.betaGap)*ub.v
  let mb := vb+BoxExpr.betaGap*ub.v
  (BoxExpr.betaGap*ub.v*va+alphaGap*ua.v*mb)*mb+2*alphaGap*ua.v*(ub.v*wb-vb*vb)

end BoxChartFormula

open BoxChartFormula
def boxGExpr : BoxExpr := .expRate 9 0 1 0 * (36*z4*ub.v)
def boxHExpr : BoxExpr := .expRate 2 0 2 0 * (4*ua.v*ub.v)
def boxPExpr : BoxExpr := .expRate 10 0 2 0 * (72*pExpr)
def boxQExpr : BoxExpr := BoxExpr.qGap*BoxExpr.qGap*BoxExpr.qGap*BoxExpr.qGap


end RefinedBMV.AllNCubic.Interior
