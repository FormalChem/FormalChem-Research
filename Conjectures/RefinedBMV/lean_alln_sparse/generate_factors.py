"""Small physical factors before the (m,r) convolution."""
from fractions import Fraction
from generate_terms import HERE
from finite_form import interior_parts, substitute_la, derivative


def monomial_sum(p, scale):
    terms=[]
    for (m,r,u,v,x,y,z,e), c in sorted(p.items()):
        c=Fraction(c)*scale
        assert not x
        coeff = str(abs(c.numerator)) if c.denominator==1 else f"({abs(c.numerator)}/{c.denominator})"
        variables=[(name,k) for name,k in zip("XYUVbqe",[-m,-r,u,v,y,z,e]) if k]
        term="*".join(([coeff] if coeff!="1" or not variables else [])+
                      [name if k==1 else f"{name}^{k}" for name,k in variables])
        terms.append((" - " if c<0 else " + ")+term)
    return "\n   ".join(terms).lstrip(" +").replace("- ","-",1) if terms[0].startswith(" - ") else "\n   ".join(terms).lstrip(" +")


def main():
    D,ua,ub,z,p=interior_parts()
    columns=[("ua",ua,2),("ub",ub,2),("dua",derivative(ua,q=True),2),
             ("dub",derivative(ub),2),("ddub",derivative(derivative(ub)),2),("z4",z,18)]
    out=["import BivariateExpPoly","import InteriorForm","namespace RefinedBMV.AllNCubic.Interior.Phase4ASource",
         "noncomputable section","set_option linter.unusedVariables false","set_option maxHeartbeats 0","set_option maxRecDepth 10000"]
    for name,poly,scale in columns:
        out += [f"def {name} (X Y U V b q e : ℝ) : ℝ :=\n  "+monomial_sum(substitute_la(poly),scale)]
    out += ["end","end RefinedBMV.AllNCubic.Interior.Phase4ASource"]
    (HERE/"Phase4AFactors.lean").write_text("\n\n".join(out)+"\n")

if __name__ == "__main__":
    main()
