"""Export canonical integer weights for the four shifted physical factors."""
from fractions import Fraction
from pathlib import Path
from merged_enclosure import factors


def rat_literal(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return f"({value.numerator}/{value.denominator}:ℚ)"


def main():
    out = Path(__file__).resolve().parent
    for name,(source,sb,sq,den) in factors().items():
        weights = []
        for (m,r,u,v,a,b,q,e),c in source.items():
            assert a == 0
            weight = den*c
            assert weight.denominator == 1
            key = (Fraction(m,3)+sb, -u, Fraction(r,3)+sq,-v, e,b,q)
            weights.append((key,(m+3*sb,r+3*sq,u,v,b,q,e,weight.numerator)))
        weights.sort()
        lines = ["import BoxNormalize", "import BoxExpressions", "", "namespace RefinedBMV.AllNCubic.Interior", "",
                 "set_option maxRecDepth 40000", "set_option maxHeartbeats 0", "",
                 f"def boxInput{name} : List BoxAtom := ["]
        lines += [("  ⟨"+", ".join(map(str,data))+"⟩"+
                  ("," if i+1<len(weights) else "")) for i,(_,data) in enumerate(weights)]
        if name == "P":
            lines += ["]", "", "end RefinedBMV.AllNCubic.Interior", ""]
            (out/"BoxInputPData.lean").write_text("\n".join(lines))
            print(name, len(weights))
            continue
        lines += ["]", "", f"theorem box_input_{name.lower()} : boxExprTerms box{name}Expr = boxInput{name}.map BoxAtom.toTerm := by",
                  "  decide +kernel", "", "end RefinedBMV.AllNCubic.Interior", ""]
        (out/f"BoxInput{name}.lean").write_text("\n".join(lines))
        print(name, len(weights))


if __name__ == "__main__":
    main()
