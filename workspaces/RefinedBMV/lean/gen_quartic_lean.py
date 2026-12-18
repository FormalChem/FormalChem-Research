"""Generate integral opposite-vertex Gram rows and their coefficient tables.

Each row uses the primitive integer multiple of one exact LDL column applied
to the supplied monomial features. The same positive multiplier D is used
throughout a case. The Lean kernel checks both the factorizations and the
complete homogeneous symmetric polynomial identity.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, gcd, lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CERTS = HERE.parent / "assault_quartic"
sys.path.insert(0, str(CERTS))
from verify_quartic import feature, parse_ldl


def combine(polys, coefficients):
    result = defaultdict(Q)
    for p, a in zip(polys, coefficients, strict=True):
        for k, v in p.items():
            result[k] += Q(a)*v
    return {k: v for k, v in result.items() if v}


def block_rows(block, degree):
    _, pivots = parse_ldl(block)
    assert block["family"] == "opposite"
    raw = [feature(block, i, degree) for i in block["indices"]]
    basis = [combine(raw, row) for row in block["transform"]] if "transform" in block else raw
    den = block["denominator_powers"]
    assert den in ([0]*7, [0,0,1,0,0,0,0])
    shift = 4 if den[2] else 1
    kind = block["weight"]
    for i, (pivot, col) in enumerate(zip(pivots, block["unit_lower_columns"], strict=True)):
        polynomial = combine(basis[i:], [col["denominator"], *col["numerators"]])
        d = lcm(*(v.denominator for v in polynomial.values()))
        g = gcd(*(abs(int(v*d)) for v in polynomial.values()))
        assert all(w == 0 for _, _, _, w in polynomial)
        row = {(a, b + int(kind == "opposite_nodes"), c): int(v*d)//g
               for (a, b, c, _), v in polynomial.items()}
        weight = pivot*Q(g,d*col["denominator"])**2*shift
        if kind == "p":
            yield weight/2, 1, 0, row
            yield weight/2, 0, 1, row
        elif kind == "x":
            yield weight, 1, 0, row
            yield weight, 0, 1, {(c,b,a):v for (a,b,c),v in row.items()}
        else:
            assert kind in ("xz","opposite_nodes","one")
            u = 1 if kind == "xz" else 0
            yield weight, u, u, row


def expanded(rows):
    poly = defaultdict(Q)
    for weight, u, v, row in rows:
        for (a,b,c), i in row.items():
            for (e,f,g), j in row.items():
                poly[a+e+u,b,c+g+v,f] += weight*i*j
    return {k:v for k,v in poly.items() if v}


def lean_poly(p):
    entries = []
    for key, value in sorted(p.items()):
        exponents = ",".join(map(str, key))
        entries.append(f"(({exponents}),{value})")
    return "[\n  " + ",\n  ".join(entries) + "]"


def group(names):
    """Build the polynomial sum with its matching positivity proof."""
    if not names:
        return "[]", "gram_zero"
    name = names[0]
    proof = f"{name}Gram x z hx hz"
    if len(names) == 1:
        return name, proof
    tail, tail_proof = group(names[1:])
    return (f"{name} ++ ({tail})",
            f"gram_append {name} ({tail}) x z ({proof}) ({tail_proof})")


def case(n):
    data = json.loads((CERTS/f'e{n}4_certificate.json').read_text())
    r = 4 if n==11 else 1
    blocks = [(list(block_rows(b,n)), bool(b["denominator_powers"][2])) for b in data["blocks"]]
    if n == 11:
        blocks.extend((list(block_rows(b,44)),False) for b in data["root_bridge"]["blocks"])
    tables = [expanded(rows) for rows,_ in blocks]
    D = lcm(*(v.denominator for t in tables for v in t.values()))
    out = []
    for i, ((rows, divided), table) in enumerate(zip(blocks, tables, strict=True)):
        orig = f'q{n}b{i}'
        stretch = n==11 and i<len(data['blocks'])
        name = orig+'Base' if stretch else orig
        L = lcm(*((w*D).denominator for w,_,_,_ in rows))
        out.append(f'private def {name}Rows : List GramRow := [\n  '+',\n  '.join(
            '⟨'+','.join(map(str,(int(w*D*L),u,v)))+','+lean_poly(row)+'⟩'
            for w,u,v,row in rows)+']')
        out.append(f'private def {name} : Poly4 := '+lean_poly({k:int(v*D) for k,v in table.items()}))
        deg = (n if stretch else n*r) + int(divided)
        mass = sum(int(w*D*L) * sum(abs(c) for c in f.values())**2 for w, _, _, f in rows)
        bits = (mass + L*sum(abs(int(v*D)) for v in table.values())).bit_length()
        out.append(f'''private theorem {name}Gram (x z : ℝ) (hx : 0 < x) (hz : 0 < z) :
    admitsGram (fun s t => val4 {name} x s z t) :=
  gram_block {name}Rows {name} {L} (by decide) (by
    have h := packed_eq (rowsExpr {deg} {name}Rows) (blockRHS {deg} {L} {name}) {bits}
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [flat_rows,blockRHS,PX.flat] using h) x z hx hz''')
        if stretch:
            out.append(f'''private def {orig} := stretch4 4 {name}
private theorem {orig}Gram (x z : ℝ) (hx : 0 < x) (hz : 0 < z) : admitsGram (fun s t => val4 {orig} x s z t) := gram_stretch 4 {name} {name}Gram x z hx hz''')
    groups = []
    for b, label in ((False,"Plain"),(True,"Frac")):
        name=f'q{n}{label}'
        polys,h=group([f'q{n}b{i}' for i,(_,den) in enumerate(blocks) if den==b])
        out.append(f'private def {name} : Poly4 := '+polys)
        prefix = '_' if h == 'gram_zero' else ''
        out.append(f'''private theorem {name}Gram (x z : ℝ) ({prefix}hx : 0 < x) ({prefix}hz : 0 < z) :
    admitsGram (fun s t => val4 {name} x s z t) :=
  {h}''')
        groups.append(name)
    a,b=groups
    bound=4*4*D*comb(n+3,3)+sum(sum(abs(int(D*v)) for v in t.values())*(2 if den else 8)
                                 for (_,den),t in zip(blocks,tables,strict=True))
    bits=bound.bit_length()
    power='((11 : ℝ)/4)' if n==11 else f'({n//4} : ℕ)'
    cv=f'show (({n} : ℕ) : ℝ) / 4 = (({n//4} : ℕ) : ℝ) by norm_num, CFC.rpow_natCast _ _ hA.nonneg' if n!=11 else 'Nat.cast_ofNat'
    out.append(f'''private theorem q{n}Bound {{d : ℕ}} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A ^ ((({n} : ℕ) : ℝ)/4) * B) ^ 4).trace).re ≤ (wordAvg {n} 4 A B).re :=
  cert_bound {n} {r} {n*r//4} {D} (by decide) (by decide) (by decide)
    {a} {b} {a}Gram {b}Gram (packed_eq (targetLHS {n} {r} {n*r//4} {D}) (targetRHS {n*r} {a} {b}) {bits}
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) A B hA hB

theorem refinedBMV_E_allDim_{n}_4_hermitian {{d : ℕ}} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A ^ {power} * B) ^ 4).trace).re ≤ (wordAvg {n} 4 A B).re := by
  simpa only [{cv}] using q{n}Bound A B hA hB

theorem conjectureE_allDim_{n}_4 (d : ℕ) : ConjectureE d {n} 4 :=
  fun A B hA hB => q{n}Bound A B hA hB.1

theorem conjectureL_allDim_{n}_4 (d : ℕ) : ConjectureL d {n} 4 :=
  conjectureE_implies_conjectureL (by decide) (conjectureE_allDim_{n}_4 d)

theorem conjectureL_allDim_4_{n} (d : ℕ) : ConjectureL d 4 {n} :=
  conjectureL_symm (conjectureL_allDim_{n}_4 d)''')
    return '\n\n'.join(out)


if __name__ == "__main__":
    module = HERE / 'AllDimQuartic.lean'
    marker = '-- BEGIN GENERATED CERTIFICATES\n'
    prefix, _ = module.read_text().split(marker)
    degrees = (8, 11, 12, 16)
    module.write_text(prefix+marker+'\n'+'\n\n'.join(map(case,degrees))+'\n\nend\nend RefinedBMV\n')
