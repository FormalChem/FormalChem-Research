#!/usr/bin/env python3
"""Deterministic inputs for the finite affine Newton reductions."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'phase5_design' / 'probes_5b'))
from affine_probe import determinant, edge, r5


def binary():
    lines = ['import SweepCorrectness', 'set_option maxRecDepth 30000',
             'set_option maxHeartbeats 50000000', 'namespace RefinedBMV.Phase5R5', '']
    for tag, table, index, witness in [('oneEdge', edge(1), 5, 276480),
                                       ('edgeDet', determinant(), 10, 42807066624000)]:
        cells = [f'⟨{a},{b},[{",".join(str(v) for v in poly.coeffs())}]⟩'
                 for (a,b), poly in sorted(table.items())]
        lines.extend([f'def {tag} : List Cell := [', '  ' + ',\n  '.join(cells) + ']', '',
            f'theorem {tag}_check : sweep {len(cells)} {tag} = true ∧',
            f'    ((trace {len(cells)} {tag})[{index}]?).bind List.head? = some {witness} := by',
            '  decide +kernel', ''])
    (HERE / 'BinaryData.lean').write_text('\n'.join(lines) + 'end RefinedBMV.Phase5R5\n')



def coeffs():
    def label(p):
        return ''.join(map(str, p))

    def slot(s):
        return '(W ' + ' '.join(map(str, s)) + ')'

    def term(c, slots):
        return str(c) + ' * ' + ' * '.join(map(slot, slots))

    def mono(p):
        return ' * '.join(f'{v}^{k}' for v,k in zip('xyz',p) if k)

    powers = sorted({p for p,s in r5.border()})
    lines = ['import Walk', 'namespace RefinedBMV.Phase5R5', 'open Matrix',
             'noncomputable section', '']
    for p in powers:
        terms = [term(c,s) for (q,s),c in r5.border().items() if p == q]
        lines.append(f'def q{label(p)} (W : W4) : ℝ :=\n  ' +
                     ' +\n  '.join(terms).replace('+\n  -','-\n  ') + '\n')
    lines.extend(['def borderPoly (W : W4) (x y z : ℝ) : ℝ :=',
                  '  ' + ' +\n  '.join(f'q{label(p)} W * {mono(p)}' for p in powers),
                  '', 'set_option maxHeartbeats 15000000 in',
                  'theorem border_expansion (W : W4) (B : B3) :',
                  '    16 * quintic (edgeM W B) (crossV W) (edgeC W B) (edgeProd B) =',
                  '      borderPoly W (edge B 0 1) (edge B 0 2) (edge B 1 2) := by',
                  '  simp [quintic, edgeM, crossV, edgeC, edgeProd, det_fin_three, adjugate_fin_three,',
                  '    dotProduct, mulVec, Fin.sum_univ_three, borderPoly,',
                  '    ' + ', '.join('q'+label(p) for p in powers) + ']',
                  '  ring', '', 'end', 'end RefinedBMV.Phase5R5'])
    (HERE / 'Border.lean').write_text('\n'.join(lines) + '\n')

def rows():
    import json
    config = json.loads((HERE.parent/'phase5_design/probes_5b/uniform_1.json').read_text())
    for (name, chart), target in zip(r5.certificate_rows(), config, strict=True):
        assert target['name'] == name
        tag = ''.join(k if k.isdigit() else '_' for k in name)
        base = 2**256
        assert 2*r5.source_bound(1,chart) < base
        raw,den,removed = r5.expansion(1+base, chart, 4)
        xs,ys = r5.axes_of(raw)
        terms = {k:r5.coefficients(w,base,12) for k,w in raw.items()}
        width = max(abs(z).bit_length() for cs in terms.values() for z in cs)+1
        bias = 2**(width-1)
        stride = width * 13
        cols = []
        for j,q in ys:
            val = 0
            for i,p in reversed(xs):
                cs = terms.get((i,j,p,q), [0]*13)
                for c in reversed(cs):
                    val = val*(2*bias) + (c+bias)
            for l,(i,p) in enumerate(xs):
                block = val >> (stride * l)
                ds = [(block >> (width*m)) % (2*bias)-bias for m in range(13)]
                assert ds == terms.get((i,j,p,q), [0]*13)
            cols.append(f'  ⟨{j},{q},digits "{val:x}"⟩')
        src = ['import WordKernel', 'set_option maxRecDepth 20000',
               'set_option maxHeartbeats 100000000','namespace RefinedBMV.Phase5R5',
               '',f'def row{tag} : AffineSource where', f'  width := {width}',
               f'  xs := [' + ','.join(f'⟨{a},{b}⟩' for a,b in xs)+']',
               '  ys := [', ',\n'.join(cols)+']', '', 'end RefinedBMV.Phase5R5']
        out = HERE / f'AffineRow{tag}.lean'
        out.write_text('\n'.join(src)+'\n')
        print(name, len(terms), width, len(xs), len(ys), den, removed, out.stat().st_size,flush=True)



def checked_range(tag, nx, lo, hi, directory=HERE):
    body = [f'import AffineRow{tag}', 'set_option maxRecDepth 60000', 'set_option Elab.async false',
            'set_option maxHeartbeats 100000000', 'namespace RefinedBMV.Phase5R5', '']
    for k in range(lo,hi):
        bits = ((8*(nx+k)+80+63)//64)*64
        body.append(f'theorem check{tag}_{k} : directCheck row{tag} {k} (2^{bits}) 128 9 = true := by decide +kernel')
    body += ['', 'end RefinedBMV.Phase5R5', '']
    (directory/f'AffineCheck{tag}_{lo}.lean').write_text('\n'.join(body))


def first_row():
    for lo in range(0,61,2):
        hi=min(61,lo+2)
        checked_range('311',133,lo,hi)

SHAPES = {'311':(133,61),'221':(161,113),'212':(113,113),
          '113_1_8_212':(127,159),'113_1_014':(66,187),'122_1_212':(165,189),
          '122_3_2_032':(139,221),'131_2_3_221':(189,159),'131_6_041':(161,187)}


def cover(tag, directory):
    nx,ny = SHAPES[tag]
    step = 2 if tag=='311' else 1
    lines = ['import ColumnCover', *(f'import AffineCheck{tag}_{i}' for i in range(0,ny,step)),
        'set_option maxRecDepth 20000', 'set_option maxHeartbeats 16000000',
        'namespace RefinedBMV.Phase5R5', '',
        f'theorem certified{tag} : Certified row{tag} := by',
        f'  apply certified_of_cover (n := {ny}) (by decide +kernel)',
        '  exact']
    for k in range(ny):
        lines.append(f'    (Covers.cons check{tag}_{k}')
    lines.append('    (Covers.empty _ _)' + ')'*ny)
    lines+=['',f'theorem nonneg{tag} {{M t u : ℝ}} (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u) :',
            f'    0 ≤ row{tag}.value M t u := surface_sound certified{tag} hM ht hu',
            '', 'end RefinedBMV.Phase5R5','']
    (directory/f'AffineCertified{tag}.lean').write_text('\n'.join(lines))


def checks():
    first_row()
    cover('311', HERE)
    for tag, (nx,ny) in SHAPES.items():
        if tag=='311':
            continue
        for i in range(ny):
            checked_range(tag,nx,i,i+1)
        cover(tag,HERE)


REBASE = {'113_1_014':8,'113_1_8_212':55,'122_1_212':110,
          '122_3_2_032':92,'131_2_3_221':85,'131_6_041':70}


def witness(name,n):
    import re
    txt=(HERE/f'AffineRow{name}.lean').read_text()
    xs=[(int(x),int(y)) for x,y in re.findall(r'⟨(\d+),(-?\d+)⟩',txt)]
    w=int(re.search('width := (\\d+)',txt)[1])
    out=[]
    for data in re.findall('digits "([0-9a-f]+)"',txt)[:n]:
        z=int(data,16)
        q=0
        for a,b in xs:
            u=0
            for j in range(13):
                r=z % (2**w)
                z=z >> w
                u += r << (64*j)
            q+=u << (64*13*((b+12)//4+19*a))
        out.append(f'  digits "{q:x}"')
    p=HERE/f'Rebase{name}.lean'
    p.write_text(f'''import SignedWord
import AffineRow{name}
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
namespace RefinedBMV.Phase5R5.Kronecker

def prefix{name} : List Nat := [
'''+',\n'.join(out)+f''']

theorem rebase{name} : Dense.initial row{name} {n} = prefix{name} := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
''')


if __name__ == '__main__':
    if sys.argv[1:] == ['--checks']:
        checks()
    elif len(sys.argv) == 1:
        binary()
        coeffs()
        rows()
        for tag,count in REBASE.items():
            witness(tag,count)
        checks()
    else:
        sys.exit('usage: generate_r5.py [--checks]')
