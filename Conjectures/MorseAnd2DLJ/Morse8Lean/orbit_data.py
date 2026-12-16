"""Generate proofs of orbit splits and nested distance enclosures."""
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path

from cell_data import header, emit_matrices
from generate_shards import rat
from projection_data import UNIT, code_of


def groups(n):
    path = Path(__file__).with_name("orbit_coefficients.json")
    return [group for group in json.loads(path.read_text()) if group['n']==n]


def initial(n,m):
    strong = (797400000000,1604000000000) if n==8 else (
        820000000000 if m.bit_count()>=5 else 760000000000 if m.bit_count()>=4
        else 724000000000,1496630000000)
    weak = (1603970000000,2700000000000) if n==8 else (1496620000000,2500000000000)
    return [weak if m>>i&1 else strong for i in range(n*(n-1)//2)]


def automorphisms(n,m):
    pairs = list(combinations(range(n),2))
    edges = [k for k in range(len(pairs)) if m>>k&1]
    for p in permutations(range(n)):
        def image(k):
            i,j = pairs[k]
            return pairs.index(tuple(sorted((p[i],p[j]))))
        if all((m >> image(k)) & 1 for k in edges):
            yield (tuple(image(k) for k in range(len(pairs))),
                   sum(v << (3*i) for i,v in enumerate(p)),
                   sum(i << (3*v) for i,v in enumerate(p)))


def box_source(name, n, box):
    values = ','.join(f'⟨{a},{b}⟩' for a,b in box)
    return (f'def {name}List : List Fixed := [{values}]\n'
            f'def {name} (e : EdgePair {n}) := {name}List[edgeIndex e]?.getD (fixed 0)\n')


def source(group):
    n,m,rows = group['n'],group['mask'],group['rows']
    stem = f'orbit{n}_{m}'
    case = f'SevenCase {m}' if n==7 else f'Physical {m}'
    root = f'(quadBox7 {m} {m.bit_count()})' if n==7 else f'(quadBox8 {m})'
    bproof = ('physical_box7 h (by decide +kernel) (by decide)' if n==7 else
              'physical_box8 h')
    pre = header(rows)+"""import Conjectures.MorseAnd2DLJ.Morse8Lean.OrbitCells
namespace Morse8
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

"""
    perms = list(automorphisms(n,m))
    pairs = list(combinations(range(n),2))
    defs = []

    def move(cut,box,e,lower,v,orbit=None):
        moves = {}
        for p,a,b in perms:
            if p[e] not in moves and all(box[i]==box[j] for i,j in enumerate(p)):
                moves[p[e]] = (a,b)
        if orbit is None:
            orbit = list(moves)
        table = ','.join(f'({pairs[i]},{moves[i][0]},{moves[i][1]})' for i in orbit)
        value = rat(Fraction(v,UNIT)**2)
        defs.append(f'def {cut} : OrbitCut {n} := ⟨{pairs[e]},{str(lower).lower()},{value},[{table}]⟩\n')
        left = list(box)
        for i in orbit:
            lo,hi = left[i]
            left[i] = (lo,v) if lower else (v,hi)
        return left

    def terminal(row):
        code = code_of(row)
        return (f'qp{code}Box',f'(qp{code}.refutes{n} pm{code}_ok qp{code}_covered qp{code}_valid)')

    def branch(t,tag,box):
        if isinstance(t,str):
            return terminal(next(r for r in rows if r['suffix']==t))
        orbit,v,l,r = t
        v *= UNIT//1000
        e = orbit[0]
        name = stem+('_'+tag if tag else '')
        left = move(name,box,e,True,v,orbit)
        right = list(box)
        right[e] = (v,box[e][1])
        ln,lp = branch(l,tag+'L',left)
        rn,rp = branch(r,tag+'R',right)
        bn = name+'Box' if tag else root
        if tag:
            defs.append(box_source(bn,n,box))
        defs.append(f'''theorem {name}_excluded : Refutes ({case}) {bn} :=
  {name}.split (l := {ln}) (r := {rn}) (stable{n} {m}) (by decide +kernel)
    {lp} {rp}
''')
        return bn,name+'_excluded'

    box = initial(n,m)
    if 'tree' in group:
        _,proof = branch(group['tree'],'',box)
        theorem = f'septet_{m}' if n==7 else f'graph_{m}'
        shape = 'Septet' if n==7 else 'Shape'
        defs.append(f'''theorem {theorem} (X : {shape}) (h : {case} X) : False :=
  {proof} X h ({bproof})
''')
    else:
        prev,old = root,f'({bproof})'
        for i,row in enumerate(rows):
            name = f'{stem}_step{i}'
            rn,rp = terminal(row)
            # The right-hand certificate may use a wider earlier enclosure.
            (e,lower,v), = [(j,k==0,b[k]) for j,b in enumerate(row['bounds']) for k in (0,1)
                            if (b[k]>box[j][k] if k==0 else b[k]<box[j][k])]
            box = move(name,box,e,lower,v)
            bn = name+'Box' if i+1<len(rows) else 'candidateCell'
            defs.append(box_source(bn,n,box))
            proof = name+'_inside' if i+1<len(rows) else 'candidate_inside'
            defs.append(f'''theorem {proof} (X : Septet) (h : SevenCase 2380 X) : InCell X {bn} :=
  {name}.reduce (b := {prev}) (r := {rn}) (stable7 2380) (by decide +kernel)
    {rp} X h {old}
''')
            prev,old = bn,f'({proof} X h)'
    return pre+'\n'.join(defs)+'\nend Morse8\n'


def emit_orbits(out,n):
    result = []
    for group in groups(n):
        mask = group['mask']
        module = f'Orbit{n}_{mask}'
        scope = f'physical_orbit_{n}_{mask}'
        rows = group['rows']
        result.extend(emit_matrices(out,rows,scope))
        (out/(module+'.lean')).write_text(source(group))
        result.append(dict(module=module,records=len(rows),scope=scope))
    return result


def emit_octet_cells(out):
    result = emit_orbits(out,8)
    masks = [g['mask'] for g in groups(8)]
    imports = ''.join(f'import Orbit8_{m}\n' for m in masks)
    masks.append(8752)
    cases = '|'.join('rfl' for _ in masks)
    proofs = ''.join(f'  · exact graph_{m} X h\n' for m in masks)
    (out/'OrbitOctets.lean').write_text(imports + f"""import Replay8752
namespace Morse8

def eightCells : List ℕ := {masks}

theorem eightCells_excluded {{m : ℕ}} {{X : Shape}} (hm : m ∈ eightCells) (h : Physical m X) : False := by
  simp only [eightCells,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with {cases}
{proofs}
end Morse8
""")
    result.append(dict(module='OrbitOctets',scope='assembly',records=0))
    return result
