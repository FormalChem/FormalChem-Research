"""Generate proofs of orbit splits and nested distance enclosures."""
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path

from cell_data import header, emit_matrices
from generate_shards import rat
from projection_data import UNIT, code_of, initial


def groups(n):
    path = Path(__file__).with_name("orbit_coefficients.json")
    base = [group for group in json.loads(path.read_text()) if group['n']==n]
    files = sorted(path.with_name("orbits").glob(f"{n}_*.json"))
    return base + [json.loads(f.read_text()) for f in files]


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
    retained = group.get('retained',False)
    bproof = 'physical_box7_all h (by decide +kernel)' if n==7 else 'physical_box8 h'
    if retained:
        root = f'(retainedBox8 {m})'
        bproof = 'retained_box8 prior h'
    pre = header(rows)+"""import Conjectures.MorseAnd2DLJ.Morse8Lean.OrbitRoot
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
            row = next(r for r in rows if r['suffix']==t)
            row.setdefault('bounds',box)
            return terminal(row)
        orbit,v,l,r = t
        # A negative cut keeps the whole orbit above the new lower endpoint.
        lower = v > 0
        v = abs(v)*(UNIT//1000)
        e = orbit[0]
        name = stem+('_'+tag if tag else '')
        left = move(name,box,e,lower,v,orbit)
        right = list(box)
        right[e] = (v,box[e][1]) if lower else (box[e][0],v)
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

    box = initial(n,m,retained)
    if 'tree' in group:
        cell,proof = branch(group['tree'],'',box)
        if cell != root:
            bproof = f'InCell.weaken ({bproof}) (c := {cell}) (by decide +kernel)'
        theorem = f'septet_{m}' if n==7 else f'graph_{m}'
        if retained:
            theorem += '_from_floor (prior : SevenFloor)'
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
        (out/(module+'.lean')).write_text(source(group))
        result.extend(emit_matrices(out,rows,scope))
        result.append(dict(module=module,records=len(rows),scope=scope))
    return result


def emit_octet_cells(out):
    result = emit_orbits(out,8)
    masks = [g['mask'] for g in groups(8)]
    imports = ''.join(f'import Orbit8_{m}\n' for m in masks)
    masks.append(8752)
    cases = '|'.join('rfl' for _ in masks)
    retained = {g['mask'] for g in groups(8) if g.get('retained')}
    proofs = ''.join(f'  · exact graph_{m}_from_floor prior X h\n' if m in retained else
                     f'  · exact graph_{m} X h\n' for m in masks)
    (out/'OrbitOctets.lean').write_text(imports + f"""import Replay8752
namespace Morse8

def eightCells : List ℕ := {masks}

theorem eightCells_excluded (prior : SevenFloor) {{m : ℕ}} {{X : Shape}} (hm : m ∈ eightCells) (h : Physical m X) : False := by
  simp only [eightCells,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with {cases}
{proofs}
end Morse8
""")
    result.append(dict(module='OrbitOctets',scope='assembly',records=0))
    return result
