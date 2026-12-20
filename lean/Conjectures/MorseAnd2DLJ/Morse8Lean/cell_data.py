"""Emit quadratic physical certificates for subdomains of the census graphs."""
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path

from generate_shards import rat
from projection_data import code_of, curve_source, matrix_source


def cells(n, mask):
    data = (Path(__file__).resolve().parents[4] / "studies/morse8-global-optimality/evidence/morse8_data"
            / "cell_coefficients.json")
    return [row for row in json.loads(data.read_text())
            if (row['n'], row['mask']) == (n, mask)]


def batches(rows, size=3):
    # Amortize Mathlib imports across several independent kernel reductions.
    for i in range(0, len(rows), size):
        yield 'Cells' + code_of(rows[i]), rows[i:i+size]


def emit_matrices(out, rows, scope, compact=False, batch_size=3):
    shards = []
    samples = {}
    grid = 'Grid' + code_of(rows[0])

    def sample(i, j):
        return samples.setdefault((i, j), f'{grid}_{len(samples)}')

    for name, batch in batches(rows, batch_size):
        parts = ['import Conjectures.MorseAnd2DLJ.Morse8Lean.TriangleGram',
                 'import Conjectures.MorseAnd2DLJ.Morse8Lean.QuadraticProof',
                 'import Conjectures.MorseAnd2DLJ.Morse8Lean.QuadBoxes']
        if compact:
            parts[0] = 'import Conjectures.MorseAnd2DLJ.Morse8Lean.BatchGram'
            parts.append(f'import {grid}')
        for row in batch:
            src, count = curve_source(row, sample if compact else None)
            for text in (matrix_source(row, compact), src):
                parts.append(text[text.index('namespace Morse8'):])
            print(f"physical cell={code_of(row)} marginal_intervals={count}", flush=True)
        (out/(name+'.lean')).write_text('\n'.join(parts))
        shards.append(dict(module=name, records=0, scope=scope))
    if compact:
        from sample_data import sample_source
        (out/(grid+'.lean')).write_text(sample_source(samples))
        shards.append(dict(module=grid, records=0, scope=scope))
    return shards


def header(rows, batch_size=3):
    return ''.join(f'import {name}\n' for name, _ in batches(rows, batch_size))


def orbit(n, m, chosen, fixed=()):
    """Propose representatives. Each move and its inverse are checked in Lean."""
    pairs = list(combinations(range(n), 2))
    edges = {e for k,e in enumerate(pairs) if (m >> k) & 1}
    seen = {}
    for p in permutations(range(n)):
        def move(e):
            i,j = e
            return tuple(sorted((p[i],p[j])))
        dest = move(pairs[chosen])
        if dest in seen or any(move(pairs[i]) != pairs[i] for i in fixed):
            continue
        if all(move(e) in edges for e in edges):
            a = sum(v << (3*i) for i,v in enumerate(p))
            b = sum(i << (3*v) for i,v in enumerate(p))
            seen[dest] = (a,b)
    return seen


def face_value(x):
    return x if isinstance(x,str) else rat(x)


def face_args(facts):
    items = ','.join(f'⟨{e},{str(lower).lower()},{face_value(x)}⟩' for e,lower,x,_ in facts)
    proof = ','.join(h for *_,h in facts)
    return f'(fs := [{items}])', f'⟨{proof},trivial⟩'


def seven_source(rows):
    mask, e, cut = 198, (0,2), Fraction(43,25)**2
    moves = orbit(7,mask,1)
    src = header(rows) + """import Conjectures.MorseAnd2DLJ.Morse8Lean.SevenCells
namespace Morse8
set_option maxHeartbeats 14000000

theorem septet_198 (X : Septet) (h : SevenCase 198 X) : False := by
"""
    for i,(edge,(a,b)) in enumerate(moves.items()):
        src += f"""  rcases le_total (q7 X {edge}) (({rat(cut)}:ℚ):ℝ) with hs{i}|hl
  case inr =>
    obtain ⟨Y,hy,hm⟩ := septet_move h {e} {edge} {a} {b} (by decide +kernel)
    exact qp7_198_case1.seven_cell (k := 4) (fs := [⟨{e},true,{rat(cut)}⟩])
      pm7_198_case1_ok qp7_198_case1_covered qp7_198_case1_valid Y hy
      (by decide +kernel) (by decide) (by decide +kernel) ⟨hl.trans_eq hm.symm,trivial⟩
"""
    args, proof = face_args([(p,False,cut,f'hs{i}') for i,p in enumerate(moves)])
    return src + f"""  exact qp7_198_case0.seven_cell (k := 4) {args}
    pm7_198_case0_ok qp7_198_case0_covered qp7_198_case0_valid X h
    (by decide +kernel) (by decide) (by decide +kernel) {proof}

end Morse8
"""


def emit_septet_cells(out):
    rows = cells(7,198)
    scope = 'physical_septet_198'
    result = emit_matrices(out,rows,scope)
    (out/'SeptetCells.lean').write_text(seven_source(rows))
    result.append(dict(module='SeptetCells',records=2,scope=scope))
    return result


def leaf_source(rows, depth, facts, indent):
    """A local refinement keeps the terminal representative and its index."""
    if len(rows) == 1 and len(rows[0]['cuts']) == depth:
        code = code_of(rows[0])
        args, proof = face_args(facts)
        return (f'exact qp{code}.cell_leaf {args}\n'
                f'{indent}  pm{code}_ok qp{code}_covered qp{code}_valid Y hy\n'
                f'{indent}  (by decide +kernel) {proof} _\n')
    (e,r), = {(row['cuts'][depth][0],row['cuts'][depth][1]) for row in rows}
    edge = list(combinations(range(8),2))[e]
    q = Fraction(r,1000)**2
    var = 'hs'+str(depth)
    result = f'rcases le_total (edgeValue Y {edge}) (({rat(q)}:ℚ):ℝ) with {var}|{var}\n'
    for bit in (0,1):
        group = [row for row in rows if row['cuts'][depth][2] == bit]
        result += indent + '· ' + leaf_source(group,depth+1,
            facts+[(edge,bool(bit),q,var)],indent+'  ')
    return result


def replay_source(mask, nodes, rows):
    pairs = list(combinations(range(8),2))
    src = header(rows) + f"""import Projected{mask}
import Conjectures.MorseAnd2DLJ.Morse8Lean.CellReplay
namespace Morse8
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

theorem leaves{mask} : PhysicalLeaves {mask} projected{mask} := by
  apply replay_root
  unfold projected{mask}
"""

    def subtree(i, path, fixed, indent):
        data = nodes[str(i)]
        if data['kind'] == 'split':
            e = data['edge']
            word = 32*int(Fraction(data['cut'])*(1 << 64)) + e
            step = (e,f'cut {word}',fixed)
            return ('apply replay_branch\n' + indent + '· ' +
                    subtree(2*i+1,path+[(False,step)],fixed,indent+'  ') +
                    indent + '· ' +
                    subtree(2*i+2,path+[(True,step)],fixed+(e,),indent+'  '))
        facts = []
        for j,(large,(e,c,f)) in enumerate(path):
            proof = 'hp' + '.1'*(len(path)-j-1) + '.2'
            if large:
                facts.append((pairs[e],True,c,proof))
            else:
                for dest,(a,b) in orbit(8,mask,e,f).items():
                    facts.append((dest,False,c,
                        f'OrbitUpper.get {proof} {dest} {a} {b} (by decide +kernel)'))
        group = [row for row in rows if row['node']==i]
        return (f'apply replay_lower\n{indent}intro Y hy hp\n{indent}' +
                leaf_source(group,0,facts,indent))

    return src + '  ' + subtree(0, [], (), '  ') + f"""
theorem graph_{mask} (X : Shape) (h : Physical {mask} X) : False :=
  graph_{mask}_of_leaves leaves{mask} X h

end Morse8
"""


def emit_replay(out, mask, nodes):
    rows = cells(8,mask)
    scope = f'physical_projected_{mask}'
    result = emit_matrices(out,rows,scope)
    name = 'Replay'+str(mask)
    (out/(name+'.lean')).write_text(replay_source(mask,nodes,rows))
    result.append(dict(module=name,records=sum(r['kind']!='split' for r in nodes.values()),
                       scope=scope))
    return result
