"""Generate sign certificates from the Stage 7 witness archive.

The two timing bands keep the old 17 by 17 grid to measure the change of
arithmetic on identical nodes. Elsewhere one grid in t is shared across the
entire strip. The degree in u and interpolation order are selected per box.
All selected controls and nodes are subsequently checked by Lean.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
import json
from pathlib import Path
import tempfile

from flint import arb_mat, ctx
from phase_cost import Cost, Q
from sign_inventory import inventory
from sign_sweep import transform

HERE = Path(__file__).resolve().parent
TIMING = (75, 125)
CHUNK = 12
OPTS = """set_option maxHeartbeats 240000000
set_option maxRecDepth 65536
"""


def controls(grid, nt, nu):
    g = arb_mat([grid[i:i+17] for i in range(0, 289, 17)])
    raw = transform(nt, False)*g*transform(nu, False).transpose()
    return [int((-v.mid()/2**44).ceil().unique_fmpz()) for v in raw.entries()]


def word(ctrl):
    if not 0 < min(ctrl) or max(ctrl) >= 2**64:
        raise ValueError('control net out of range')
    return hex(sum(c << (64*i) for i, c in enumerate(ctrl)))


def conjunction(name, parts):
    head = parts[0]
    for part in parts[1:]:
        head = f'{name} ({head}) {part}'
    return head


def plan(items, data, cost, fixed):
    _, A, B, *_ = items[0]
    a, b = F(A, 2**31), F(B, 2**31)
    env = cost.envelope(b)
    boxes = []
    for item in items:
        j, l, r, c, d, top, _ = item
        z = data['band']['boxes'][j]
        if (l, r, c, d) != (A, B, F(z['uc'])*2**17, F(z['ud'])*2**17):
            raise ValueError(f'cell mismatch at {j}')
        grid = list(map(int, data['witnesses'][j]['G96']))
        c, d = F(c, 2**17), F(d, 2**17)
        radius = max(c/2, F(7, 4000))
        bound = (env[0]+env[1]*(d+radius))/Q
        limit = F(-max(grid[k] for k in (0, 16, 272, 288)), 2**96)
        boxes.append((item, grid, bound, (d-c)/(4*radius), limit))
    for nt in ((17,) if fixed else (9, 11, 13, 15, 17)):
        rows = []
        for item, grid, bound, width, limit in boxes:
            if fixed:
                ctrl = controls(grid, nt, 17)
                if min(ctrl)*2**48 < item[-2]:
                    raise ValueError('archived ordinate mismatch')
                rows.append((item, 17, word(ctrl), 0, 0))
                continue
            x = (4 if nt == 17 else 5)*bound*((b-a)/(2*a))**nt
            for nu in (3, 5, 7, 9, 11, 13, 15, 17):
                y = (4 if nu == 17 else 5)*bound*width**nu
                charge = x+y+3*min(x,y)
                if charge + F(16, 2**39) >= limit:
                    continue
                ctrl = controls(grid, nt, nu)
                top = min(ctrl)
                tol = (F(top, 2**52)-charge)*2**75
                if tol >= 2**40:
                    rows.append((item, nu, word(ctrl), top, int(tol)))
                    break
            else:
                break
        if len(rows) == len(items):
            return nt, rows
    raise ValueError(f'no grid at {item[:2]}')


def header(out, dependencies, ns, extra=''):
    for dep in dependencies:
        print(f'import Stage7CClosure.Sign80{dep}', file=out)
    print(f'\nnamespace {ns}\nopen Phase{extra}\n{OPTS}', file=out)


def render(directory, i, data, knots, nt, rows, fixed):
    _, a, b, *_ = rows[0][0]
    tag = f'{i:03}'
    m = nt-1
    ns = 'Stage7C.Sign80.' + ('Packed' if fixed else 'Lobatto') + '.Band' + tag
    chunks = [rows[k:k+CHUNK] for k in range(0, len(rows), CHUNK)]
    parts = range(len(chunks))
    args = f'{a} {b}' if fixed else f'{a} {b} {m}'
    indices = []
    with (directory/f'Sign80Data{tag}.lean').open('w') as out:
        header(out, ['Charts' if fixed else 'RectWitness'], ns)
        for k, chunk in enumerate(chunks):
            entries, ids = [], []
            for (j, _, _, c, d, top, rem), nu, ctr, level, tol in chunk:
                w = data['witnesses'][j]
                pars = ','.join(str(F(w[key])) for key in ('sd', 'yd', 'ss', 'ys'))
                start = f'⟨{c},⟨{d},{top},{rem}⟩,{pars},\n    '
                l = bisect_right(knots, F(c,2**17))-1
                r = bisect_right(knots, F(a*c,2**48))-1
                if fixed:
                    entries.append(f'  {start}net80% {ctr}⟩')
                    ids.append((l,r))
                else:
                    n = nu-1
                    entries.append(f'  ⟨{start}rectNet% {m} {n} {ctr}⟩,{n},{level},{tol},{l},{r}⟩')
            ty = 'Data' if fixed else 'Tile'
            print(f'def cells{k} : List {ty} := [\n' + ',\n'.join(entries) + ']\n', file=out)
            indices.append(ids)
        print('def cells := ' + ' ++ '.join(f'cells{k}' for k in parts), file=out)
        print(f'\nend {ns}', file=out)
    with (directory/f'Sign80Checks{tag}.lean').open('w') as out:
        header(out, ['Data'+tag], ns)
        for k in parts:
            if fixed:
                print(f'def hints{k} : List (Nat × Nat) := {indices[k]}', file=out)
                check = f'side {args} cells{k} hints{k}'
            else:
                check = f'checks {args} cells{k}'
            print(f'private theorem checked{k} : {check} = true := by decide +kernel\n', file=out)
        if fixed:
            print('def hints := ' + ' ++ '.join(f'hints{k}' for k in parts), file=out)
        check = f'side {args} cells hints' if fixed else f'checks {args} cells'
        join = 'side_append' if fixed else 'checks_append'
        print(f'theorem checked : {check} = true :=\n  ' +
              conjunction(join, [f'checked{k}' for k in parts]), file=out)
        if fixed:
            print(f'theorem budget : Mass.strip (strips[{i}]\'(by decide +kernel)) = true := by decide +kernel', file=out)
        print(f'\nend {ns}', file=out)
    for l in range(nt):
        name = f'{ns}.At{l:02}'
        with (directory/f'Sign80Nodes{tag}{l:02}.lean').open('w') as out:
            deps = ['Data'+tag] if fixed else ['Data'+tag, 'Cached']
            header(out, deps, name, ' Phase.Vector')
            row, mat, arg = ('radial80', 'matrices', 'argT') if fixed else ('packedAt', 'matrixAt', 'axisT')
            print(f'def w : Packed.Row := {row}% {args} {l}', file=out)
            print(f'def v : Matrices := {mat}% {args} {l}', file=out)
            print(f'def t := {arg} {args} {l}', file=out)
            print('def r := rounded (restore t v)\n', file=out)
            pre = '' if fixed else 'Packed.'
            pos = str(l) if fixed else f'{m} {l}'
            batch = 'batch' if fixed else 'fastBatch'
            for claim, check in [('mat','agrees t v'), ('adm','admissible t'), ('y',pre+'screenOK r w')]+[
                    (f'g{j}',f'{pre}rowOK r w {j}') for j in range(8)]+[
                    (f'part{k}',f'{batch} w {pos} cells{k}') for k in parts]:
                print(f'private theorem {claim} : {check} = true := by decide +kernel', file=out)
            print(f'\ntheorem valid : ValidRow {args} cells {l} :=', file=out)
            print('  ⟨v,w,mat,adm,Bool.and_eq_true_iff.mpr ⟨y, Packed.eight g0 g1 g2 g3 g4 g5 g6 g7⟩,',file=out)
            join = 'batch_append' if fixed else 'fast_append'
            merged = conjunction(join, [f'part{k}' for k in parts])
            if not fixed:
                merged = f'batch_of_fast (by decide) ({merged})'
            print('    '+merged+'⟩',file=out)
            print(f'\nend {name}',file=out)
    with (directory/f'Sign80Band{tag}.lean').open('w') as out:
        if i == 125 and fixed:
            print('import Stage7CClosure.PhaseClaims',file=out)
        header(out, ['', 'Checks'+tag]+[f'Nodes{tag}{l:02}' for l in range(nt)], ns, ' Sign')
        if fixed:
            prior = '(band region125.plan.1.1.1).boxes.take 15' if i == 125 else '[]'
            print(f'theorem solved : Solved region{tag} ({prior}) := by',file=out)
            print(f'  refine Packed.complete (ds := cells) outer{tag} (by rfl) budget checked ?_',file=out)
        else:
            print(f'theorem solved : Complete region{tag}.plan := by',file=out)
            print(f'  refine Lobatto.complete (m := {m}) (ps := cells) outer{tag} (by rfl) '
                  '(by decide) (by decide) checked ?_', file=out)
        print('  intro i\n  fin_cases i',file=out)
        for l in range(nt):
            print(f'  · exact At{l:02}.valid',file=out)
        if i == 75 and fixed:
            print('\ntheorem certified : Complete region075.plan := solved (by simp)',file=out)
        if i == 125 and fixed:
            print('''
theorem certified : Complete region125.plan := by
  apply solved
  have h : (band region125.plan.1.1.1).boxes.take 15 = Phase.Vector.completed.drop 2 := by rfl
  rw [h]
  exact fun z hz => Phase.Vector.certified z (List.mem_of_mem_drop hz)''',file=out)
        print(f'\nend {ns}',file=out)


def export(source, bands, directory, *, adaptive=False, plan_only=False):
    ctx.prec = 224
    raw = json.loads((source/'unpol7_stage7.json').read_text())
    names = json.loads((source/'unpol7_index.json').read_text())['witness_files']
    knots = list(map(F, raw['h']['knots']))
    cost = Cost(raw)
    todo = defaultdict(list)
    with tempfile.TemporaryDirectory() as temp:
        inventory(Path(temp))
        for line in (Path(temp)/'remaining_sign_7c11.tsv').read_text().splitlines()[1:]:
            i, *item = map(int, line.split())
            todo[i].append(item)
    for i in bands:
        if not todo[i]:
            raise ValueError(i)
        data = json.loads((source/names[i]).read_text())
        if data['band'] != raw['s']['bands'][i]:
            raise ValueError(f'band {i} mismatch')
        fixed = i in TIMING and not adaptive
        nt, rows = plan(todo[i], data, cost, fixed)
        if not plan_only:
            render(directory, i, data, knots, nt, rows, fixed)
        print(f'band={i} leaves={len(rows)} rows={nt} nodes={nt*sum(r[1] for r in rows)}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('bands', nargs='+', type=int)
    parser.add_argument('--plan-only', action='store_true')
    parser.add_argument('--output', type=Path, default=HERE)
    args = parser.parse_args()
    export(args.source, args.bands, args.output, plan_only=args.plan_only)
