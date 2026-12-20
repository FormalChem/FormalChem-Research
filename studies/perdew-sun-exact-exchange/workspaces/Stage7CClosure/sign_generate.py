"""Generate the nonpositive residual chains on the original compact tiling.

Only the extra chains have target zero. Sign.complete checks that the three
earlier masks and these chains cover every cell of the original strip.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import tempfile

import adaptive_generate as writer
import adaptive_search as search
import general_generate as g
from signed_diagnostic import Q

HERE = Path(__file__).resolve().parent
ORDERS = {i: 8 for i in (58, 59, *range(61, 71))}


def bounds(i, a, b, c, d):
    if i <= 64 or i > 70:
        yield g.rate(b), 0, 0, 0, 0
        return
    # The higher-order estimate uses the exact t endpoints and the wide
    # leading estimate only while the scaled radius is at most 4.6.
    t = b/Q
    k = 760 if b*d*10 <= 46*Q*2**17 else 53900
    e = int(k + 47e9*t**2 + 68e15*t**4) + 3
    yield e + int(25700 + 541000000*t), 0, 0, 0, 0
    if i >= 67 and a*1186 > b*1000:
        x = 256*Q
        y = search.cap(a, b, x)
        yield e+y, x, y, 0, 0


def save(out, name, imports, body):
    intro = ''.join(f'import Stage7CClosure.{m}\n' for m in sorted(imports))
    (out / (name+'.lean')).write_text(intro+'''
namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

'''+body+'\nend Stage7C.Sign\n')


def catalog():
    items = {}
    for file in sorted(HERE.glob('AdaptiveBasis[0-9]*.lean')):
        for name, c, d, code, side in re.findall(
                r'def (basis\d+) : Basis := ⟨(\d+), (\d+), (\d+), (true|false),', file.read_text()):
            items[int(c), int(d), int(code), side == 'true'] = file.stem, 'Adaptive.' + name
    return items


def basis_files(out, data):
    known = catalog()
    new = {}
    for i, cells in data.items():
        for row, parts in zip(g.cells[i], cells, strict=True):
            c = row[4]
            for d, _, _, (p, _, _, side, _) in parts:
                key = c, d, writer.pivot_code(p), side
                if p and key not in known:
                    new.setdefault(key, len(new))
                c = d
    groups = defaultdict(str)
    for (c,d,code,side), index in new.items():
        module = f'SignBasis{index//6:03}'
        name = f'radial{index:04}'
        known[c,d,code,side] = module, name
        spec = f'{c} {d} {code} {int(side)}'
        groups[module] += (f'def {name} : Basis := ⟨{c}, {d}, {code}, {str(side).lower()},\n'
                           f'  signBasis% {spec} 0, signBasis% {spec} 1, by decide +kernel⟩\n\n')
    for name, body in groups.items():
        save(out, name, {'SignWitness'}, body)
    return known


def band(out, i, order, data, bases):
    v = f'{i:03}'
    table = 'SignTable'+v
    text = (g.table_source(i, order).replace('GeneralGrid', 'SignWitness')
            .replace('Stage7C.General', 'Stage7C.Sign'))
    extra = f'''open Lean Elab Term in
elab "columns{v}% " code:num : term => columnsExpr table{v} code.getNat

open Lean Elab Term in
elab "values{v}% " b:ident : term => do
  let arg ← elabTerm b (some (Lean.mkConst ``Adaptive.Basis))
  valuesExpr table{v} arg

'''
    (out/(table+'.lean')).write_text(text.replace('end Stage7C.Sign', extra+'end Stage7C.Sign'))
    codes, spans = {}, defaultdict(set)
    for parts in data:
        for _, _, _, (p, _, _, _, ts) in parts:
            if p:
                codes.setdefault(writer.pivot_code(p), len(codes))
            for l, r, _, rate in ts:
                spans[l, r].add(rate)
    cols, groups = {}, defaultdict(str)
    for code, j in codes.items():
        mod = f'SignColumns{v}{j//4:03}'
        name = f'columns{v}_{j:03}'
        cols[code] = mod, name
        groups[mod] += (f'def {name} : Columns table{v} := '
                        f'⟨{code}, columns{v}% {code}, by decide +kernel⟩\n\n')
    for mod, body in groups.items():
        save(out, mod, {table}, body)
    windows = {}
    for j, ((l,r), rates) in enumerate(sorted(spans.items())):
        mod = f'SignWindows{v}{j:03}'
        name = f'window{v}_{j:03}'
        body = writer.window_text(i, order, l, r, name).replace(': Window ', ': Adaptive.Window ')
        for n, rate in enumerate(sorted(rates)):
            amount, x, y, _, _ = rate
            item = f'slice{v}_{j:03}_{n}'
            windows[l, r, rate] = mod, item
            body += (f'def {item} : Slice table{v} := '
                     f'⟨{name}, {x}, {y}, {amount}, by decide +kernel, none⟩\n\n')
        save(out, mod, {table}, body)
    a,b = [x<<97 for x in g.cells[i][0][2:4]]
    mask, records, jobs = 0, [], []
    for index, (row, parts) in enumerate(zip(g.cells[i], data, strict=True), 1):
        j, c = row[1], row[4]
        mask += index << (144*j)
        entries = []
        for d,h,_,(p,z,line,side,ts) in parts:
            assert not h
            key = f'{v}_{len(jobs):04}'
            deps, time = set(), []
            for l,r,end,rate in ts:
                mod,win = windows[l,r,rate]
                deps.add(mod)
                time.append(f'({win}, {str(end).lower()})')
            slices = '['+', '.join(time)+']'
            if p:
                code = writer.pivot_code(p)
                mod, name = bases[c,d,code,side]
                colmod, col = cols[code]
                deps.update([mod,colmod])
                body = (f'def job{key} : Job table{v} :=\n'
                        f'  ⟨{name}, some {col}, values{v}% {name}, 0, (0,0,1), {z}, {line}, {slices}⟩\n'
                        f'theorem ok{key} : run table{v} {a} {b} 0 job{key} = true := by decide +kernel\n\n')
                entries.append('certified ok'+key)
            else:
                body = (f'def part{key} : Part table{v} := ({d}, 0, (0,0,1), .inr {slices})\n'
                        f'theorem ok{key} : check table{v} {a} {b} {c} 0 part{key} = true := by decide +kernel\n\n')
                entries.append('record ok'+key)
            jobs.append((deps,body))
            c=d
        records.append('['+', '.join(entries)+']')
    imports = {'SignGrid','SignedBatch'+v}
    for j in range(0,len(jobs),6):
        mod = f'SignRadial{v}{j//6:03}'
        imports.add(mod)
        block = jobs[j:j+6]
        save(out, mod, set.union(*(m for m,_ in block)), ''.join(s for _,s in block))
    body = (f'def batch{v} : Proof Signed.signed{v} :=\n'
            f'  ⟨table{v}, {a}, {b}, {hex(mask)}, [\n    ' + ',\n    '.join(records) + '],\n'
            f'    table{v}_ok, by decide +kernel, by decide +kernel,\n'
            '    by decide +kernel, by decide +kernel⟩\n')
    save(out, 'SignBatch'+v, imports, body)


def aggregate(out, orders):
    vs = [f'{i:03}' for i in orders]
    names = ',\n  '.join('Signed.signed'+v for v in vs)
    body = f'def completed : List Signed.RowPlan := [\n  {names}]\n\n'
    body += '''private theorem prepend {p : Signed.RowPlan} {xs : List Signed.RowPlan}
    (h : Complete p) (hs : ∀ y ∈ xs, Complete y) : ∀ y ∈ p::xs, Complete y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hs _ hy

'''
    for v in vs:
        body += (f'theorem done{v} : Complete Signed.signed{v} :=\n'
                 f'  complete batch{v} (by decide +kernel)\n\n')
    body += 'theorem all_complete : ∀ x ∈ completed, Complete x :=\n'
    body += ''.join(f'  prepend done{v} (\n' for v in vs)+'  by simp'+')'*len(vs)+'\n'
    save(out, 'SignBatches', {'SignCover', *('SignBatch'+v for v in vs)}, body)


def outer_cut(i, rows):
    """Search outward from the last pending cell using the 352-bit majorant."""
    f = g.f

    def time(a, b, c, depth):
        e, ys, yp = f.abscost(i, a, b, c)
        u = c << 335
        uu = f.dn(u, u)
        for p, v, w in zip(f.pN, f.pref, f.contact_weights, strict=True):
            e += f.up(w, f.up(v, f.taper(f.dn(p, uu)//2)))
        for j, y in enumerate(f.yN):
            ys += f.up(f.pair_weights[15*(j+1)], f.up(f.div(f.up(y, y), f.pi4),
                                                     f.taper(f.dn(y, u))))
        cost = f.div(e + f.div(ys, u) + yp, a << 224)
        if (2**17/c + 2*cost/2**352) < .7279*(1+a/Q):
            return [b >> 85]
        if depth:
            mid = (a+b)//2
            left = time(a, mid, c, depth-1)
            if left and (right := time(mid, b, c, depth-1)):
                return left + right
        return None

    cut = None
    for _, _, a, b, c, _, _, _ in reversed(rows):
        if not c or not (times := time(a << 97, b << 97, c, 4)):
            break
        cut = c, times
    if cut is None:
        raise ValueError(f'no exterior cut on band {i}')
    return cut


def exterior(out, cuts, extras):
    region_names, modules = [], set()
    for index, (i, (c, times)) in enumerate(cuts.items()):
        if index % 5 == 0:
            deps = {'SignTailGrid'}
            body = ''
        v = f'{i:03}'
        deps.add('SignedBatch'+v)
        proof = 'none'
        if i in extras:
            deps.add('SignBatch'+v)
            proof = 'some batch'+v
        name = 'region'+v
        region_names.append(name)
        body += (f'def {name} : Region := ⟨Signed.signed{v}, {c}, {times}, {proof}⟩\n'
                 f'theorem outer{v} : {name}.check = true := by decide +kernel\n\n')
        if index % 5 == 4 or index+1 == len(cuts):
            mod = f'SignExterior{index//5:02}'
            save(out, mod, deps, body)
            modules.add(mod)
    body = 'def regions : List Region := [\n  '+',\n  '.join(region_names)+']\n\n'
    body += 'theorem regions_ok : regions.all Region.check = true :=\n'
    body += ''.join(f'  checked_cons outer{i:03} (\n' for i in cuts)+'  rfl'+')'*len(cuts)+'\n'
    save(out, 'SignRegions', modules, body)


def emit(certificate, output, orders):
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as work:
        search.setup(certificate, Path(work))
        data = {}
        for i,n in orders.items():
            data[i] = search.plan(i, n, dt=7, du=10, bounds=bounds, sign_only=True)
            if not all(data[i]):
                raise ValueError(f'incomplete strip {i}')
        cuts = {i: outer_cut(i, g.cells[i]) for i in range(71, 133)}
        extras = {}
        for i, (cut, _) in cuts.items():
            if i > 80:
                continue
            hits = [(row, parts) for row in g.cells[i] if row[4] < cut and
                    (parts := search.search(row, 8, dt=1, du=2, bounds=bounds, sign_only=True))]
            if hits:
                extras[i] = 8
                g.cells[i], data[i] = map(list, zip(*hits))
            print('additional', i, len(hits))
        bases = basis_files(output, data)
        for i,n in (orders | extras).items():
            band(output, i, n, data[i], bases)
        aggregate(output, orders)
        exterior(output, cuts, extras)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/sign'))
    args = parser.parse_args()
    emit(args.certificate, args.output, ORDERS)
