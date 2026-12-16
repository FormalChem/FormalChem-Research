"""Generate signed radial bounds and factored certificates from unpol7_stage7.json."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from bisect import bisect_right
from adaptive_search import amplitudes, setup, plan
from general_generate import f
from pathlib import Path

import general_generate as g
from signed_diagnostic import LAG,Q


def header(*names):
    return ''.join(f'import Stage7CClosure.{x}\n' for x in names)+'''
namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

'''


END = 'end Stage7C.Adaptive\n'


def projected(path):
    n,blocks=g.s.matrices[0]
    src=header('AdaptiveEval')+'def coefficients : Nat → Nat\n'
    for b,(_,gram) in enumerate(blocks):
        values=[sum(gram[r*n+i*7+l+1][h]*LAG[l][k]
                    for l in range(k,7) for r in [0,*range(1,n,7)])
                for i in range(8) for k in range(7) for h in range(2)]
        if max(map(abs,values))>=2**143:
            raise OverflowError('projection')
        code=sum((x+2**143)<<(j*144) for j,x in enumerate(values))
        src+=f'  | {b} => {hex(code)}\n'
    src+='  | _ => 0\n\n'
    for b in range(len(blocks)):
        src+=f'private theorem ok{b} : matchE (coefficients {b}) {b} = true := by decide +kernel\n'
    src+='\ntheorem coefficients_ok : each (fun b => matchE (coefficients b) b) blocksE.length = true := by\n'
    src+='  change each _ '+str(len(blocks))+' = true\n'
    src+='  simp only [each,'+','.join('ok'+str(b) for b in range(len(blocks)))+',Bool.and_true]\n\n'
    (path/'AdaptiveProjection.lean').write_text(src+END)


def projected_y(path):
    n,blocks=g.s.matrices[1]
    src=header('AdaptiveScreen')+'def screening : Nat → Nat\n'
    for b,(_,gram) in enumerate(blocks):
        values=[(gram[i*n+j+1][h] if i else sum(gram[r*n+j+1][h] for r in range(n)))
                for i in range(n) for j in range(14) for h in range(2)]
        if max(map(abs,values))>=2**143:
            raise OverflowError('screening')
        code=sum((x+2**143)<<(j*144) for j,x in enumerate(values))
        src+=f'  | {b} => {hex(code)}\n'
    src+='  | _ => 0\n\n'
    for b in range(len(blocks)):
        src+=f'private theorem ok{b} : matchY (screening {b}) {b} = true := by decide +kernel\n'
    src+='\ntheorem screening_ok : each (fun b => matchY (screening b) b) blocksY.length = true := by\n'
    src+='  change each _ '+str(len(blocks))+' = true\n'
    src+='  simp only [each,'+','.join('ok'+str(b) for b in range(len(blocks)))+',Bool.and_true]\n\n'
    (path/'AdaptiveYData.lean').write_text(src+END)


def prepare_caps(path):
    src=header("AdaptiveProjection")
    for i,(l,h,e) in enumerate([(0,5,230),(38,42,710),(40,42,400),(42,44,400)]):
        src+=f'theorem gauss{i} : checkE coefficients {Q*l//1000} {(Q*h+999)//1000} {e} = true := by decide +kernel\n\n'
    src+=f'theorem screen : checkY {38*Q//1000} {(44*Q+999)//1000} 160 = true := by decide +kernel\n\n'
    (path/'AdaptiveCaps.lean').write_text(src+END)


def wide(path):
    small = [0, 13106, 19251, 24236, 28820, 33229, 37572, 41916, 46344, 50858, 55502, 60213, 64956, 69754, 74692, 79842, 85272, 91019, 97109, 103547, 110349, 117589, 125289, 133577, 142758, 153067, 165064, 170000]
    large = [170000, 173385, 177013, 180942, 185250, 190034, 195373, 201368, 208053, 215561, 224040, 233624, 244388, 256378, 269626, 284251, 300661, 319493, 341773, 369515, 407054, 461986, 546213, 662288, 818626, 1081089, 1599488, 2480607, 4196516, 4600000]
    groups = [('mid', small, 760), ('long', large, 145)]
    items = []
    src = ''
    for (label, xs, bound) in groups:
        src += f'\ntheorem {label} ' + '{t u : ℝ} (ht : 0 < t)\n'
        src += f'    (hl : val ↑({xs[0] * Q // 1000000}:ℕ) ≤ t*u)\n    (hr : t*u ≤ val ↑({xs[-1] * Q // 1000000}:ℕ)) : Ebound t u {bound} := by\n'
        for (j, (a, b)) in enumerate(zip(xs, xs[1:])):
            (lo, hi) = (a * Q // 1000000, b * Q // 1000000)
            name = label + str(j)
            items.append(f'theorem {name} : checkE coefficients {lo} {hi} {bound} = true := by decide +kernel\n\n')
            if j + 2 == len(xs):
                src += f'  exact leadE coefficients_ok {name} ht ⟨hl,hr⟩\n'
            else:
                src += f'  rcases le_total (t*u) (val ↑({hi}:ℕ)) with h|h\n'
                src += f'  · exact leadE coefficients_ok {name} ht ⟨hl,h⟩\n  have hl := h\n'
    items.append(f'theorem origin : checkE coefficients 0 {Q // 1000} 132 = true := by decide +kernel\n\n')
    names = []
    for k in range(0, len(items), 4):
        name = f'AdaptiveRange{k // 4:02}'
        names.append(name)
        (path / (name + '.lean')).write_text(header('AdaptiveProjection') + ''.join(items[k:k + 4]) + END)
    prefix = header('AdaptiveHermite', 'AdaptiveBounds', *names).replace('namespace Stage7C.Adaptive', 'noncomputable section\nnamespace Stage7C.Adaptive')
    src += f'\ntheorem wide {{t u : ℝ}} (ht : 0 < t) (hu : 0 < u)\n    (hr : t*u ≤ val ↑({4600000 * Q // 1000000}:ℕ)) : Ebound t u 760 := by\n  rcases le_total (t*u) (val ↑({170000 * Q // 1000000}:ℕ)) with h|h\n  · exact mid ht (by simpa [val] using (mul_pos ht hu).le) h\n  · exact (long ht h hr).trans (mul_le_mul_of_nonneg_right\n      (by norm_num : ((145:ℕ):ℝ) ≤ ↑(760:ℕ)) (by positivity))\n\n'
    (path / 'AdaptiveWide.lean').write_text(prefix + src + END)

def window_text(i, n, a, b, name):
    vs = amplitudes(i, n, a, b)
    if max(map(abs, vs)) >= 1 << 79:
        raise OverflowError('amplitude')
    word = hex(sum((v + (1 << 79) << 80 * j for (j, v) in enumerate(vs))))
    return f'def {name} : Window table{i:03} := ⟨{a}, {b}, {word}, by decide +kernel⟩\n\n'

def packed_entry(xs, ys):
    """Mirror the central digit intervals, including the 70 rounding units."""
    a = b = 0
    for ((x, y), (u, v)) in zip(xs, ys):
        a += max(x, 0) * max(u, 0) + max(-y, 0) * max(-v, 0) - max(y, 0) * max(-u, 0) - max(-x, 0) * max(v, 0)
        b += max(y, 0) * max(v, 0) + max(-x, 0) * max(-u, 0) - max(x, 0) * max(-v, 0) - max(-y, 0) * max(u, 0)
    return (a // Q - 70, -(-b // Q) + 70)

def coefficients(row):
    """Serialize the two endpoints. The macro expands them into four radix words."""
    values = [(v << 32) + 2 ** 159 for pair in row for v in pair]
    if not all((0 <= v < 2 ** 160 for v in values)):
        raise OverflowError('coefficient')
    return 'coefficients% ' + hex(sum((v << 160 * k for (k, v) in enumerate(values))))

def basis_data(c, d, side, shifts):
    data = g.shifted(c, d, side, shifts)

    def word(i, j):
        values = [x[i][j] + (1 if j else -1) + 2 ** 159 for x in data]
        if not all((0 <= v < 2 ** 160 for v in values)):
            raise OverflowError('radial')
        return hex(sum((v << 160 * l for (l, v) in enumerate(values))))
    return ', '.join((f'({word(k, 0)}, {word(k, 1)})' for k in (0, 1)))

def products_text(c, d, side, shifts, rows, packed):
    data = g.shifted(c, d, side, shifts)

    def value(row, k, j):
        xs = [(x[0] - 1, x[1] + 1) for x in (v[k] for v in data)]
        ys = [f.scale(x, 1 << 32) for x in row]
        z = packed_entry(xs, ys) if packed else f.dot((f.mul(x, y) for (x, y) in zip(xs, ys)))
        (a, b) = f.scale(z, 64 ** j)
        return f'⟨{a - 1}, {b + 1}⟩'
    return '[' + ', '.join((f'({value(row, 0, j)}, {value(row, 1, j)})' for (j, row) in enumerate(rows))) + ']'

def pivot_code(xs):
    return sum((x << 8 * k for (k, x) in enumerate(xs)))

def scaled_line(a, b, c, d, h, idx):
    """Clip the endpoint secant to all intermediate knots above the certified floor."""
    if h == 0:
        return '(0, 0, 1)'
    x, y = a*c >> 17, b*d >> 17
    def value(u):
        i = bisect_right(g.s.knots, u)-1
        if i >= len(g.s.knots)-1:
            return Fraction(0)
        l, r = g.s.knots[i:i+2]
        return Fraction((r-u)*g.s.levels[i]+(u-l)*g.s.levels[i+1], r-l)
    m = (value(y)-value(x))/(y-x)
    start = y if m < 0 else x
    for knot in g.s.points(x, y):
        if knot != start:
            limit = (value(knot)-(h << 32))/(knot-start)
            m = min(0, max(m, limit)) if start == y else min(m, limit)
    return f'({idx}, {m.numerator}, {m.denominator})'


def generate(output, bands, chunk=3):
    """Deduplicate radial enclosures across bands and translations within each band."""
    data = {}
    shared = {}
    for (i, n) in bands.items():
        data[i] = plan(i, n, dt=19 if i == 52 else 16, du=16 if i == 52 else 13)
        if not all(data[i]):
            raise ValueError(i)
        for (row, pieces) in zip(g.cells[i], data[i]):
            c = row[4]
            for (d, h, idx, (p, z, j, right, ts)) in pieces:
                if p:
                    shared.setdefault((c, d, right, p), len(shared))
                c = d

    def radial(k):
        return f'AdaptiveBasis{k // 6:03}'
    for (k, (c, d, side, p)) in enumerate(shared):
        if k % 6 == 0:
            src = header('AdaptiveExecute')
        src += f'def basis{k:04} : Basis := ⟨{c}, {d}, {pivot_code(p)}, {str(side).lower()}, '
        src += basis_data(c, d, side, p) + ', by decide +kernel⟩\n\n'
        if k % 6 == 5 or k == len(shared) - 1:
            (output / (radial(k) + '.lean')).write_text(src + END)
    for (i, n) in bands.items():
        v = f'{i:03}'
        table = 'AdaptiveTable' + v
        (output / (table + '.lean')).write_text(g.table_source(i, n).replace('GeneralGrid', 'AdaptiveExecute').replace('General', 'Adaptive'))
        spans = defaultdict(set)
        counts = Counter()
        for (row, pieces) in zip(g.cells[i], data[i]):
            c = row[4]
            for (d, h, idx, (p, z, j, right, ts)) in pieces:
                if p:
                    counts[p] += 1
                for (l, r, _, rate) in ts:
                    spans[l, r].add(rate)
                c = d
        cols = {}
        for (p, num) in counts.items():
            if num < 2:
                continue
            code = pivot_code(p)
            mod = f'AdaptiveColumns{v}{len(cols):03}'
            name = f'columns{v}_{len(cols):03}'
            cols[p] = (mod, name)
            vals = ',\n  '.join((coefficients(row) for row in g.shift_table(i, n, p)))
            text = header(table, 'AdaptiveDigits')
            text += f'def {name} : Columns table{v} := ⟨{code}, [\n  {vals}], by decide +kernel⟩\n\n'
            (output / (mod + '.lean')).write_text(text + END)
        windows = {}
        for (k, ((l, r), prices)) in enumerate(sorted(spans.items())):
            mod = f'AdaptiveWindows{v}{k:03}'
            name = f'window{v}_{k:03}'
            src = header(table) + window_text(i, n, l, r, name)
            for h, rate in enumerate(sorted(prices)):
                amount, x, y0, c, d = rate
                sub = f'slice{v}_{k:03}_{h}'
                windows[l, r, rate] = (mod, sub)
                if d:
                    fine = f'AdaptiveFine{v}{k:03}{h:03}'
                    windows[l, r, rate] = (fine, sub)
                    text = header(mod)
                    text += f'def {sub} : Slice table{v} := ⟨{name}, 0, 0, {amount}, by decide +kernel, some ⟨{c}, {d}, by decide +kernel⟩⟩\n\n'
                    (output / (fine+'.lean')).write_text(text + END)
                    continue
                src += f'def {sub} : Slice table{v} := ⟨{name}, {max(0, x)}, {y0}, {amount}, by decide +kernel, none⟩\n\n'
            (output / (mod + '.lean')).write_text(src + END)
        (mask, records, legs) = (0, [], [])
        (_, _, A, B, *_) = g.cells[i][0]
        (a, b) = (A << 97, B << 97)
        for (ix, (row, parts)) in enumerate(zip(g.cells[i], data[i]), 1):
            (_, j, _, _, c, _, t, e) = row
            mask += ix << 144 * j
            entries = []
            for (d, h, idx, (p, z, line, side, ts)) in parts:
                idx = scaled_line(a, b, c, d, h, idx)
                key = f'{v}_{len(legs):04}'
                imports = set()
                times = []
                for (l, r, end, rate) in ts:
                    (module, win) = windows[l, r, rate]
                    imports.add(module)
                    times.append(f'({win}, {str(end).lower()})')
                slices = '[' + ', '.join(times) + ']'
                if p:
                    k = shared[c, d, side, p]
                    imports.add(radial(k))
                    col = 'none'
                    if p in cols:
                        (mod, name) = cols[p]
                        imports.add(mod)
                        col = 'some ' + name
                    values = products_text(c, d, side, p, g.shift_table(i, n, p), p in cols)
                    text = f'def task{key} : Job table{v} := ⟨basis{k:04}, {col}, {values}, {h}, {idx}, {z}, {line}, {slices}⟩\n\n'
                    text += f'theorem part{key}_ok : run table{v} {a} {b} {t - e} task{key} = true := by decide +kernel\n\n'
                    entries.append(f'certified part{key}_ok')
                else:
                    text = f'def part{key} : Part table{v} := ({d}, {h}, {idx}, .inr {slices})\n\n'
                    text += f'theorem part{key}_ok : check table{v} {a} {b} {c} {t - e} part{key} = true := by decide +kernel\n\n'
                    entries.append(f'record part{key}_ok')
                legs.append((imports, text))
                c = d
            records.append('[' + ', '.join(entries) + ']')
        imports = []
        for k in range(0, len(legs), chunk):
            name = f'AdaptiveRadial{v}{k // chunk:03}'
            src = header(*sorted(set.union(*(m for (m, _) in legs[k:k + chunk]))))
            src += ''.join((s for (_, s) in legs[k:k + chunk]))
            (output / (name + '.lean')).write_text(src + END)
            imports.append(name)
        text = header('SignedBatch' + v, *imports)
        text += f'def batch{v} : BandProof Signed.signed{v} :=\n'
        text += f'  ⟨table{v}, {a}, {b}, {hex(mask)}, [\n    '
        text += ',\n    '.join(records) + '],\n'
        text += f'    table{v}_ok, by decide +kernel, by decide +kernel,\n'
        text += '    by decide +kernel, by decide +kernel⟩\n\n'
        (output / ('AdaptiveBatch' + v + '.lean')).write_text(text + END)


def aggregate(output,bands):
    vs = [f'{i:03}' for i in sorted(bands)]
    text = header('AdaptiveCover',*('AdaptiveBatch'+v for v in vs))
    text += 'def completed : List Signed.RowPlan := [\n  '+',\n  '.join('Signed.signed'+v for v in vs)+']\n\n'
    for v in vs:
        text += f'private theorem done{v} : Full.Complete Signed.signed{v} :=\n'
        text += f'  complete batch{v} (by decide +kernel)\n\n'
    text += 'theorem all_complete : ∀ x ∈ completed, Full.Complete x :=\n'
    text += ''.join(f'  Full.prepend done{v} (\n' for v in vs)+'  by simp'+')'*len(vs)
    (output/'AdaptiveBatches.lean').write_text(text+'\n\n'+END)



BANDS = {10:12, 11:12, 48:17, 51:17, 54:17, 56:17, 57:17, 55:18, 60:18, 52:17}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--output',type=Path,default=Path('build/stage7c8/generated'))
    parser.add_argument('--bands',type=int,nargs='+',choices=tuple(BANDS),default=tuple(BANDS))
    args=parser.parse_args()
    setup(args.certificate,args.output)
    projected(args.output)
    projected_y(args.output)
    prepare_caps(args.output)
    wide(args.output)
    generate(args.output,{i:BANDS[i] for i in args.bands})
    aggregate(args.output,args.bands)
