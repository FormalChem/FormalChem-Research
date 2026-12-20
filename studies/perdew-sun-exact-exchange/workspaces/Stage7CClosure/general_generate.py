"""Centered radial polynomials and signed log-time enclosures for Stage 7C-7."""
import argparse
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
from time import monotonic

import factored_generate as f
import full_diagnostic as d
import signed_diagnostic as s
from full_inventory import export
from signed_diagnostic import Q, ZERO, ONE, add, mul
from factored_generate import point, sub, scale, dot, divide


def initialize(certificate, output):
    global cells, projection
    f.initialize(certificate, output)
    export(output)
    cells = defaultdict(list)
    for line in (output/'remaining_7c6.tsv').read_text().splitlines()[1:]:
        row = tuple(map(int, line.split()))
        cells[row[0]].append(row)
    projection = d.projections()[8:]


@lru_cache(500)
def shift_table(i, n, pivots):
    def adj(row, j, r):
        if not r:
            return row[7*j:7*j+7]
        return [dot(scale(row[7*j+l], r**(l-k)*comb(l,k)) for l in range(k,7))
                for k in range(7)]
    return [sum((adj(row,j,r) for j,r in enumerate(pivots)), []) + row[len(pivots)*7:]
            for row in f.table(i,n)[2]]


@lru_cache(4096)
def shifted(c, d, right, pivots):
    u = (c << 111, d << 111)
    U = (point(u[right]), ONE, u)
    values = []
    for p,v,r in zip(s.ps, f.pr, pivots):
        x = f.jet_scale(f.jet_mul(U,U),p)
        h = f.jet_decay(f.jet_scale(x,point(Q//2)))
        z = f.constant(ONE)
        X = f.jet_add(x,f.constant(point(-r*Q)))
        for k in range(7):
            values.append(f.jet_scale(f.jet_mul(f.jet_mul(f.jet_mul(U,z),h),h),v))
            z = f.jet_mul(z,X)
    return values + f.radial(c,d,right)[7*len(pivots):]


def centers(c,d):
    def pivot(p):
        x = (p*(c+d)**2 + (1<<163)) >> 164
        return x if x <= 20 else 0
    return tuple(pivot(p) for p,_ in s.ps[:3])


@lru_cache(32)
def yukawa(i,n):
    m,r,_ = f.table(i,n)
    def series(row):
        terms = []
        err = 0
        for k,x,y in row:
            c,z = d.phase(m,k)
            terms.append((k,add(scale(c,x),scale(z,y)),sub(scale(c,y),scale(z,x))))
            err += (abs(x)+abs(y))*k**n
        e = err*r**n*2*Q//(2**174*Q**n*factorial(n))+2**20
        out = []
        for j in range(n):
            a = divide(dot(scale(v[j%2], k**j) for k,*v in terms),factorial(j)<<174)
            out.append(f.negate(a) if j%4>=2 else a)
        out[0] = add(out[0],(-e,e))
        return out
    return [series(row) for row in projection]


@lru_cache(1024)
def amplitudes(i,n,a,b):
    X = f.delta(f.table(i,n)[0],a,b)
    ans = []
    for row in yukawa(i,n):
        z = ZERO
        for p in reversed(row):
            z = add(p,mul(z,X))
        ans.append(z[1]*1000//((12564 if z[1]>=0 else 12568)<<80)+3)
    return ans


@lru_cache(4096)
def edges(c,d):
    e = [ZERO]+[sub(ONE,f.exp60((r*c>>17,r*d>>17))) for r,_ in s.ys]+[ONE]
    return [sub(y,x) for x,y in zip(e,e[1:])]


def rate(b):
    s = 20000*b*b
    return 79602 + 541000000*b//Q + (400000000*s*Q**2+24000000000*s*s)//Q**4


def price(a,b,c,d):
    lo,hi = a*c >> 17, b*d >> 17
    return min(s.price(x) for x in s.points(lo,hi)) >> 32, bisect_right(s.knots,lo)-1


def charge(i,n,a,b,c,d,h):
    y = divide(dot(scale(x,v) for x,v in zip(edges(c,d),amplitudes(i,n,a,b))),1<<48)
    T = a,b
    tt = mul(T,T)
    z = add(y,scale(mul(T,point(d<<111)),rate(b)))
    return mul(tt,sub(z,mul(tt,point(h<<31))))[1]


TAIL = 1024 << 17


def search(row,n,dt=7,du=9):
    i,j,A,B,C,D,t,e = row
    a,b = A<<97,B<<97
    m = f.table(i,n)[0]
    q = (t-e)<<28

    def piece(c,d,depth):
        if c < TAIL < d:
            l,r = piece(c,TAIL,depth),piece(TAIL,d,depth)
            return l+r if l and r else None
        h,idx = price(a,b,c,d)
        if c >= TAIL:
            k = charge(i,n,a,b,c,d,h)
            T = a,b
            bias = mul(T,sub(ONE,mul(mul(point(s.alpha),add(ONE,T)),point(c<<111))))
            if mul(mul(T,T),add(bias,point(2*k)))[1] <= -q:
                return [(d,h,idx,None)]
            return None
        pivots = centers(c,d)
        rows = shift_table(i,n,pivots)
        right = s.price(c<<111)>s.price(d<<111)
        for side in [right,not right]:
            basis = shifted(c,d,side,pivots)
            z = f.linefloor(a,b,c,d,side,m,rows,basis)
            if z<=0:
                continue
            base = f.contracted(rows,basis,0)
            v = d if side else c
            def recur(l,r,depth):
                k = charge(i,n,l,r,c,d,h)
                hi,end = f.time_bound(m,l,r,base,v,k)
                if hi + q <= z<<8:
                    return [(l,r,end)]
                if not depth:
                    return None
                x = (l+r)//2
                left = recur(l,x,depth-1)
                if left:
                    second = recur(x,r,depth-1)
                    if second:
                        return left+second
            ts = recur(a,b,dt)
            if ts:
                return [(d,h,idx,(pivots,z,bisect_right(s.knots,c<<111)-1,side,ts))]
        if depth and d>c+1:
            x = (c+d)//2
            pair = [(c,x),(x,d)]
            if right:
                pair.reverse()
            l = piece(*pair[0],depth-1)
            if l:
                r = piece(*pair[1],depth-1)
                if r:
                    return r+l if right else l+r
    return piece(C,D,du)


def plan(i,n,**opts):
    start = monotonic()
    data = [search(row,n,**opts) for row in cells[i]]
    misses = [row[1] for row,slices in zip(cells[i],data) if not slices]
    pieces = [v for slices in data if slices for *_,v in slices if v]
    times = [r[:2] for p in pieces for r in p[-1]]
    print(i,n,len(data),len(pieces),len(times),len(set(times)),misses,round(monotonic()-start,2),flush=True)
    return data


def cache_text(data, rows):
    def word(i,j):
        entries = [r[i][j] + (1 if j else -1) for r in data]
        if max(map(abs,entries)) >= 1<<159:
            raise OverflowError('basis overflow')
        return hex(sum((k+(1<<159)) << (160*l) for l,k in enumerate(entries)))

    def ctr(row,k,j):
        z = dot(mul(scale(x,1<<32),(v[k][0]-1,v[k][1]+1)) for x,v in zip(row,data))
        a,b = scale(z,64**j)
        return f'⟨{a-1}, {b+1}⟩'

    ps = ', '.join(f'({ctr(row,0,j)}, {ctr(row,1,j)})' for j,row in enumerate(rows))
    return f'⟨({word(0,0)}, {word(0,1)}), ({word(1,0)}, {word(1,1)}), [{ps}]⟩'


def header(*names):
    return ''.join(f'import Stage7CClosure.{x}\n' for x in names)+'''
namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

'''


END = 'end Stage7C.General\n'


def table_source(i,n):
    return (f.grouped(i,n,step=2)
            .replace('Stage7CClosure.FactoredEval','Stage7CClosure.GeneralGrid')
            .replace('namespace Stage7C.Factored','namespace Stage7C.General\nopen Factored')
            .replace('end Stage7C.Factored','end Stage7C.General'))


def window_text(i,n,a,b,name):
    vs = amplitudes(i,n,a,b)
    if max(map(abs,vs)) >= 1<<79:
        raise OverflowError('amplitude overflow')
    word = hex(sum((v+(1<<79)) << (80*j) for j,v in enumerate(vs)))
    return f'def {name} : Window table{i:03} := ⟨{a}, {b}, {word}, by decide +kernel⟩\n\n'


def render(i,n,key,c,q,part,windows,expected=True):
    r,h,idx,v = part
    w = f'table{i:03}'
    _,_,A,B,*_ = cells[i][0]
    a,b = A<<97,B<<97
    text = ''
    if v is None:
        content = f'.inr ({windows[a,b]}, {rate(b)})'
    else:
        shifts,z,j,right,ts = v
        code = sum(x << (8*k) for k,x in enumerate(shifts))
        cache = cache_text(shifted(c,r,right,shifts),shift_table(i,n,shifts))
        text += f'private def cache{key} : Cache := {cache}\n\n'
        slices = ', '.join(f'({windows[l,t]}, {rate(t)}, {str(end).lower()})' for l,t,end in ts)
        content = f'.inl ({code}, {z}, {j}, {str(right).lower()}, cache{key}, [{slices}])'
    text += f'def part{key} : Part {w} := ({r}, {h}, {idx}, {content})\n\n'
    text += f'theorem part{key}_ok : check {w} {a} {b} {c} {q} part{key} = {str(expected).lower()} := by\n'
    return text + '  decide +kernel\n\n'


def band(i, output, n, chunk=4):
    v = f'{i:03}'
    table = 'GeneralTable'+v
    window = 'GeneralWindows'+v
    data = plan(i,n,dt=10,du=11)
    if not all(data):
        raise ValueError(f'band {i} has unresolved cells')
    _,_,A,B,*_ = cells[i][0]
    a,b = A<<97,B<<97
    spans = {(a,b)}
    for parts in data:
        for *_,local in parts:
            if local:
                spans.update(pair[:2] for pair in local[-1])
    windows = {key:f'window{v}_{k:03}' for k,key in enumerate(sorted(spans))}
    (output/(table+'.lean')).write_text(table_source(i,n))
    sources = []
    items = list(windows.items())
    for k in range(0,len(items),4):
        mod = f'{window}{k//4:03}'
        src = header(table)+''.join(window_text(i,n,x,y,name) for (x,y),name in items[k:k+4])
        (output/(mod+'.lean')).write_text(src+END)
        sources.append(mod)
    mask,records,legs = 0,[],[]
    for ix,(row,parts) in enumerate(zip(cells[i],data),1):
        _,j,_,_,c,_,t,e = row
        mask += ix<<(144*j)
        entries = []
        for part in parts:
            key = f'{v}_{len(legs):04}'
            legs.append(render(i,n,key,c,t-e,part,windows))
            entries.append(f'record part{key}_ok')
            c = part[0]
        records.append('['+', '.join(entries)+']')
    imports = []
    for offset in range(0,len(legs),chunk):
        name = f'GeneralRadial{v}{offset//chunk:03}'
        (output/(name+'.lean')).write_text(header(*sources)+''.join(legs[offset:offset+chunk])+END)
        imports.append(name)
    text = header('SignedBatch'+v,*imports)
    text += f'def batch{v} : BandProof Signed.signed{v} :=\n'
    text += f'  ⟨table{v}, {a}, {b}, {hex(mask)}, [\n    '
    text += ',\n    '.join(records)+'],\n'
    text += f'    table{v}_ok, by decide +kernel, by decide +kernel,\n'
    text += '    by decide +kernel, by decide +kernel⟩\n\n'
    (output/('GeneralBatch'+v+'.lean')).write_text(text+END)


def aggregate(output,bands):
    vs = [f'{i:03}' for i in sorted(bands)]
    text = header('GeneralCover',*('GeneralBatch'+v for v in vs))
    text += 'def completed : List Signed.RowPlan := [\n  '+',\n  '.join('Signed.signed'+v for v in vs)+']\n\n'
    for v in vs:
        text += f'private theorem done{v} : Full.Complete Signed.signed{v} :=\n'
        text += f'  complete batch{v} (by decide +kernel)\n\n'
    text += 'theorem all_complete : ∀ x ∈ completed, Full.Complete x :=\n'
    text += ''.join(f'  Full.prepend done{v} (\n' for v in vs)+'  by simp'+')'*len(vs)
    (output/'GeneralBatches.lean').write_text(text+'\n\n'+END)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--output',type=Path,default=Path('build/stage7c7/generated'))
    parser.add_argument('--bands',type=int,nargs='+',default=[23,24,33,37,40,41,43,44,45,46,47,49,50,53])
    parser.add_argument('--degree',type=int,default=17)
    parser.add_argument('--chunk',type=int,default=4)
    args = parser.parse_args()
    initialize(args.certificate,args.output)
    for i in args.bands:
        band(i,args.output,args.degree,args.chunk)
    aggregate(args.output,args.bands)
