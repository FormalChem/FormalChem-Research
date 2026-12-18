"""Generate integer inputs for timing the last arithmetic stage of each uniform certificate."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2] / "evidence/RefinedBMV"
sys.path[:0] = [str(PROJECT / 'all_n_cubic_complete'), str(PROJECT / 'all_n_cubic_v3'),
                str(HERE / '.olean_alln' / 'python'), str(PROJECT / 'assault_e55_4spec_corner' / '.deps')]
from finite_form import interior_square
import taylor_certificate as tc
from interior_taylor import axis_bound

OUT = HERE / '.olean_alln'
SCALE = 2**96
AXIS_RATIOS = {}
HEADER = '''import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace RefinedBMV.AllNCubic.Sample
'''

def ints(xs):
    return '[' + ','.join(str(int(x)) for x in xs) + ']'

def box(poly):
    # These are all in the uncovered box recorded by verify_all_n.
    result = json.loads((PROJECT / 'all_n_cubic_complete/all_n_result.json').read_text())['interior']
    cut_b = {row[0]:row[1] for row in result['beta_strip']['row_records']}
    cut_q = {row[0]:row[1] for row in result['q_strip']['row_records']}
    pairs = [(k,l) for k in range(18,28) for l in range(13,23)
             if k+l>=31 and l<cut_b[k] and k<cut_q[l]]
    assert len(pairs)==100
    bases,targets,entries,degree = tc.coefficient_table(poly,36)
    bs = list(tc.axis_jets(bases,21,36,range(18,28),32,2**192))
    qs = list(tc.axis_jets(targets,4,36,range(13,23),32,2**192))
    mt = sum(sum(map(abs,a)) for a in entries.values())
    packing = tc.Packing(max(j.mass for row in bs for j in row)*mt*max(j.mass for row in qs for j in row))
    table,mass = tc.table_matrices(bases,targets,entries,packing)
    bp,bm,be = tc.row_matrices(bs,packing)
    qp,qm,qe = (m.transpose() for m in tc.row_matrices(qs,packing))
    polys = (bp*table)*qp
    errors = (be*mass)*qm+(bm*mass)*qe
    with (OUT/'BoxSample.lean').open('w') as f:
        f.write(HEADER)
        f.write('''private def power (p : List Int) : Int :=
  p.head! + (p.tail.map (min 0)).sum
private def fact (n : Nat) := (List.range n).foldl (fun a i => a*(i+1)) 1
private def bernstein (p : List Int) (err : Int) : Bool := Id.run do
  let d := p.length-1
  let den : Int := fact d
  for i in List.range (d+1) do
    let mut z : Int := 0
    for j in List.range (i+1) do
      z := z + p[j]! * (fact (d-j):Int) * (den / (fact (i-j):Int)) * (fact i:Int)
    if z ≤ err * den^2 then return false
  return true
''')
        for k,l in pairs:
            p=packing.unpack(polys[k-18,l-13],2*32+degree+1)
            while len(p)>1 and p[-1]==0:p.pop()
            err=int(errors[k-18,l-13])
            method='power' if tc.power_bounds(p)[0]>err else 'bernstein'
            if method=='bernstein':assert tc.bernstein_bounds(p)[0]>err
            f.write(f'private def p{k}_{l} : List Int := {ints(p)}\n')
            check=f'power p{k}_{l} > {err}' if method=='power' else f'bernstein p{k}_{l} {err} = true'
            f.write(f'set_option profiler true in\ntheorem box{k}_{l} : {check} := by decide +kernel\n')
        f.write('end RefinedBMV.AllNCubic.Sample\n')
    print('box inputs',len(pairs),flush=True)

def strip(poly):
    result=json.loads((PROJECT/'all_n_cubic_complete/all_n_result.json').read_text())['interior']
    rec={k:(order,mode) for k,order,_charge,mode in result['beta_strip']['row_records']}
    b,q,entries,d=tc.coefficient_table(tc.q_chart(poly),36)
    jets=list(tc.axis_jets(b,21,36,range(18,28),32,2**192))
    packing=tc.Packing(max(sum(map(abs,v)) for v in entries.values())*max(v.mass for row in jets for v in row)*len(b))
    table,mass=tc.table_matrices(b,q,entries,packing)
    vals,_,err=tc.row_matrices(jets,packing)
    vals,err=vals*table,err*mass
    anchor=(0,0,6)
    with (OUT/'StripSample.lean').open('w') as f:
        f.write(HEADER)
        f.write('''private def charge (qs : List (Int × Int)) : Int :=
  qs.foldl (fun s p => s + max 0 (-p.1) * p.2) 0
''')
        for i,k in enumerate(range(18,28)):
            order,mode=rec[k]
            coeff=[packing.unpack(vals[i,j],32+d+1) for j in range(len(q))]
            if mode=='coupled_bernstein':ctrl=[tc.bernstein_controls(p)[0] for p in coeff]
            else:ctrl=[[getattr(tc,mode)(p)[0]] for p in coeff]
            ctrl=[[v-int(err[i,j]) for v in row] for j,row in enumerate(ctrl)]
            leader=ctrl[q.index(anchor)]
            costs=[]
            for basis,row in zip(q,ctrl):
                if min(row)>=0:continue
                ratio=axis_bound(order,Fraction(1,36),4,anchor,basis)
                assert ratio is not None
                ceiled=tc.ceil_div(SCALE*ratio.numerator,ratio.denominator)
                AXIS_RATIOS[order,4,anchor,basis]=ceiled
                costs.append((row,ceiled))
            for col,cap in enumerate(leader):
                xs=[(row[col],cost) for row,cost in costs if row[col]<0]
                assert sum(-a*b for a,b in xs)<SCALE*cap
                data='['+','.join(f'({a},{b})' for a,b in xs)+']'
                f.write(f'private def c{k}_{col} : List (Int × Int) := {data}\n')
                f.write(f'set_option profiler true in\ntheorem strip{k}_{col} : charge c{k}_{col} < {SCALE} * {cap} := by decide +kernel\n')
        f.write('end RefinedBMV.AllNCubic.Sample\n')
    print('strip input rows',10,flush=True)

def rectangle(poly):
    anchors=[(k,c) for k,c in sorted(poly.items()) if k[:2]==(-2,0) and k[-1]==0 and c>0]
    @cache
    def rounded(order,shift,a,b):
        r=axis_bound(order,Fraction(1,36),shift,a,b)
        return None if r is None else tc.ceil_div(SCALE*r.numerator,r.denominator)
    rows=[]
    for key,c in poly.items():
        if c>=0:continue
        b,q,e=tc.axis_labels(key)
        costs=[]
        for index,(akey,d) in enumerate(anchors):
            ba,qa,_=tc.axis_labels(akey)
            x,y=rounded(480,21,ba,b),rounded(115,4,qa,q)
            if x is None or y is None:continue
            w=-c/(d*36**e*SCALE) if isinstance(c,Fraction) else Fraction(-c)/(d*36**e*SCALE)
            cost=tc.ceil_div(w.numerator*x*y,w.denominator)
            costs.append((cost,index,w,x,y))
        rows.append((sorted(costs),b,q))
    blocks=[[] for _ in anchors]
    cap=[0]*len(anchors)
    for opts,b,q in sorted(rows,key=lambda o:o[0][0][0],reverse=True):
        cost,i,w,x,y=min(opts,key=lambda o:(cap[o[1]]+o[0],o[0],o[1]))
        ba,qa,_=tc.axis_labels(anchors[i][0])
        AXIS_RATIOS[480,21,ba,b]=x
        AXIS_RATIOS[115,4,qa,q]=y
        blocks[i].append((w.numerator*x*y,w.denominator))
        cap[i]+=cost
    expected=json.loads((PROJECT/'all_n_cubic_complete/all_n_result.json').read_text())['interior']['rectangle']
    assert cap==[v['charge_numerator'] for v in expected['anchor_charges']]
    # Bound source-file size and evaluator memory. Export capacity per block and prove their sum.
    with (OUT/'RectangleSample.lean').open('w') as f:
        f.write(HEADER)
        f.write('''private def total (ps : List (Nat × Nat)) : Nat :=
  ps.foldl (fun a p => a + (p.1 + p.2-1)/p.2) 0
''')
        for i,block in enumerate(blocks):
            names=[]
            for j in range(0,len(block),128):
                part=block[j:j+128]
                name=f'c{i}_{j}'
                names.append(name)
                val=sum(tc.ceil_div(a,b) for a,b in part)
                f.write(f'private def {name} : Nat := total ['+','.join(f'({a},{b})' for a,b in part)+']\n')
                f.write(f'private theorem h{name} : {name} = {val} := by decide +kernel\n')
            f.write(f'theorem rectangle{i} : '+' + '.join(names)+f' < {SCALE} := by\n  rw ['+', '.join('h'+n for n in names)+']\n  decide +kernel\n')
        f.write('end RefinedBMV.AllNCubic.Sample\n')
    source=(OUT/'RectangleSample.lean').read_text()
    rows=source.splitlines(keepends=True)
    start=next(i for i,line in enumerate(rows) if line.startswith('private def c0_'))
    end=start
    for i in range(len(anchors)):
        finish=next(j for j in range(end,len(rows)) if rows[j].startswith(f'theorem rectangle{i} '))
        body=rows[end:finish+3]
        (OUT/f'RectangleAnchor{i}.lean').write_text(''.join(rows[:start]+body+[rows[-1]]))
        end=finish+3
    i=8
    rows=(OUT/f'RectangleAnchor{i}.lean').read_text().splitlines(keepends=True)
    first=next(j for j,line in enumerate(rows) if line.startswith(f'private def c{i}_'))
    last=next(j for j,line in enumerate(rows) if line.startswith(f'theorem rectangle{i} '))
    pairs=list(zip(rows[first:last:2],rows[first+1:last:2]))
    modules=[]; names=[]
    for off in range(0,len(pairs),24):
        module=f'RectangleGroup{off//24}'
        group=pairs[off:off+24]
        terms=[line1.split()[2] for line1,line2 in group]
        name=f'share{off//24}'
        val=sum(int(re.search(r' = (\d+) :=',line2)[1]) for line1,line2 in group)
        lines=rows[:first]+[line for pair in group for line in pair]
        lines.append(f'def {name} := ' + ' + '.join(terms)+'\n')
        lines.append(f'theorem {name}_eq : {name} = {val} := by\n  unfold {name}\n  rw [' + ','.join('h'+t for t in terms)+']\n' + '  <;> decide +kernel\n')
        (OUT/f'{module}.lean').write_text(''.join(lines+[rows[-1]]))
        modules.append(module);names.append(name)
    (OUT/'RectangleTotal.lean').write_text('\n'.join('import '+m for m in modules)+'\nnamespace RefinedBMV.AllNCubic.Sample\ntheorem rectangle8 : '+' + '.join(names)+' < 2^96 := by\n  rw ['+','.join(x+'_eq' for x in names)+']\n  decide +kernel\nend RefinedBMV.AllNCubic.Sample\n')
    print('rectangle terms',sum(map(len,blocks)),'anchors',len(cap),flush=True)

def write_axes():
    rows=sorted(AXIS_RATIOS.items())
    for start in range(0,len(rows),64):
        batch=rows[start:start+64]
        with (OUT/f'UniformAxis{start//64}.lean').open('w') as f:
            f.write('import UniformKernelProbe\nnamespace RefinedBMV.AllNCubic.UniformProbe\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n')
            def axis(a):
                return '⟨'+','.join(map(str,a))+'⟩'
            vals=[f'⟨{k},{s},{axis(a)},{axis(b)},{v}⟩' for (k,s,a,b),v in batch]
            f.write('private def inputs : List Witness := ['+','.join(vals)+']\n')
            f.write(f'set_option profiler true in\ntheorem axis{start//64} : inputs.all check = true := by decide +kernel\nend RefinedBMV.AllNCubic.UniformProbe\n')
    print('distinct axis ratios',len(rows),flush=True)

def write_ordered():
    for n in (1,2,3,6,8,10,14):
        (OUT/f'Ordered{n}.lean').write_text(
            'import OrderedKernelProbe\nset_option maxRecDepth 100000\n'
            'set_option maxHeartbeats 0\nset_option exponentiation.threshold 200000000\n'
            'set_option profiler true in\n'
            f'theorem ordered{n} : RefinedBMV.AllNCubic.Probe.orderedCheck {n} = true := by decide +kernel\n')

if __name__=='__main__':
    OUT.mkdir(exist_ok=True)
    write_ordered()
    poly=interior_square()
    box(poly)
    strip(poly)
    rectangle(poly)
    write_axes()
