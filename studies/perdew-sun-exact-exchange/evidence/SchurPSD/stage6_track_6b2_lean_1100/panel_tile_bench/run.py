"""Replay one interior box using shared analytic charges and no DCT nodes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import *
sys.path.insert(0,str(PROBE))
from compress import loose
from fractions import Fraction as Rat

D=T/'panel_tile_bench'
R=1<<64
def fixed(x):
    v=Rat(x)*R
    if v.denominator!=1: raise ArithmeticError('not dyadic at chosen scale')
    return int(v)

def array(xs):
    if isinstance(xs,list):
        return '['+(',\n' if isinstance(xs[0],list) else ',').join(map(array,xs))+']'
    return hex(xs)

def generate():
    z=loose()
    # Exact endpoints of closed panel 1991 in the sorted loose export.
    box=['0x1.8e45e1df3b029p-1','0x1.f1d75a5709c34p-1',
         '0x1.8af75273db44dp+5','0x1.edb52710d2161p+5']
    export=PROBE/'.work/loose.panels'
    total=2064
    if export.exists():
        boxes=sorted(tuple(map(float.fromhex,line.split()[2:6])) for line in
                     export.read_text().splitlines() if line.startswith('panel '))
        if len(boxes)!=total or list(map(float.hex,boxes[1991]))!=box:
            raise ValueError('panel export changed')
    a,b,c,h=[fixed(float.fromhex(x)) for x in box]
    widths=list(map(fixed,z['p']))
    rates=list(map(fixed,z['y']))
    pmin=min(widths)
    ymax=max(rates)
    m=pmin*a*a*c*c//(R**3*(R*R+a*a))
    alpha=fixed(z['alpha'])
    if any(Rat(x) for b0 in z['blocks'] for row in b0['imag'] for x in row):
        raise ValueError('real blocks required')
    if list(map(Rat,z['orders']))!=[0,1,2]: raise ValueError('Laguerre orders')
    gaussian=[]
    yukawa=[]
    for block in z['blocks']:
        vs=[[abs(fixed(x)) for x in row] for row in block['factors']]
        if block['kind']=='E': gaussian.append(vs)
        elif block['kind']=='Y': yukawa.extend(vs)
        else: raise ValueError(block['kind'])
    eg=sum(sum(row)**2 for rows in gaussian for row in rows)
    yy=sum(sum(row)**2 for row in yukawa)
    echarge=up(331*m**6*3**m*eg*R,8**m*c*c)
    ycharge=up(2*(R*R+ymax*h)*yy,12*c*c*R)
    upper=b+2*(echarge+ycharge)-alpha*a*(R+a)*c//R**3
    if upper>=0: raise ArithmeticError('enclosure')
    fields=dict(a=a,b=b,c=c,h=h,alpha=alpha,pmin=pmin,ymax=ymax,m=m)
    body=''.join(f'def {k} : Nat := {v}\n' for k,v in fields.items())
    for k,v,t in [('widths',widths,1),('rates',rates,1),('gaussian',gaussian,3),('yukawa',yukawa,2)]:
        ty='Nat'
        for _ in range(t): ty='List ('+ty+')'
        body+=f'def {k} : {ty} := {array(v)}\n'
    src=D/'PanelTile.lean'
    src.write_text((D/'PanelTile.lean.in').read_text().replace('-- INPUT',body).replace('UPPER',str(-upper)))
    return src,dict(tier='tier_1095',witness='compress.loose()',sorted_panel_index=1991,
        total_reference_panels=total,box_hex=box,box_exact=[str(Rat(x,R)) for x in (a,b,c,h)],
        blocks=len(z['blocks']),rows=sum(len(b0['factors']) for b0 in z['blocks']),
        per_block_rows=[len(b0['factors']) for b0 in z['blocks']],scale=R,
        gaussian_z_lower=m,gaussian_charge_units=echarge,yukawa_charge_units=ycharge,
        unscaled_residual_upper_exact=str(Rat(upper,R)),exponential_bounds_per_panel=1,
        per_node_exp_replays=0,nonzero_complex_phase_cross_terms=False,all_density_proof=False,
        arithmetic_only=True,analytic_bridge_proved=False,
        scope='compress.py:121-124 zeros all imaginary entries. Shared absolute row bounds discard phase signs. This high-u panel does not estimate cancellation-dominated panels.',
        reference='stage6_probe_6b0_lean_compact_cert/compress.py:121-124')

if __name__=='__main__':
    src,meta=generate()
    if '--generate' in sys.argv: print(meta);sys.exit(0)
    data=build('PanelTile',src)
    if data['exit']: sys.exit(1)
    reports=check('PanelTile')
    n=meta['total_reference_panels']
    t0,t1,t2,t3=load(W/'PanelTile.clock')
    data.update(sampled_lean_interval_s=round(t2-t1,6),through_first_lean_sample_s=round(t1-t0,6))
    meta.update(measured=data,audit=reports,scaling=dict(hypothetical_equal_cost_panels=n,
        serial_s=round(n*data['wall_s'],6),ideal_eight_slot_s=round(((n+7)//8)*data['wall_s'],6),
        olean_bytes_if_replicated=n*data['olean_bytes'],source_bytes_if_replicated=n*data['source_bytes'],
        assumption='Repeat the measured standalone panel including inputs and startup for each panel. No inference of coverage or feasibility.'))
    write(T/'STAGE6_LEAN_SCALING.json',meta)
