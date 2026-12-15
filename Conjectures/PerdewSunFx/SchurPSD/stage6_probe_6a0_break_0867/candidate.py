"""Quantize a frozen training snapshot using the Stage 5 evaluator and replay protocol."""
from fractions import Fraction as F
from pathlib import Path
import sys
import time
import numpy as np

PUSH = Path('../stage5_track_5a_push')
sys.path.insert(0,str(PUSH))
from certify_laguerre import canonical, continuum, decimal, protocol, strict, write_json
from replay import root_floor

RHS = 2*867**3
LO,HI = root_floor(F(RHS,1000**3),n=42)


def threshold(upper):
    diff = 1000**3*upper**3 - RHS
    return dict(upper_exact=canonical(upper),upper_decimal=decimal(upper,36,True),
                quantized_C_candidate=float(upper),cube_sign_0867=int(diff>0)-int(diff<0),
                C_0867_exact_cube_rhs=RHS,C_0867_interval=[decimal(LO,42),decimal(HI,42)],
                margin_below_C_0867=float(LO-upper),margin_exact_lower=canonical(LO-upper),
                cube_difference_exact=canonical(diff))


def fit(folder,source,step):
    from refine import fit as fit_grid
    folder.mkdir(parents=True,exist_ok=False)
    log = strict(source/'pricing.log')
    trace = [r for r in log if r['step']<=step]
    name = source/f'round{step}.npz'
    if not name.exists():
        name = source/'priced.npz'
    # The existing directed-rounding verifier accepts modulations up to 30.
    # Drop complete rank-one terms before rebuilding the contact and all hats.
    with np.load(name) as source_data:
        data = dict(source_data)
        removed = {}
        for key in '0123':
            keep = data['omega'][data['ids'+key]]<=30.
            w = data['w'+key][~keep]
            removed[key] = dict(count=len(w),trace=float(sum(w)),
                                contact=float(w@abs(data['v'+key][~keep,0])**2))
            for prefix in ('ids','v','w'):
                data[prefix+key] = data[prefix+key][keep]
        np.savez(folder/'priced.npz',**data)
    print('pre-fit removal above omega 30',removed,flush=True)
    with np.load(folder/'priced.npz') as data:
        if int(data['step'])!=step or trace[-1]['step']!=step:
            raise ValueError('snapshot changed')
    write_json(folder/'pricing.log',trace)
    fit_grid(str(folder/'priced.npz'),str(folder/'quantized.json'))
    results = strict(folder/'quantized.search.json')
    comparison = threshold(F(results['upper_exact']))
    comparison.update(step=step,source=source.name,C_train=trace[-1]['C'],removed_above_30=removed,
                      holdout_max_deficit=max(r['positive_deficit'] for r in results['offset_holdouts']))
    write_json(folder/'comparison.json',comparison)
    print(comparison,flush=True)


def verify(folder,mode,source=None):
    from flint import ctx
    from point_arb import Kernel
    from lift_arb import gram_audit,sign_audit
    start = time.monotonic()
    z = strict(source or (folder/'quantized.json'))
    _,upper,_ = protocol(z)
    report = threshold(upper)
    print(report,flush=True)
    with ctx.workprec(192):
        ker = Kernel(z)
        report['gram'] = gram_audit(ker)
        report['cost_sign'] = sign_audit(ker,upper)
    value,info = continuum(z,mode)
    if value!=upper:
        raise ArithmeticError('cover cost')
    info['input'] = Path(source).name if source else 'quantized.json'
    report.update(cover=info,mode=mode,seconds=time.monotonic()-start)
    write_json(folder/(mode+'.json'),report)


def audit(folder):
    from flint import ctx
    from point_arb import Kernel, audit as corners
    from lift_arb import laguerre_audit
    from certify_laguerre import negative_tests
    from contextlib import chdir
    import certify_laguerre
    import tempfile
    import shutil
    start = time.monotonic()
    z = strict(folder/'quantized.json')
    _,q,_ = protocol(z)
    certify_laguerre.BIN = str(Path(certify_laguerre.BIN).resolve())
    with tempfile.TemporaryDirectory(dir='.work') as temp:
        shutil.copyfile(PUSH/'extreme_cert.json',Path(temp)/'extreme_cert.json')
        with chdir(temp),ctx.workprec(192):
            out = dict(upper_exact=str(q),negative_tests=negative_tests(z),
                       point_arb=corners(Kernel(z)),laguerre=laguerre_audit(),
                       seconds=time.monotonic()-start)
    write_json(folder/'audit.json',out)


def marginals(folder,mode):
    from flint import ctx
    from point_arb import Kernel, marginal_audit
    report = strict(folder/(mode+'.json'))
    z = strict(folder/'quantized.json')
    if canonical(protocol(z)[1])!=report['upper_exact']:
        raise ArithmeticError('marginal cover mismatch')
    with ctx.workprec(192):
        stats = marginal_audit(Kernel(z),report['cover']['marginal_cells'])
    # Stage 5 hard-codes 'conservative' in its return value. Record the
    # mode actually used to generate the input cells for this invocation.
    stats['source'] = mode
    write_json(folder/'marginal.json',stats)


if __name__=='__main__':
    op,name,*args = sys.argv[1:]
    folder = Path('.work')/name
    if op=='fit':
        fit(folder,Path('.work')/args[0],int(args[1]))
    elif op=='marginals':
        marginals(folder,*args)
    elif op=='audit':
        audit(folder)
    elif op in ('standard','conservative'):
        folder.mkdir(exist_ok=True,parents=True)
        verify(folder,op,*args)
    else:
        raise ValueError(op)
