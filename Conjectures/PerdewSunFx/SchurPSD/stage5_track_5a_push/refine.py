"""Export rounded factors, re-optimize hats on a dense dyadic mesh, add slack."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import numpy as np
from scipy.sparse import coo_matrix,hstack
from scipy.optimize import linprog

from dual_search import PROBE, RATE, CONTACT, AMP, hat_cost
from radial import evaluate,floats,holdout
from certify_laguerre import protocol, require, strict, write_json

ARCHIVE = Path('../stage3_track_b2_lean_cert/fine_12_13_trim.json')


def exact(x):
    q = F(x)
    return f'{q.numerator}/{q.denominator}'


def dyadic(x,bits):
    q = F(round(float(x)*2**bits),2**bits)
    if max(abs(q.numerator),q.denominator)>=2**53:
        raise ArithmeticError('dyadic range')
    return exact(q)


def build(z, probe=False):
    ar = json.loads(ARCHIVE.read_text())
    k = z['original_k'] if probe else z['k']
    order = 4 if probe else int(z['order'])
    blocks = {}
    def put(kind, name, row):
        if kind=='E':
            f = row[1:].reshape(len(ar['p']),-1)
            row = np.r_[row[0],np.pad(f,((0,0),(0,1+order-f.shape[1]))).ravel()]
        elif not probe:
            row = np.r_[row[0],0.,row[1:]]
        param = F(0 if name=='base' else name[3:])
        b = blocks.setdefault((kind,name),dict(kind=kind,mod=name,parameter=exact(param),factors=[],imag=[]))
        for field,part in [('factors',row.real),('imag',row.imag)]:
            b[field].append([dyadic(x,39 if j==0 else min(52,52-max(0,int(np.frexp(x)[1]))))
                             for j,x in enumerate(part)])
    for b,w in zip(ar['blocks'],z['X'][len(k):],strict=True):
        if w>0:
            for row in b['factors']:
                put(b['kind'],b['mod'],floats(row)*np.sqrt(w))
    for i in range(4 if order==6 else 3):
        s = str(i)
        W = z['W'+s]
        for j,v,w in zip(z['ids'+s],z['v'+s],z['w'+s],strict=True):
            if w>0:
                om = z['omega'][j]
                put('Y' if i==2 else 'E', 'cos'+str(om) if om else 'base', (W@v)*np.sqrt(w))
    if not probe:
        # Exactly the isolated ray used in both the SDP and every LP.
        ar['y'].insert(0,exact(RATE))
        b = blocks.setdefault(('Y','base'),dict(kind='Y',mod='base',parameter='0/1',factors=[],imag=[]))
        b['factors'].append([exact(CONTACT),exact(AMP)]+['0/1']*(len(ar['y'])-1))
        b['imag'].append(['0/1']*(len(ar['y'])+1))
    c0 = sum(F(row[0])**2 for b in blocks.values() for row in b['factors']+b['imag'])
    ar.update(blocks=list(blocks.values()),c0=exact(c0),orders=[exact(i) for i in range(order+1)])
    return ar


def failing_probe():
    z = build(np.load(PROBE/'polished_lift.npz'),True)
    ref = np.load(PROBE/'polished_refined.npz')
    z.update(knots=[dyadic(x,35) for x in ref['k']],h=[dyadic(x,48) for x in ref['h']],
             alpha=dyadic(ref['alpha'],50))
    return z


def hats(t,k,R,variable_price):
    # At each unscaled knot with fixed theta, one primary hat and at most
    # two secondary hats occur. Exchange only the worst missing rows.
    c = hat_cost(k)
    y = np.maximum(R.max(0),0.)
    rows = []
    dt = t**3*(1+t)
    delta = 0.
    for it in range(60):
        ids = []
        deficit = -np.inf
        for a in range(0,len(k),200):
            js = np.arange(a,min(a+200,len(k)-1))
            r = R[:,js]-delta*dt[:,None]*k[js]-y[js]-t[:,None]**6*np.interp(t[:,None]*k[js],k,y)
            j = np.argmax(r,axis=0)
            v = r[j,np.arange(len(js))]
            if it==0:
                j = np.argmax(R[:,js],axis=0)
                v = R[j,js]
            ids.extend(zip(j[v>1e-13],js[v>1e-13]))
            if len(v):
                deficit = max(deficit,max(v))
        if not ids:
            break
        rows.extend(ids)
        i,j = np.asarray(rows).T
        x = t[i]*k[j]
        l = np.searchsorted(k,x,side='right')-1
        b = (x-k[l])/(k[l+1]-k[l])
        val = np.r_[np.ones(len(i)),t[i]**6*(1-b),t[i]**6*b]
        mat = coo_matrix((val,(np.tile(np.arange(len(i)),3),np.r_[j,l,l+1])),shape=(len(i),len(k))).tocsr()
        # Search over a small price adjustment using the same sparse rows.
        # The final hat is fixed to zero. Scale the variables by 10^7.
        col = (dt[i]*k[j])[:,None]
        system = hstack([mat[:,:-1],col],format='csc')
        adjust = (-350.,350.) if variable_price else (0.,0.)
        sol = linprog(np.r_[c,1.],-system,-R[i,j]*1.e7,method='highs-ds',
                      bounds=[(0,None)]*len(c)+[adjust],
                      options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not sol.success:
            raise ArithmeticError(sol.message)
        y = np.r_[sol.x[:-1]*1.e-7,0.]
        delta = sol.x[-1]*1.e-7
    print('hat LP',it,len(rows),deficit,c@y[:-1],delta,flush=True)
    return y,delta


def fit(file,output):
    data = np.load(file)
    z = build(data)
    a = data['X'][0]
    z['alpha'] = dyadic(a,47)
    old = data['k']
    part = np.flatnonzero(old[:-1]<7.)
    k = np.unique(np.r_[old,(old[part,None]+np.arange(8)/8*np.diff(old)[part,None]).ravel(),
                        np.round(np.arange(.001,.16,.00053)*2**35)/2**35,256.,512.,768.,1024.])
    t = np.unique(np.r_[np.geomspace(1.e-12,.042,519),np.linspace(.001,.042,627),np.linspace(.042,.31,907),np.linspace(.31,1.,1423),
                        1.-np.geomspace(1e-7,.003,32)])
    print('fitting',len(k),len(t),z['c0'],a,flush=True)
    R = evaluate(z,t,k,False)
    h,delta = hats(t,k,R,True)
    a += delta
    z['alpha'] = dyadic(a,47)
    base = a+float(F(z['c0']))+hat_cost(k)@h[:-1]
    print('base',base,flush=True)
    mid = k[:-1]+.5*np.diff(k)
    T = np.unique(np.r_[np.geomspace(1.e-9,.058,227),np.linspace(.0001,.058,341),np.linspace(.0581,.9999,1344),1.])
    Q = evaluate(z,T,mid,False)-np.interp(mid,k,h)-T[:,None]**6*np.interp(T[:,None]*mid,k,h)
    lift = np.maximum(0.,Q.max(0))
    vals = h+1.28*np.maximum(np.r_[0.,lift],np.r_[lift,0.])
    # Small positive floors are also needed for almost vanishing prices
    # at intermediate radii. Keep one full dyadic unit through U=768.
    vals += (1.6e-6*np.clip((.23-k)/.16,0,1)+2.1e-7*np.clip((.85-k)/.55,0,1)
             +6.e-8*np.clip((2.05-k)/.45,0,1)+4.e-9*np.clip((3-k),0,1)
             +1.0e-10*np.clip((12-k)/5,0,1)
             +1.e-12*np.clip((96-k)/32,0,1)+2.**-48)
    vals[-1] = 0.
    z['alpha'] = dyadic(a+1.6e-6,47)
    z['knots'] = [dyadic(x,35) for x in k]
    z['h'] = [dyadic(x,48) for x in vals]
    _,upper,sign = protocol(z)
    require(sign==F(CONTACT)*F(AMP)<0,'slowest contact changed in quantization')
    print('quantized contact',sign,'upper before continuum replay',upper,flush=True)
    Path(output).write_text(json.dumps(z,separators=(',',':'),allow_nan=False)+'\n')
    print('after',float(F(z['alpha']))+float(F(z['c0']))+hat_cost(k)@vals[:-1],flush=True)
    grids=holdout(z)
    print(grids,flush=True)
    log=Path(file).with_name('pricing.log')
    if log.is_file():
        trace=strict(log)
        require(int(data['step'])==trace[-1]['step'],'pricing history')
        write_json(Path(output).with_suffix('.search.json'),dict(
            diagnostic_only=True,pricing=trace[-7:],grid=[len(data['tt']),len(data['uu'])],
            refined_grid=[len(t),len(k)],refined_before_lift=float(base),
            upper_exact=exact(upper),upper_minus_train=float(upper)-trace[-1]['C'],
            offset_holdouts=grids))


if __name__=='__main__':
    fit(*sys.argv[1:])
