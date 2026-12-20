"""Probe candidates only. Replay with the unmodified directed interval checker."""
from pathlib import Path
from fractions import Fraction as F
import sys, json, copy, subprocess
import numpy as np

ROOT = Path(__file__).resolve().parent
A = ROOT.parent/'stage5_track_5a_push'
W = ROOT/'.work'
sys.path.insert(0,str(A))
from certify_laguerre import protocol, strict, canonical
from radial import evaluate, floats, radial, laguerre
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def quant(v, n, ceil=False):
    return canonical(F(int((np.ceil if ceil else np.rint)(v*2**n)),2**n))

def score(z, is_y=False):
    p,y = floats(z['p']),floats(z['y'])
    L = laguerre(12)
    ts = np.r_[.0004,.003,.016,.042,.09,.15,.23,.3,.45,.51,.6,.69,.79,.88,.92,.96,.985,1.]
    us = np.r_[0.,np.geomspace(.001,30.,77)]
    E = np.zeros((85,85))
    Y = np.zeros((15,15))
    rank = []
    for i,b in enumerate(z['blocks']):
        for j,(re_,im) in enumerate(zip(b['factors'],b['imag'])):
            v = floats(re_)+1j*floats(im)
            # Score E and the non-base Y rows separately.
            if not is_y and b["kind"]=="Y":
                continue
            q = v.conj()[:,None]*v
            m = abs(v[0])**2
            for t in ts:
                k = np.log(t)
                r = float(F(b['parameter']))
                phase = np.exp(-r*k*k) if b['mod'].startswith('gau') else np.exp(1j*r*k)
                e = np.ascontiguousarray((q*phase).real)
                x = radial(t,us,p,y,E if is_y else e,e if is_y else Y,0.,L)-t**3
                m = max(m,float(np.max(abs(x)/(1+us))))
            rank.append((float(m),i,j))
    return sorted(rank)

def prune(z, rank, count):
    drop = {(i,j) for _,i,j in rank[:count]}
    z = copy.deepcopy(z)
    for i,b in enumerate(z['blocks']):
        for key in ['factors','imag']:
            b[key]=[v for j,v in enumerate(b[key]) if (i,j) not in drop]
    z['blocks']=[b for b in z['blocks'] if b['factors']]
    z['c0']=canonical(sum(F(v[0])**2 for b in z['blocks'] for v in b['factors']+b['imag']))
    return z

def objective(k):
    a,b=k[:-1],k[1:]
    return (4*np.pi/6)*(np.r_[np.diff(k)*(2*a+b),0.]+np.r_[0.,np.diff(k)*(2*b+a)])

def reduce_knots(k,h,n):
    # Split at maximal weighted chord error; optimize node values subject
    # to dominating every input knot. Retain the dyadic support endpoint.
    ix={0,len(k)-1}
    def split(i,j):
        if i+1==j:
            return (0,i)
        u=k[i+1:j]
        err=abs(h[i+1:j]-np.interp(u,k[[i,j]],h[[i,j]]))
        loss=err*(k[j]**2-k[i]**2)
        a=loss.argmax()
        return (loss[a],a+i+1)
    parts={(0,len(k)-1):split(0,len(k)-1)}
    while len(ix)<n:
        i,j=max(parts,key=parts.get)
        m=parts.pop((i,j))[1]
        if m==i: break
        ix.add(m)
        parts[i,m],parts[m,j]=split(i,m),split(m,j)
    k1=k[sorted(ix)]
    l=(np.searchsorted(k1,k,side='right')-1).clip(0,len(k1)-2)
    t=(k-k1[l])/(k1[l+1]-k1[l])
    M=coo_matrix((np.r_[1-t,t],(np.tile(np.arange(len(k)),2),np.r_[l,l+1])),shape=(len(k),len(k1))).tocsr()
    s=linprog(objective(k1),-M,-h*2**30,bounds=[(0,None)]*(len(k1)-1)+[(0,0)],method='highs-ds')
    if not s.success: raise ArithmeticError(s.message)
    # Pay for floating roundoff both here and before the external check.
    hh=np.ceil(s.x*2**18)/2**48
    hh[:-1]+=2.**-48
    if np.any(np.interp(k,k1,hh)<h): raise ArithmeticError('dominance')
    return k1,hh

def describe(z):
    _,upper,tail=protocol(z)
    return dict(blocks=len(z['blocks']),rows=sum(len(b['factors']) for b in z['blocks']),knots=len(z['knots']),
        C=float(upper),upper_exact=str(upper),tail=str(tail))

def replay(z,name,mode='standard'):
    data,upper,tail=protocol(z)
    if tail>=0: raise ArithmeticError('contact')
    (W/(name+'.json')).write_text(json.dumps(z,allow_nan=False)+'\n')
    print(name,describe(z),flush=True)
    with (W/(name+'.log')).open('w') as f:
        r=subprocess.run(['.work/verify','--'+mode],input=data,stdout=f,stderr=subprocess.STDOUT,cwd=ROOT,text=True)
    print(name,r.returncode,(W/(name+'.log')).read_text().splitlines()[-1],flush=True)
    r.check_returncode()

def screen():
    z=strict(A/'record_cert.json')
    k,h=floats(z['knots']),floats(z['h'])
    rank=score(z)
    (W/'score.json').write_text(json.dumps(rank,allow_nan=False))
    print('E',len(rank))
    ts=np.unique(np.r_[np.geomspace(1.e-6,.05,43),np.linspace(.01,1.,225)])
    us=np.unique(np.r_[k[::5],np.linspace(0.,2.,251)])
    for n in [100,180,230,260,300,350,400,460,500,550,600]:
        p=prune(z,rank,n)
        r=evaluate(p,ts,us)
        print('prune',n,len(p['blocks']),rank[n][0],r.max(),np.sum(r>0),float(F(z['c0'])-F(p['c0'])),flush=True)
    for n in [120,160,200,260,320,400,500]:
        a,b=reduce_knots(k,h,n)
        print('knots',len(a),objective(a)@b-objective(k)@h,flush=True)

def loose():
    z=strict(A.parent/'stage3_track_b2_lean_cert/fine_10_11_trim.json')
    for b in z['blocks']:
        b['imag']=[['0/1']*len(r) for r in b['factors']]
    z['knots']+=['128/1','768/1','1024/1']
    z['h']+=['0/1']*3
    k,h=floats(z['knots']),floats(z['h'])
    h+=np.where(k<1024,2.**-47,0)+.00054*np.maximum(0,1-k/.45)+.000037*np.maximum(0,1-k/1.8)
    z['h']=[quant(x,48,True) for x in h]
    z['alpha']=quant(float(F(z['alpha']))+.00070,47)
    return z

def tight(count,knots,delta=1.55e-5):
    z=strict(A/'record_cert.json')
    rank=strict(W/'combined.json')
    p=prune(z,rank,count)
    k,h=reduce_knots(floats(z['knots']),floats(z['h']),knots)
    h+=4.e-6*np.maximum(0,1-k/.3)+6.e-7*np.maximum(0,1-k/1.6)+2.e-8*np.maximum(0,1-k/4.)
    p['knots']=[quant(x,35) for x in k]
    p['h']=[quant(x,48,True) for x in h]
    p['alpha']=quant(float(F(z['alpha']))+delta,47)
    return p

def combine():
    z=strict(A/'record_cert.json')
    r=strict(W/'score.json')
    y=copy.deepcopy(z)
    y['blocks']=[b if b['kind']=='Y' and b['mod']!='base' else dict(kind='E',factors=[],imag=[]) for b in z['blocks']]
    r+=[list(row) for row in score(y,True)]
    (W/'combined.json').write_text(json.dumps(sorted(r),allow_nan=False))
    for count in [560,580,590,598,600,603,605,610,620,635,650]:
        z=tight(count,108)
        t=np.unique(np.r_[np.geomspace(1e-6,.04,65),np.linspace(.01,1.,305)])
        u=np.unique(np.r_[np.linspace(0.,2.,337),floats(z['knots']),np.geomspace(.0001,80,96)])
        v=evaluate(z,t,u)
        a,b=np.unravel_index(np.argmax(v),v.shape)
        print(count,len(z['blocks']),719-count,describe(z)['C'],v.max(),t[a],u[b],flush=True)
def ultra():
    z=strict(A.parent/'stage6_probe_6a0_break_0867/candidate.json')
    k,h=reduce_knots(floats(z['knots']),floats(z['h']),160)
    h+=2.0e-6*np.maximum(0,1-k/.3)+2.2e-7*np.maximum(0,1-k/1.6)+1.0e-8*np.maximum(0,1-k/4.)
    z['knots']=[quant(x,35) for x in k]
    z['h']=[quant(x,48,True) for x in h]
    z['alpha']=quant(float(F(z['alpha']))+9.1e-6,47)
    return z

if __name__=='__main__':
    W.mkdir(exist_ok=True)
    if sys.argv[1]=='screen':
        screen()
    elif sys.argv[1]=='combine':
        combine()
    elif sys.argv[1]=='replay':
        z=tight(590,137)
        replay(z,'tight590')
        replay(z,'tight590safe','conservative')
        replay(loose(),'loose')
        (W/'ultra.json').write_text(json.dumps(ultra(),allow_nan=False)+'\n')
    else:
        raise ValueError(sys.argv[1])
