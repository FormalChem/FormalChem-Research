"""Strict rational replay, directed continuum verification and Arb audits."""
import copy
import json
import math
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path


BIN = '.work/verify_m1_laguerre'
PI_HI = F(31415926535897932385,10**19)


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def pairs(items):
    d = dict(items)
    require(len(d)==len(items),'duplicate key')
    return d


def strict(file):
    def number(s):
        x = float(s)
        require(math.isfinite(x),'nonfinite number')
        return x
    return json.loads(Path(file).read_text(),parse_constant=number,parse_float=number,object_pairs_hook=pairs)


def write_json(file,obj):
    Path(file).write_text(json.dumps(obj,allow_nan=False,indent=2)+'\n')
    strict(file)


def canonical(q):
    return f'{q.numerator}/{q.denominator}'


def parse(s):
    q = F(s)
    require(canonical(q)==s,'canonical fraction')
    return q


def pi_interval():
    def atan(q):
        lo = sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(32))
        return lo,lo+F(1,65*q**65)
    a,b = atan(5)
    c,d = atan(239)
    lo,hi = 16*a-4*d,16*b-4*c
    require(F(float.fromhex('0x1.921fb54442d18p+1')) < lo < hi < PI_HI <
            F(float.fromhex('0x1.921fb54442d19p+1')),'Machin')
    return lo,hi


def cube_sign(q):
    require(q>0,'positive bound')
    a,b = [32*p*1000**3*q**3-81*1174**3 for p in pi_interval()]
    return -1 if b<0 else 1 if a>0 else 0


def decimal(q,n=27,up=False):
    v = 10**n
    a = -((-q*v)//1) if up else (q*v)//1
    return f'{a//v}.{a%v:0{n}d}'


def protocol(z):
    pi_interval()
    require(set(z)=={'p','y','knots','h','orders','alpha','blocks','c0'},'certificate fields')
    p,y,k,h,m = [[parse(v) for v in z[s]] for s in ('p','y','knots','h','orders')]
    require(m==list(range(len(m))) and 1<=len(m)<=7 and len(h)==len(k),'dimensions')
    require(k[0]==0 and h[-1]==0 and min(h)>=0 and all(a<b for a,b in zip(k,k[1:])),'hats')
    require(all(q>0 for q in p+y) and y==sorted(set(y)),'rates')
    alpha = parse(z['alpha'])
    require(alpha>0,'positive price')
    data = [len(p),len(y),len(k),len(z['blocks']),len(m)-1]

    def put(q):
        require(max(abs(q.numerator),q.denominator)<2**53,'input range')
        data.extend((q.numerator,q.denominator))

    for q in [alpha,*p,*y,*k,*h]:
        put(q)
    c0 = F(0)
    tail = F(0)
    for b in z['blocks']:
        require(set(b)=={'kind','mod','parameter','factors','imag'},'block fields')
        kind,mode,omega = b['kind'],b['mod'],parse(b['parameter'])
        require(kind in ('E','Y') and ((mode=='base' and not omega) or
                (mode[:3] in ('cos','gau') and F(mode[3:])==omega and omega>0)),'block')
        n = 1+(len(p)*len(m) if kind=='E' else len(y))
        rank = len(b['factors'])
        require(len(b['imag'])==rank and rank>0,'rank')
        data.extend([kind,mode[:3] if mode!='base' else mode,rank])
        put(omega)
        re = im = F(0)
        for real,imag in zip(b['factors'],b['imag']):
            x,v = [list(map(parse,row)) for row in (real,imag)]
            require(len(x)==len(v)==n,'dimension')
            for q in x+v:
                put(q)
            c0 += x[0]**2+v[0]**2
            if kind=='Y':
                re += x[1]*x[0]+v[1]*v[0]
                im += x[1]*v[0]-v[1]*x[0]
        # Exact upper bound for Re(exp(i omega log t) Q_10), all log t.
        tail += re if mode=='base' else abs(re)+abs(im)
    require(c0==parse(z['c0']),'contact')
    moment = sum((b-a)*(x*(2*a+b)+w*(a+2*b))/6 for a,b,x,w in zip(k,k[1:],h,h[1:]))
    upper = alpha+c0+4*PI_HI*moment
    data.append(-((-upper*10**12)//1)+2)  # secondary integer ceiling in C++
    return ' '.join(map(str,data)),upper,tail


def continuum(z,mode='conservative'):
    require(mode in ('conservative','standard'),'DCT mode')
    data,upper,tail = protocol(z)
    require(tail<0,'uniform slowest contact')
    # A constant real coefficient at y[0], no modulated contribution.
    contact = F(0)
    for block in z['blocks']:
        if block['kind']=='Y':
            for x,v in zip(block['factors'],block['imag'],strict=True):
                a,b = F(x[1]),F(v[1])
                if a or b:
                    require(block['mod']=='base' and b==0 and F(v[0])==0,'isolated contact')
                    contact += a*F(x[0])
    require(contact==tail,'contact coefficient')
    require(len(z['knots'])>=1200,'refinement')
    print('exact upper',upper,'slowest contact <=',tail,flush=True)
    p = subprocess.Popen([BIN,'--'+mode],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    p.stdin.write(data)
    p.stdin.close()
    lines = []
    for line in p.stdout:
        print(line,end='',flush=True)
        lines.append(line.strip())
    expected='DCT conservative c/4 136' if mode=='conservative' else 'DCT standard c/2 24'
    require(p.wait()==0 and lines[0]==expected and lines[-1].startswith('PASS covering (0,1] x [0,infinity)'),
            'continuum failure')
    samples=[s.split()[1:] for s in lines if s.startswith('marginal ')]
    leaves=int(re.search(r'final compact-cover leaves (\d+)',lines[-1])[1])
    return upper,dict(input='record_cert.json',knots=len(z['knots']),degree=2*(len(z['orders'])-1),
                      remainder=expected,leaf_count=leaves,marginal_cells=samples,
                      nE=len(z['p']),nY=len(z['y']),blocks=len(z['blocks']),c0=z['c0'],
                      slowest_rate=z['y'][0],slowest_contact_coefficient=canonical(contact),
                      uniform_contact_upper=canonical(tail),
                      normalized_direct_tail=next(x for x in lines if x.startswith('direct Delta')),
                      small_theta=next(x for x in lines if x.startswith('small theta')),
                      cover=lines[-1].split(' seconds ')[0])


def negative_tests(z):
    bad = copy.deepcopy(z)
    # Knock out only the two hats interpolating the active interior
    # point (13/16,3/16). Keep the objective coefficients and all spectral rows fixed.
    from bisect import bisect_right
    i = bisect_right(list(map(F,bad['knots'])),F(3,16))-1
    bad['h'][i:i+2] = ['0/1','0/1']
    # Single d=6 profile. Its pair has z=(p/2)*1024^2=8, a positive
    # lobe of 12! L_12^(1/2); the lobe at z=6 has the opposite sign.
    zeros = ['0/1']*8
    osc = dict(p=['1/65536'],y=[],orders=[f'{j}/1' for j in range(7)],
               alpha='3/4',c0='0/1',knots=['0/1','1/1'],h=['4/1','0/1'],
               blocks=[dict(kind='E',mod='base',parameter='0/1',
                            factors=[zeros[:-1]+['1024/1']],imag=[zeros])])
    out = {}
    for name,spec in [('interior',bad),('extreme',strict('extreme_cert.json')),('oscillatory',osc)]:
        data,_,_ = protocol(spec)
        proc = subprocess.run([BIN],text=True,input=data,capture_output=True)
        lines = proc.stderr.splitlines()
        tag = 'positive residual '+name+' lower='
        require(proc.returncode==1 and 'rational cost PASS' in proc.stdout and len(lines)==2
                and lines[0].startswith(tag) and lines[1]=='counterexample'
                and 0<float(lines[0][len(tag):])<math.inf, (name,proc.stdout,proc.stderr))
        out[name] = lines[0]
        print('REJECT',lines[0],flush=True)
    return out


if __name__=='__main__':
    spec = strict(sys.argv[2])
    if sys.argv[1]=='negative':
        negative_tests(spec)
    elif sys.argv[1]=='verify':
        continuum(spec,*sys.argv[3:])
    else:
        raise ValueError('mode')
