"""Replay a rational M1 certificate with a directed C++ cover and 192-bit Arb.

The numeric stdin protocol, Arb radial evaluator and Gram/Hankel checks are
local ports of the Stage 5 verifier. Search code and search outputs are not
imported. All proof inputs are available in the private replay directory.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
import copy
from fractions import Fraction as F
import json
import math
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic, process_time

from flint import arb, acb, acb_mat, arb_mat, ctx
from primal_shell import PI_HI, cube_sign, decimal, pi_interval, require, shell_proof

BIN = './verify_m1_laguerre'
RECORD = 'record_cert_0867.json'
PASS = 'M1_CERTIFIED_BELOW_0867'
FAIL = 'M1_0867_NOT_CERTIFIED_RETAIN_1174'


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


def root_floor(x,n=42):
    # Rational bisection with the final bracketing inequalities replayed.
    s=10**n
    a,b=0,2*s
    while a+1<b:
        mid=(a+b)//2
        if mid**3*x.denominator<=s**3*x.numerator:
            a=mid
        else:
            b=mid
    require(F(a,s)**3<=x<F(b,s)**3,'cube root bracket')
    return F(a,s),F(b,s)


def Q(q):
    return arb(str(F(q)))


def phase(mode,t):
    if mode=='base':
        return acb(1)
    r = Q(mode[3:])
    if mode.startswith('gau'):
        return acb((-r*t.log()**2).exp())
    return acb(0,r*t.log()).exp()


def adjoint(M):
    return M.conjugate().transpose()


def laguerre(z,d):
    a = [arb(1),arb(1.5)-z]
    for j in range(1,d):
        a.append((2*j+1.5-z)*a[-1]-j*(j+0.5)*a[-2])
    return a


class Kernel:
    def __init__(self,z):
        self.z=z
        self.k,self.h=[list(map(F,z[q])) for q in ('knots','h')]
        self.p,self.y=[[Q(a) for a in z[key]] for key in ('p','y')]
        self.d=len(z['orders'])
        self.alpha=Q(z['alpha'])
        self.blocks=[]
        for b in z['blocks']:
            V=acb_mat([[acb(Q(x),Q(y)) for x,y in zip(r,i,strict=True)]
                       for r,i in zip(b['factors'],b['imag'],strict=True)])
            H=adjoint(V)*V
            self.blocks.append((b['kind'],b['mod'],V,H,H.real,H.imag))

    def matrices(self,t):
        n=1+len(self.p)*self.d
        m=1+len(self.y)
        E,Y=arb_mat(n,n),arb_mat(m,m)
        for kind,mode,_,_,R,J in self.blocks:
            f=phase(mode,t)
            G=R*f.real-J*f.imag
            if kind=='E':
                E+=G
            else:
                Y+=G
        return E,Y

    def hat(self,x):
        # Exact interpolation at the two dyadic endpoints. Include every
        # internal knot, even if the ball straddles the support boundary.
        def one(q):
            if q>=self.k[-1]:
                return F(0)
            j=bisect_right(self.k,q)-1
            return self.h[j]+(self.h[j+1]-self.h[j])*(q-self.k[j])/(self.k[j+1]-self.k[j])
        l=max(F(0),F(str(x.lower().fmpq())))
        r=F(str(x.upper().fmpq()))
        vals=[one(l),one(r),*self.h[bisect_left(self.k,l):bisect_right(self.k,r)]]
        return Q(min(vals)).union(Q(max(vals)))

    def slice(self,t):
        # Regroup by total moment. The polynomials are evaluated by the
        # three-term recurrence, independently of the C++ monomial array.
        E,Y=self.matrices(t)
        pi=arb.pi()
        d=self.d
        terms=[]
        def term(s,coeff):
            r=s/pi
            terms.append((s,r*r.sqrt(),coeff))
        for i,a in enumerate(self.p):
            A=1+i*d
            term(a,[E[A+j,0] for j in range(d)])
            term(a*t*t,[E[0,A+j] for j in range(d)])
            for j,q in enumerate(self.p):
                b=q*t*t
                s=a*b/(a+b)
                coeff=[arb(0)]*(2*d-1)
                ap=[(s/a)**l for l in range(d)]
                bp=[(s/b)**m for m in range(d)]
                for l in range(d):
                    for m in range(d):
                        coeff[l+m]+=E[A+l,1+j*d+m]*ap[l]*bp[m]
                term(s,coeff)
        yterms=[]
        for i,a in enumerate(self.y):
            for j,q in enumerate(self.y):
                b=q*t
                yterms.append((i,j,a,b,Y[i+1,j+1]*(a*b)**2/(a+b)))

        def at(u):
            g=arb(0)
            for s,w,coeff in terms:
                x=s*u*u
                P=laguerre(x,len(coeff)-1)
                g+=w*(-x).exp()*sum(q*v for q,v in zip(coeff,P))
            v=arb(0)
            direct=[(-a*u).exp() for a in self.y]
            scaled=[(-a*t*u).exp() for a in self.y]
            for i,a in enumerate(self.y):
                v+=a*a*(Y[i+1,0]*direct[i]+Y[0,i+1]*t*t*scaled[i])
            for i,j,a,b,w in yterms:
                # dv = u integral_0^1 exp(-u*((1-v)a+v*b)) dv.
                # Convex hull bound works through b=a, for interval t,u too.
                if 0 in (a-b):
                    dv=u*direct[i].union(scaled[j])
                else:
                    dv=(scaled[j]-direct[i])/(a-b)
                v+=w*dv
            return u*g+v/(4*pi)
        return at

    def residual(self,t,u,at):
        return t*t*(t*(1-self.alpha*(1+t)*u)+2*at(u))-self.hat(u)-t**6*self.hat(t*u)


# Each block is the Gram of row functions
#   a^(-1) exp(i(k.x + omega log(a))) [V (1,psi(|k|/a))]_r.
# For labels a,b this gives H=V*V and Re(exp(i omega log(b/a)) H).
# The latter real array need not itself be symmetric at b/a != 1.
# The kernel on *labels plus features* is PSD: rephase each column,
# then take the real part (average the Gram and its conjugate). The
# Gaussian mode integrates omega against N(0,2 beta), hence a positive
# mixture, with exp(-beta log(b/a)^2). Base is the atom at zero.
# The real radial Fourier integral is even in k. Taking k -> -k removes
# the sine in k.x, not the sine multiplying Im(H) in log(b/a).
def gram_audit(K):
    require(ctx.prec==192,'Arb precision')
    c0=arb(0)
    ranks=complex_blocks=entries=0
    slow=acb(0)
    for kind,mode,V,H,R,J in K.blocks:
        # All factors of this witness are dyadic. These particular matrix
        # products fit exactly at 192 bits, including the rank-deficient
        # blocks. No perturbation or lower spectral cutoff is permitted.
        require(H==adjoint(H) and all(v.real.is_exact() and v.imag.is_exact()
                                      for v in H.entries()),'exact Hermitian Gram')
        entries+=H.nrows()**2
        ranks+=V.nrows()
        complex_blocks+=any(not v.is_zero() for v in J.entries())
        c0+=R[0,0]
        if kind=='Y':
            if mode=='base':
                slow+=H[1,0]
            else:
                require(H[1,0]==0,'modulated slowest contact')
        # Independent sesquilinear evaluations with a non-real direction
        # and a continuum of labels instantiated at dyadic scales.
        n=H.nrows()
        z=acb_mat([[acb((j%7)-3,(j%11)-5)] for j in range(n)])
        q=(adjoint(z)*H*z)[0,0]
        w=V*z
        require(q==(adjoint(w)*w)[0,0] and q.imag==0 and q.real>=0,'Gram identity')
        scales=[Q(x) for x in ('1','3/4','1/2','5/8')]
        # Real test columns for the 3D mode k=(1/2,-1/4,3/4), |k|^2=7/8.
        def feature(a):
            k2=Q('7/8')/(a*a)
            f=[1/a]
            if kind=='E':
                for p in K.p:
                    r=k2/(4*p)
                    f.extend((-r).exp()*r**d/a for d in range(K.d))
            else:
                f.extend(y*y/(y*y+k2)/a for y in K.y)
            return f
        B=acb_mat([feature(a) for a in scales]).transpose()
        gram=adjoint(B)*H*B
        weights=[1,-2,3,-1]
        # k.x for 0, e1, e2 and e3. Separate the spatial phase
        # from the real part of the Mellin modulation.
        kx=list(map(Q,('0','1/2','-1/4','3/4')))
        form=arb(0)
        for i,a in enumerate(scales):
            for j,b in enumerate(scales):
                sij=(phase(mode,b/a)*gram[i,j]).real
                sji=(phase(mode,a/b)*gram[j,i]).real
                require(sij.overlaps(sji),'Mellin reciprocity')
                form+=weights[i]*weights[j]*(kx[j]-kx[i]).cos()*sij
        require(form.is_finite() and form>=0,'3D spectral quadratic form')
    require(c0==Q(K.z['c0']) and c0>0,'Dirac cost')
    require(K.y[0]==Q('1/256') and slow==acb(Q('-1/262144')),'signed direct contact')
    return dict(bits=192,blocks=len(K.blocks),rows=ranks,entries=entries,
                complex_blocks=complex_blocks,exact_hermitian=True,psd_factorization='H=V^*V',
                continuum='Re[D(a)^* H D(b)], D(a)=a^(i omega); Gaussian mixtures N(0,2 beta)',
                contact='sum |V[r,0]|^2',c0=K.z['c0'],spectral_forms=len(K.blocks),
                slowest_rate=K.z['y'][0],slowest_coefficient=canonical(F(str(slow.real.fmpq()))))


def laguerre_audit():
    require(ctx.prec==192,'Arb precision')
    # Taylor-expand the inverse transform of exp(-(1-w)|k|^2/(4s)):
    # (s/pi)^(3/2) exp(-z) (1-w)^(-3/2) exp(-zw/(1-w)), z=s*u^2.
    # Differentiation at 0 gives d! L_d^(1/2)(z) for all d. For a
    # product s=p*q/(p+q), multiply the (d+e)-th moment by
    # (s/p)^d (s/q)^e. Quadrature below uses the original two factors.
    rows=[]
    pi=arb.pi()
    cases=[(5,0),(6,0),(5,5),(5,6),(6,6)]
    for d,e in cases:
        for x in ('0','3/4','2','4'):
            u=Q(x)
            p,q=Q('3/2'),Q('5/4')
            s=p*q/(p+q) if e else p
            root=s.sqrt()
            def integrand(v,analytic):
                # Entire sinc, with value 1 at the removable singularity.
                z=v*v
                return z*(s*z/p)**d*(s*z/q)**e*(-z).exp()*(2*root*u*v).sinc()
            val=acb.integral(integrand,0,16)
            # For v>=16, v^m exp(-v^2) <= 16^m exp(-256)
            # times exp(-(32-m/16)(v-16)), |sinc|<=1.
            m=2*(1+d+e)
            tail=arb(16)**m*arb(-256).exp()/(32-Q(F(m,16)))
            hankel=4*s*root/(pi*pi)*(val.real+arb(0,tail.upper()))
            z=s*u*u
            formula=(s/pi)*(s/pi).sqrt()*(-z).exp()*laguerre(z,d+e)[-1]*(s/p)**d*(s/q)**e
            err=hankel-formula
            require(0 in val.imag and 0 in err and abs(err)<arb(2)**-128,'Hankel identity')
            rows.append(dict(d=d,e=e,u=x,abs_error_upper=err.abs_upper().str(20)))
    print('Arb 192 bits, Fourier/Hankel integrals',len(rows),flush=True)
    return dict(bits=192,orders=[5,6,10,11,12],quadrature='k=2 sqrt(s) v, v in [0,16] plus analytic tail',
                cases=rows,zero_excluded=0)


def marginal_audit(K,cover_log):
    # Select the closest accepted polynomial upper bound to zero per
    # band in the conservative cover. Audit a dense tensor grid, including
    # full subcells where natural interval evaluation suffices. Where
    # dependency inflates the ball, narrow it around the same grid center.
    # Only C++ certifies the entire leaf, including between these probes.
    samples = cover_log['marginal_cells']
    require(cover_log['mode']=='conservative' and cover_log['dct']=='DCT conservative c/4 136',
            'wrong source for Arb marginals')
    require(ctx.prec==192 and samples,'marginal input')
    start = process_time()
    nt,nu=4,16
    require(len(samples)*nt*nu <= 4096,'too many marginal subcells')
    require(len({s[0] for s in samples})==len(samples),'duplicate band')
    histogram={}
    worst=None
    for label,hi,a,b,c,d in samples:
        hi,a,b,c,d=(F(float.fromhex(x)) for x in (hi,a,b,c,d))
        b=min(F(1),b)
        require(hi<=0 and 0<a<b<=1 and 0<=c<d,'accepted box')
        dt,du=(b-a)/nt,(d-c)/nu
        for i in range(nt):
            tc=a+(F(1,2)+i)*dt
            pending=list(range(nu))
            for shift in (0,28):
                if not pending:
                    break
                rt,ru=dt/2**(shift+1),du/2**(shift+1)
                t=Q(tc-rt).union(Q(tc+rt))
                at=K.slice(t)
                for j in pending.copy():
                    uc=c+(F(1,2)+j)*du
                    u=Q(uc-ru).union(Q(uc+ru))
                    val=K.residual(t,u,at)
                    require(val.is_finite() and not val>0,('positive or nonfinite',label,i,j,val))
                    if val<0:
                        pending.remove(j)
                        histogram[str(shift)]=histogram.get(str(shift),0)+1
                        if worst is None or val.upper()>worst[0]:
                            worst=(val.upper(),label,tc,uc,shift)
            require(process_time()-start <= 120,'marginal CPU budget')
            require(not pending,('unresolved marginal residual',label,i,pending))
    count=len(samples)*nt*nu
    require(sum(histogram.values())==count,'incomplete Arb grid')
    bound,label,t,u,shift=worst
    print('Arb 192 bits, marginal boxes',count,'max upper',bound.str(24),flush=True)
    return dict(bits=192,source=cover_log['mode'],bands=len(samples),grid_per_leaf=[nt,nu],
                total_subcells=count,radius_fraction_of_half_width='2^(-shift)',
                accepted_by_shift=histogram,positive_violations=0,unresolved=0,
                worst_upper=bound.str(36),band=label,center=[str(t),str(u)],shift=shift)


def comparison(q):
    """Rational brackets, with independent Arb evaluations of both normalizations."""
    require(ctx.prec == 192 and q > 0, 'threshold input')
    pi_lo, pi_hi = pi_interval()
    rhs = 2 * 867**3
    diff = 1000**3 * q**3 - rhs
    sign0867 = int(diff > 0) - int(diff < 0)
    sign1174 = cube_sign(q)
    target_lo, target_hi = root_floor(F(rhs, 1000**3))
    margin1174 = 81*1174**3 - 32*pi_hi*1000**3*q**3
    require(rhs == 1303428726 and sign0867 == sign1174 == -1 and
            q < target_lo and margin1174 > 0, 'threshold comparison')
    unpol = root_floor(q**3/2)
    fx = (root_floor(32*pi_lo*q**3/81)[0], root_floor(32*pi_hi*q**3/81)[1])
    for interval, value, cap in (
            (unpol, Q(q)/arb(2).root(3), F(867,1000)),
            (fx, Q(q)*(32*arb.pi()/81).root(3), F(1174,1000))):
        lo, hi = interval
        require(Q(lo) < value < Q(hi) < Q(cap), 'Arb normalization')
    return dict(upper_exact=canonical(q), upper_decimal=decimal(q,36,True),
                C_cert_interval=[decimal(q,42), decimal(q,42,True)],
                C_0867_interval=[decimal(x,42) for x in (target_lo, target_hi)],
                C_over_cuberoot2_interval=[decimal(x,42) for x in unpol],
                F_x_interval=[decimal(x,42) for x in fx],
                margin_below_C_0867=[decimal(target_lo-q,42), decimal(target_hi-q,42,True)],
                margin_exact_lower=canonical(target_lo-q),
                C_0867_exact_cube_rhs=rhs, cube_difference_exact=canonical(diff),
                cube_sign_0867=sign0867, cube_sign_1174=sign1174,
                cube_margin_1174_lower=canonical(margin1174),
                machin_terms_per_atan=32, pi_lo=canonical(pi_lo), pi_hi=canonical(pi_hi),
                objective_pi_upper=canonical(PI_HI), aspiration_met=q <= F('1.09230'))


def verify_record(z, q, tail):
    require(len(z['orders']) == 7 and len(z['knots']) >= 1200, 'degree and refinement')
    require(max(parse(b['parameter']) for b in z['blocks']) <= 30, 'export frequency cap')
    require(tail == F(-1,262144) and z['y'][0] == '1/256', 'slowest contact')
    isolated = []
    for block in z['blocks']:
        if block['kind'] == 'Y':
            for row, imag in zip(block['factors'],block['imag'],strict=True):
                if F(row[1]) or F(imag[1]):
                    require(block['mod'] == 'base' and not any(map(F,imag)), 'isolated real ray')
                    isolated.append(list(map(F,row)))
    require(isolated == [[F(1,32768),F(-1,8)]+[0]*(len(z['y'])-1)], 'isolated contact')
    # Simpson's rule is exact for u*h(u) on every affine segment.
    k, h = (list(map(F,z[key])) for key in ('knots','h'))
    moment = sum((b-a)*(a*x+(a+b)*(x+y)+b*y)/6 for a,b,x,y in zip(k,k[1:],h,h[1:]))
    cost = F(z['alpha']) + F(z['c0'])
    require(moment > 0 and cost+4*PI_HI*moment == q and
            Q(cost)+4*arb.pi()*Q(moment) < Q(q), 'objective enclosure')
    return dict(alpha=z['alpha'], c0=z['c0'], moment=canonical(moment),
                degree=12, nE=len(z['p']), nY=len(z['y']), knots=len(k),
                blocks=len(z['blocks']), slowest_rate=z['y'][0], slowest_coefficient=canonical(tail))


def corners(kernel):
    result = []
    for n in (30,18,10):
        t = Q(F(1,10**n))
        at = kernel.slice(t)
        for u in (128,1024,4096):
            val = kernel.residual(t,arb(u),at)
            require(val.is_finite() and val < 0, ('corner',n,u,val))
            result.append(dict(theta=f'1e-{n}', u=u, residual=val.str(48)))
    return dict(bits=192, corners=result, positive_violations=0)


def perturbations(record):
    # Remove exactly the two hats supporting the specified interior point.
    bad = copy.deepcopy(record)
    i = bisect_right(list(map(F,bad['knots'])),F(3,16))-1
    bad['h'][i:i+2] = ['0/1','0/1']
    yield 'interior', bad, F(13,16), F(3,16)

    # Reverse only the isolated slowest contact, keeping its diagonal cost.
    bad = copy.deepcopy(record)
    for block in bad['blocks']:
        if block['kind'] == 'Y' and block['mod'] == 'base':
            for row in block['factors']:
                if F(row[1]):
                    row[1] = canonical(-F(row[1]))
    yield 'extreme', bad, F(1,10**30), F(1024)

    # Append an independent d=6 ray with zero contact. The pair at t=1,
    # u=1024 has z=8 in a positive lobe of 12! L_12^(1/2).
    bad = copy.deepcopy(record)
    bad['p'].append('1/65536')
    width = len(bad['orders'])
    for block in bad['blocks']:
        if block['kind'] == 'E':
            for row in block['factors']+block['imag']:
                row.extend(['0/1']*width)
    dim = 1 + width*len(bad['p'])
    bad['blocks'].append(dict(kind='E',mod='base',parameter='0/1',
                              factors=[['0/1']*(dim-1)+['1024/1']],imag=[['0/1']*dim]))
    yield 'oscillatory', bad, F(1), F(1024)


def negative_tests(z):
    results = {}
    for name, spec, t, u in perturbations(z):
        path = f'neg_{name}.json'
        write_json(path,spec)
        parsed = strict(path)
        data, _, _ = protocol(parsed)
        proc = subprocess.run([BIN,'--conservative'],text=True,input=data,capture_output=True)
        lines = proc.stderr.splitlines()
        tag = 'positive residual '+name+' lower='
        require(proc.returncode == 1 and 'rational cost PASS' in proc.stdout and len(lines)==2
                and lines[0].startswith(tag) and lines[1]=='counterexample'
                and 0 < float(lines[0][len(tag):]) < math.inf, (name,proc.stdout,proc.stderr))
        kernel = Kernel(parsed)
        val = kernel.residual(Q(t),Q(u),kernel.slice(Q(t)))
        require(val.is_finite() and val > 0, ('Arb counterexample',name,val))
        lb = F(str(val.lower().fmpq()))
        lower = decimal(lb, max(25,25+len(str(lb.denominator))-len(str(lb.numerator))))
        require(0 < F(lower) <= lb, 'positive downward rounding')
        results[name] = dict(file=path, theta=canonical(t), u=canonical(u),
                             diagnostic=lines, exit_code=proc.returncode, bits=192,
                             arb_lower_exact=canonical(lb), arb_lower_decimal=lower,
                             residual=val.str(48))
        print('REJECT',lines[0],'Arb >=',lower,flush=True)
    require(len(results)==3,'missing rejection')
    return results


def binary_audit():
    """Inspect every decoded instruction and compare two ELF import listings."""
    asm = subprocess.check_output(['objdump','-d','--no-show-raw-insn',BIN],text=True)
    prefixes = set('data16 addr32 cs ds es fs gs ss lock bnd rep repz repnz repe repne '
                   'xacquire xrelease notrack'.split())
    instructions = Counter()
    for line in asm.splitlines():
        row = re.match(r'^\s*[0-9a-fA-F]+:\s*(.*)$',line)
        if row:
            tokens = row[1].lower().split()
            while tokens and (tokens[0] in prefixes or tokens[0].startswith('rex')):
                tokens.pop(0)
            require(tokens and re.fullmatch('[a-z][a-z0-9_.]*',tokens[0]), ('decode',line))
            instructions[tokens[0]] += 1
    require(instructions['sqrtsd'] and instructions['addsd'] and instructions['mulsd']
            and instructions['divsd'], 'missing SSE2 operations')
    fma = sum(n for m,n in instructions.items() if m.startswith(('vfmadd','vfmsub','vfnmadd','vfnmsub')))
    # All x87 mnemonics, including f[n]st*, f[n]init, fi*, fcmov* and
    # transcendental instructions, start with f (or the WAIT alias).
    x87 = sum(n for m,n in instructions.items() if m.startswith('f') or m=='wait')
    require(fma == x87 == 0, ('forbidden ISA',fma,x87))

    nm = subprocess.check_output(['nm','-u',BIN],text=True)
    elf = subprocess.check_output(['readelf','-Ws',BIN],text=True)
    imports = sorted(line.split()[-1] for line in nm.splitlines() if line.strip())
    und = {r[7] for line in elf.splitlines() if len(r:=line.split()) >= 8 and r[6]=='UND'}
    require(imports and imports == sorted(und), 'nm / readelf mismatch')
    symbols = Counter(s.partition('@')[0] for s in imports)
    # Also recognize finite, precision-suffixed and vector libm entry points.
    helpers = 'frexp ldexp nearbyint nextafter fegetround fesetround fetestexcept'.split()
    forbidden = re.compile(r'(?:exp\w*|log\w*|sin\w*|cos\w*|tan\w*|pow\w*|sqrt\w*|'
                           r'cbrt\w*|atan\w*|asin\w*|acos\w*|hypot\w*)')
    bad = []
    for symbol in symbols:
        base = re.sub(r'^_ZGV[^_]+_', '', symbol).lstrip('_')
        if forbidden.fullmatch(base):
            bad.append(symbol)
        elif not symbol.startswith(('_Z','_ITM_','_Unwind_','__')):
            require(symbol in helpers or symbol in ('memcpy','strlen','pthread_mutex_lock',
                                                    'pthread_mutex_unlock'),('unknown import',symbol))
    require(not bad and all(symbols[s] for s in helpers), ('external math / helpers',bad))
    print('ISA PASS',sum(instructions.values()),'instructions,',len(imports),'imports,',
          instructions['sqrtsd'],'sqrtsd',flush=True)
    return dict(fma=fma, x87=x87, external_transcendental_or_sqrt=len(bad),
                external_sqrt=sum('sqrt' in s for s in bad),
                external_transcendental=sum('sqrt' not in s for s in bad),
                sqrtsd=instructions['sqrtsd'], instructions=sum(instructions.values()),
                helper_import_counts={s:symbols[s] for s in helpers},
                imported_symbol_count=len(imports), imported_symbols=imports,
                nm_readelf_agree=True)


def run_cover(data, mode):
    require(mode in ('conservative','standard'), 'cover mode')
    start = monotonic()
    log = Path(mode+'.log')
    with log.open('w') as out:
        proc = subprocess.run([BIN,'--'+mode],input=data,stdout=out,stderr=subprocess.PIPE,text=True)
    wall = monotonic()-start
    lines = log.read_text().splitlines()
    expected = 'DCT conservative c/4 136' if mode=='conservative' else 'DCT standard c/2 24'
    require(len(lines) >= 5 and lines[:3] == [expected,'FE_UPWARD/FE_DOWNWARD and gradual underflow PASS',
                          'unit self-tests PASS'] and lines[3].startswith('rational cost PASS ')
            and lines[4]=='mixed alpha charge <= 0', ('verifier startup',mode,lines[:5],proc.stderr))
    return proc, lines, wall


def cover(data, mode, timings):
    print('Starting',mode,'cover',flush=True)
    proc, lines, wall = run_cover(data,mode)
    require(proc.returncode == 0 and not proc.stderr, (mode,proc.returncode,proc.stderr))
    tail = re.fullmatch(r'direct Delta tail / exp\(-a_min\*u\) <= (\S+) for u >= (\d+)',lines[5])
    small = re.fullmatch(r'small theta in \(0,(\S+)\] h floor (\S+); small-scale large-u tail PASS',lines[6])
    require(tail and small and float(tail[1]) < 0 and float(small[1]) > 0 and
            float(small[2]) > 0, 'tail or small scale')
    last = re.fullmatch(
        r'PASS covering \(0,1\] x \[0,infinity\); theta slabs (\d+) initial radial panels (\d+) '
        r'radial tail slabs (\d+) greatest cutoff (\d+) evaluated panels (\d+) accepted panels (\d+) '
        r'polynomial boxes visited (\d+) accepted polynomial leaves (\d+) absolute-envelope leaves (\d+) '
        r'final compact-cover leaves (\d+) total threads 2 tail_slab max_ratio_upper (\S+) '
        r'min_margin_lower (\S+) seconds (\S+)',lines[-1])
    require(last, ('cover termination',lines[-1]))
    slabs, radial, tails, cutoff, panels, accepted, boxes, leaves, coarse, total = map(int,last.groups()[:10])
    ratio, margin = map(float.fromhex,last.groups()[10:12])
    require(0 < ratio < 1 and margin > 0 and cutoff >= int(tail[2]) and tails==slabs+1 and
            total == leaves+coarse and leaves>0, 'continuum statistics')
    # The C++ map maximizes the upper endpoint in each band and breaks
    # ties lexicographically, independent of the order of the two workers.
    samples = [s.split()[1:] for s in lines if s.startswith('marginal ')]
    require(samples and all(len(s)==6 for s in samples), 'marginal cells')
    print(mode,'bands',len(samples), 'wall',wall,flush=True)
    timings[mode+'_wall_seconds'] = wall
    timings[mode+'_cpp_seconds'] = float(last[13])
    print(mode,lines[-1],flush=True)
    return dict(mode=mode, result='PASS', dct=lines[0], cost=lines[3], threads=2,
                theta_slabs=slabs, initial_radial_panels=radial, panels=panels,
                accepted_panels=accepted, polynomial_boxes=boxes, polynomial_leaves=leaves,
                absolute_envelope_leaves=coarse, leaf_count=total,
                tail_slab=dict(slabs=tails,max_ratio_upper=ratio,min_margin_lower=margin,
                               max_ratio_upper_hex=last[11],min_margin_lower_hex=last[12],
                               greatest_cutoff=cutoff),
                direct_tail_ratio_upper=float(tail[1]), direct_tail_from=int(tail[2]),
                small_theta=float(small[1]), h_floor=float(small[2]), marginal_cells=samples)


def certified(timings):
    z = strict(RECORD)
    data, q, tail = protocol(z)
    facts = comparison(q)
    facts.update(verify_record(z,q,tail))
    print('upper_exact',q,'decimal <=',facts['upper_decimal'],flush=True)
    kernel = Kernel(z)
    facts['hermitian_psd'] = gram_audit(kernel)
    facts['laguerre'] = laguerre_audit()
    facts['point_arb'] = corners(kernel)
    facts['negative_tests'] = negative_tests(z)
    coverage = {mode:cover(data,mode,timings) for mode in ('conservative','standard')}
    facts['coverage'] = coverage
    start = process_time()
    facts['marginal_audit'] = marginal_audit(kernel,coverage['conservative'])
    timings['marginal_cpu_seconds'] = process_time()-start
    require(timings['marginal_cpu_seconds'] <= 120,'Arb marginal budget')
    return facts


def fallback(timings):
    """Accept only reproduced mathematical failures of the full candidate ladder."""
    files = sorted(Path('failed_candidates').glob('*.json'))
    required = {'step340.json':'1.092336019893', 'step354.json':'1.092312879265'}
    require(required.keys() <= {f.name for f in files} and
            any(re.fullmatch(r'step\d+\.json',f.name) and int(f.stem[4:])>365 for f in files),
            'missing fallback candidates')
    failures = {}
    for path in files:
        z = strict(path)
        data, q, tail = protocol(z)
        if path.name in required:
            require(decimal(q,12,True)==required[path.name], 'fallback step mismatch')
        facts = comparison(q)
        facts.update(verify_record(z,q,tail))
        proc, lines, wall = run_cover(data,'conservative')
        diagnostics = proc.stderr.splitlines()
        require(proc.returncode==1 and diagnostics and any(s.startswith((
            'positive residual ', 'refinement limit ', 'unscaled Delta radial tail sign',
            'large-u tail cutoff','small scale floor','small scale large radius'))
            for s in diagnostics), ('expected conservative rejection',path.name,diagnostics))
        failures[path.name] = dict(**facts, dct=lines[0], cost=lines[3],
                                   exit_code=proc.returncode, diagnostic=diagnostics)
        timings[path.name+'_wall_seconds'] = wall
    return dict(failed_candidates=failures,retained_stage5_upper='1.092406402060',
                retained_verification='external baseline')


def main(mode):
    require(mode in ('verify','issue','issue-fallback'),'mode')
    start = monotonic()
    if mode == 'verify':
        expected = strict('summary.json')
        verdict = expected['verdict']
    else:
        verdict = FAIL if mode=='issue-fallback' else PASS
    require(verdict in (PASS,FAIL),'unsupported verdict')
    timings = {}
    isa = binary_audit()
    with ctx.workprec(192):
        primal = shell_proof()
        print('Full-spectrum lower',primal['E_lower'],'cube test vs C_PS',
              primal['cube_test_sign'],flush=True)
        facts = certified(timings) if verdict==PASS else fallback(timings)
    if verdict==PASS:
        gap = F(facts['upper_exact'])-F(primal['E_lower_exact'])
        require(gap > 0, 'inverted M1 bracket')
        facts['M1_bracket_width_exact'] = canonical(gap)
    timings['verification_wall_seconds'] = monotonic()-start
    result = dict(verdict=verdict, **facts, isa_audit=isa, primal_shell=primal,
                  primal_above_C1_established=False, timings_seconds=timings)
    write_json('computed.json',result)
    if mode=='verify':
        actual = strict('computed.json')
        # Only known timing keys are exempt. Compare the entire remaining tree
        # as typed JSON, including the certificate brackets and both cover logs.
        measured, recorded = actual.pop('timings_seconds'), expected.pop('timings_seconds')
        require(measured.keys()==recorded.keys() and
                all(type(v) in (int,float) and v>0 for v in recorded.values()),'timing schema')
        require(json.dumps(actual,sort_keys=True,allow_nan=False)==
                json.dumps(expected,sort_keys=True,allow_nan=False),'summary mismatch')
        print('All non-timing fields match summary.json',flush=True)
    print(verdict,json.dumps(timings,allow_nan=False),flush=True)


if __name__ == '__main__':
    main(sys.argv[1])
