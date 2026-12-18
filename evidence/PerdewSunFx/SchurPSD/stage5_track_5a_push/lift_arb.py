"""Algebraic lift checks and independent Fourier quadrature for the M1 witness."""
from fractions import Fraction as F
from flint import arb,acb,acb_mat,ctx
from point_arb import Q,adjoint,phase,laguerre
from certify_laguerre import require,PI_HI,canonical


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
                slowest_rate=K.z['y'][0],slowest_coefficient=slow.real.str(30))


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


# Restrict first to S_n={|x|<=n, 1/n<=a=rho^(1/3)<=n}. Compression of
# a locally trace-class 0<=gamma<=1 is a positive contraction there.
# L=|gamma|^2 is Schur PSD, L<=rho(x)rho(y), integral L dy<=rho(x).
# Fourier damping exp(-eps |k|^2) gives a positive Gram pairing with L
# (expand in the compressed natural orbitals and sum squared moduli).
# Its 00 contribution is at most c0 int_S rho^(4/3): use |phase|<=1,
# L/(ab)<=a^2 b^2<=(a^4+b^4)/2, and the heat kernel has mass one.
# For all other entries let eps -> 0 on S_n^2. The E and paired Y
# products have uniformly bounded L1 Fourier norms there. Single Y
# gives a constant times heat-convolved exp(-lambda r)/r <= 1/r
# up to that constant (Newton's theorem), locally integrable in 3D.
# Thus -int Foff L <= c0 int_S rho^(4/3). No diagonal regularity is used.
#
# For a>=b>0, t=b/a, u=ar, g=h/u, Foff=a*(u*A+B)/(tu), let
#   Kdual = alpha(a+b) + [a^7 g(ar)+b^7 g(br)]/(a^3 b^3) - 2 Foff.
# R=t^3 u/a (1/r - Kdual) is exactly the verified residual.
# Multiply Kdual>=1/r by L/2. The alpha term costs alpha int_S a^4.
# Using L<=a^3 b^3 in the nonnegative hats, integrating y over all
# space and substituting z=a(y-x) costs 4 pi int u h(u) du int_S a^4.
# Add the positive c0 cost above and take S_n up to {rho>0} monotonically;
# L=0 off that set. This covers arbitrary nonradial single-spin densities
# of such contractions with finite I; no assumption that rho is in L2.
def sign_audit(K,upper):
    require(ctx.prec==192,'Arb precision')
    p=arb.pi()
    # Independent Simpson integration, exact for each quadratic u h(u).
    moment=arb(0)
    for i in range(len(K.k)-1):
        a,b,x,y=map(Q,(K.k[i],K.k[i+1],K.h[i],K.h[i+1]))
        moment+=(b-a)*(a*x+(a+b)*(x+y)+b*y)/6
    alpha=K.alpha
    c0=Q(K.z['c0'])
    hats=4*p*moment
    require(alpha>0 and c0>0 and hats>0 and alpha+c0+hats<Q(upper)
            and (alpha+c0+4*Q(PI_HI)*moment).overlaps(Q(upper)),'cost signs')
    for b in K.z['blocks']:
        if b['kind']=='Y' and b['mod']=='base':
            isolated=[(x,v) for x,v in zip(b['factors'],b['imag']) if F(x[1]) or F(v[1])]
            require(len(isolated)==1,'isolated ray')
            re,im=isolated[0]
            require(list(map(F,re))==[F(1,32768),F(-1,8)]+[0]*(len(K.y)-1)
                    and not any(map(F,im)),'isolated slowest vector')
    # The slow 2x2 Gram has determinant 0. Its off-diagonal entries are
    # negative in both orientations, the diagonal costs are positive.
    v,w=Q('1/32768'),Q('-1/8')
    require(v*w==Q('-1/262144') and v*v*w*w==(v*w)**2,'slow Gram')
    y=K.y[0]
    for t in (arb(1),Q('1/2'),Q('1e-30')):
        for u in (Q('3/16'),arb(768),arb(1024),arb(4096)):
            require(v*w*y*y*((-y*u).exp()+t*t*(-y*t*u).exp())/(4*p)<0,'slow Y sign')
    # Exact 3D examples. Orthonormal ball indicators with local density
    # a_i^3 and occupation matrix G. Self Coulomb mean = 6/(5R).
    # Disjoint balls have cross mean 1/D by Newton's theorem.
    # The complex example has G_ii=1/2, G_12=i/4 (eigenvalues 1/4,3/4).
    examples=[]
    for name,scales,occ in [('radial',[arb(1)],arb(1)),
                            ('nonradial_complex',[arb(1),Q('1/2')],Q('1/2'))]:
        radii=[(3*occ/(4*p)).root(3)/a for a in scales]
        energy=sum(occ**2*3/(5*r) for r in radii)
        I=occ*sum(scales)
        pairs=[(a,a,Q('3/16')) for a in scales]
        if len(scales)==2:
            D=(arb(1)**2+arb(2)**2+arb(2)**2).sqrt()
            require(D>sum(radii) and 0<occ-Q('1/4')<occ+Q('1/4')<1,'disjoint contraction')
            energy+=Q('1/16')/D
            pairs.append((*scales,D))
        require(energy<(alpha+c0+hats)*I and min(radii)>Q('3/16'),'exchange cost')
        checks=[]
        for a,b,r in pairs:
            t,u=b/a,a*r
            at=K.slice(t)
            off=a*at(u)/(t*u)
            reverse=b*K.slice(1/t)(t*u)/u
            require(off.overlaps(reverse),'swapped labels')
            kernel=alpha*(a+b)+(a**7*K.hat(u)/u+b**7*K.hat(b*r)/(b*r))/(a*b)**3-2*off
            gap=kernel-1/r
            require(gap>0 and (gap*t**3*r+K.residual(t,u,at)).contains(0),'3D dual sign')
            checks.append(dict(a=a.str(8),b=b.str(8),r=r.str(8),gap=gap.str(30)))
        examples.append(dict(kernel=name,exchange_over_I=(energy/I).str(32),pointwise=checks))
    # Loewner order on arbitrary signed functions is stronger and false.
    # Take rho=1 on two unit balls at separation 4, f the difference
    # of the unit-mass uniform ball profiles. This density is realizable
    # by a contraction (e.g. finitely many orthogonal constant-modulus
    # orbitals on the union, with equal occupations summing to its volume).
    # The constant price pairs to zero. Coulomb gives 2*(6/5-1/4);
    # the hats cost <=2*hats*||f||_2^2 by Young, and Gram positivity
    # gives -2<Foff f,f> <= 2*c0*||f||_2^2. ||f||_2^2=3/(2 pi).
    signed_upper=2*(hats+c0)*3/(2*p)-2*(Q('6/5')-Q('1/4'))
    require(signed_upper<0,'scope of operator ordering')
    print('Arb 192 bits, dual signs and 3D exchange examples PASS',flush=True)
    return dict(bits=192,slowest_ray=['1/32768','-1/8'],slowest_diagonal_cost='1/1073741824',
                slowest_contact_exact=canonical(F(-1,262144)),negative_orientations=2,
                isolated=True,signed_yukawa_probes=12,alpha=K.z['alpha'],c0=K.z['c0'],
                hat_cost=hats.str(40),C=(alpha+c0+hats).str(45),examples=examples,
                majorization='pointwise for r>0; Schur pairing with |gamma|^2',
                operator_psd='F_off + c0 a^(-2) delta',
                loewner_Kdual_minus_coulomb=False,
                signed_two_unit_balls_distance_4_upper=signed_upper.str(32))
