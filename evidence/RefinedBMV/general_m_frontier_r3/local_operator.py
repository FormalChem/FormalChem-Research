"""Rational checks and numerical verification of the dimension-free dyadic arc bound."""
import json
from fractions import Fraction as Q
from itertools import product
import numpy as np


def radius(m):
    tail_constant=96*4**(m-2)*m*(m-1)
    return Q(1,8*m*(m+1)*729*tail_constant)


def symbolic_checks():
    # Coefficients of a^j b^(m-j) in the Dirichlet and balanced expansions.
    for m in range(3,33):
        direct=[Q(m-1,2)]+[-1]*(m-1)+[Q(m-1,2)]
        comm=[0]*(m+1)
        sos=[0]*(m-1)
        for j in range(1,m):
            comm[0]+=Q(1,2)
            comm[m]+=Q(1,2)
            comm[j]-=Q(1,2)
            comm[m-j]-=Q(1,2)
            for u in range(j):
                for v in range(m-j):
                    sos[u+v]+=Q(1,2)
        expanded=[0]*(m+1)
        for i,c in enumerate(sos):
            for shift,t in enumerate((1,-2,1)):
                expanded[i+shift]+=t*c
        assert direct==comm==expanded
        assert all(2*sos[u]==(u+1)*(m-1-u) for u in range(m-1))
        assert all(2*comm[j]*Q(1,2*m*(m+1))==(Q(1,m+1)-Q(1,m)) for j in range(1,m))
        for a,b in product(range(-5 if m%2==0 else 0,6),repeat=2):
            val=sum(c*a**j*b**(m-j) for j,c in enumerate(comm))
            assert val*2>=(a-b)**2*max(abs(a),abs(b))**(m-2)
        assert Q(4,3)**7/16<Q(1,2)
        assert 2*Q(3**7,6)==729
        assert radius(m)*729*96*4**(m-2)*m*(m-1)==Q(1,8*m*(m+1))
    for m in (3,4,5,6,8,12,32):
        print(json.dumps(dict(exact='quadratic_polynomial_and_tail',m=m,radius=str(radius(m)),
                              centered_gap_lower=str(Q(1,8*m*(m+1))))))


def spectral_energy(b,k,m):
    a=b[:,None]
    c=b[None,:]
    gap=c-a
    rad=np.maximum(abs(a),abs(c))
    energy=float(np.sum(abs(k)**2*gap**2*rad**(m-2)))
    d=sum((a**j-c**j)*(a**(m-j)-c**(m-j)) for j in range(1,m))/2
    second=np.sum(abs(k)**2*d)/(2*m*(m+1))
    return energy,float(second)


def second_by_compositions(b,k,m,n):
    # Gap moments give the coefficient of a double insertion in the same
    # exponential, or in two distinct exponentials. Evaluate from traces.
    # Uniform weak compositions: falling factorial moments of one/two cells.
    diag_var=Q(m-1,m*m*(m+1))
    cross_var=-Q(1,m*m*(m+1))
    factor=Q(1) if n is None else 1+Q(m,n)
    scalar=(b**m)@np.diag(k@k)
    total=m*float(factor*diag_var)*scalar/2
    for j in range(1,m):
        total+=m*float(factor*cross_var)*np.trace((k*b**j)@(k*b**(m-j)))/2
    return float(total.real)


def trace_word(k,b,word):
    f=np.eye(len(b),dtype=complex)
    for ch in word:
        f=f@k if ch=='K' else f*b
    return np.trace(f)


def marked_trace(b,k,c,marks,exponents,m,energy,full=False):
    length=len(exponents)
    mats=[c if i in marks else k for i in range(length)]
    def calc(masks):
        val=np.eye(len(b),dtype=complex)
        for j,g in enumerate(exponents):
            val=(val*(masks[j]*b**g))@mats[j]
        return np.trace(val)
    raw=calc([np.ones(len(b))]*length)
    word_bound=192*4**(m-2)*length**5*energy
    assert abs(raw)<=word_bound*(1+1e-10)
    if not full:return float(abs(raw)/word_bound)
    # Replay the first-exit projection expansion for each arc. All indices
    # refer to vertices; an edge j leads from j to j+1 cyclically.
    mag=abs(b)
    nonzero=mag[mag>0]
    scales=range(int(np.floor(np.log2(min(nonzero)))),int(np.floor(np.log2(max(nonzero))))+1)
    recovered=0j
    shell_energy=0.
    for ell in scales:
        R=2.**ell
        hmask=(np.maximum(mag[:,None],mag[None,:])>=R/2)&(np.maximum(mag[:,None],mag[None,:])<2*R)
        reserve=np.linalg.norm(c*hmask)**2
        shell_energy+=R**(m-2)*reserve
        for anchor in range(length):
            rings=[mag<(R if j<anchor else 2*R) for j in range(length)]
            rings[anchor]=rings[anchor]&(mag>=R)
            def options(direction):
                paths=[]
                j=anchor
                held={}
                for t in range(1,length+1):
                    edge=j if direction==1 else (j-1)%length
                    if edge in marks:
                        paths.append((held.copy(),edge,False))
                        break
                    j=(j+direction)%length
                    threshold=R*(1-t/(2*length))
                    paths.append((held | {j:mag<threshold},edge,True))
                    held[j]=mag>=threshold
                return paths
            for case1,case2 in product(options(1),options(-1)):
                mask=rings.copy()
                for conditions,edge,fail in (case1,case2):
                    for j,q in conditions.items():mask[j]=mask[j]&q
                for conditions,edge,fail in (case1,case2):
                    cut=np.ix_(mask[edge],mask[(edge+1)%length])
                    hs=np.linalg.norm(mats[edge][cut])
                    if fail:
                        assert hs<=(2*length/R)*np.linalg.norm(c[cut])*(1+1.e-10)+1.e-15
                    assert np.linalg.norm(c[cut])<=np.sqrt(reserve)*(1+1.e-12)+1.e-15
                val=calc(mask)
                assert abs(val)<=(2*R)**(m-2)*(8*length)**2*reserve*(1+1.e-9)+1.e-12
                recovered+=val
    assert shell_energy<=3*2**(m-2)*energy*(1+1.e-10)
    assert abs(raw-recovered)<=2.e-10*max(1,abs(raw))
    return float(abs(raw)/word_bound)


def run():
    symbolic_checks()
    rng=np.random.default_rng(260311)
    for d in (10,20,50):
        for m in (3,4,5,6,7,8,10):
            for signed in ([False,True] if m%2==0 else [False]):
                b=2.**rng.uniform(-7,0,d)
                b[0]=0
                if signed:b[1::2]*=-1
                # Work in the B eigenbasis; the relative eigenbasis is generic.
                mat=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
                k=mat+mat.conj().T
                k/=max(abs(np.linalg.eigvalsh(k)))*(1+1e-14)
                c=k*b-b[:,None]*k
                energy,second=spectral_energy(b,k,m)
                s=sum(-np.trace((k*b**j-b[:,None]**j*k)@
                                (k*b**(m-j)-b[:,None]**(m-j)*k)) for j in range(1,m)).real
                assert abs(second-s/(4*m*(m+1)))<=1.e-11*second
                assert second>=energy/(4*m*(m+1))*(1-1.e-12)
                if not signed:
                    sos=sum((u+1)*(m-1-u)*np.linalg.norm(b[:,None]**(u/2)*c*b**((m-2-u)/2))**2
                            for u in range(m-1))
                    assert abs(s-sos)<=1.e-10*s
                errors=[]
                for n in (1,2,3,4,5,10,100,None):
                    rhs=second*(1 if n is None else 1+m/n)
                    errors.append(abs(second_by_compositions(b,k,m,n)-rhs)/rhs)
                assert max(errors)<1.e-11
                ratios=[]
                for length in (3,4,5,8,12):
                    for trial in range(4):
                        marks=set(rng.choice(length,size=2,replace=False))
                        powers=rng.multinomial(m-2,[1/length]*length)
                        ratios.append(marked_trace(b,k,c,marks,powers,m,energy,
                                      trial==0 and length in (3,5) and m in (3,4,6)))
                        word=['K']*length+['B']*m
                        rng.shuffle(word)
                        first=trace_word(k,b,word)
                        rng.shuffle(word)
                        secondword=trace_word(k,b,word)
                        assert abs((first-secondword).real)<=96*4**(m-2)*m*(m-1)*length**7*energy
                print(json.dumps(dict(d=d,m=m,B='indefinite' if signed else 'PSD',
                                  quadratic_coefficient=second,energy=energy,max_second_relative_error=max(errors),
                                  max_marked_trace_over_bound=max(ratios),word_pairs=len(ratios))),flush=True)
if __name__=='__main__':
    run()
