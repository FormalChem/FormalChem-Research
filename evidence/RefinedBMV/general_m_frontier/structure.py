"""Exact scalar certificates, matrix identities, and counterexamples to auxiliary claims."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
import json
import numpy as np


def h(nodes,n):
    c=[1]+[0]*n
    for x in nodes:
        for i in range(1,n+1):
            c[i] += x*c[i-1]
    return c[n]


def w(roots,n):
    m=len(roots)
    return Q(h([s**m for s in roots],n),comb(n+m-1,m-1))-prod(roots)**n


def mat(x):
    return np.array(x,dtype=object)


def power(a,n):
    return np.linalg.matrix_power(a,n)


def tr(a):
    return int(np.trace(a))


def word_sum(a,b,n,m):
    table={(0,0):np.eye(len(a),dtype=object)}
    for i,j in product(range(n+1),range(m+1)):
        if i+j:
            value=table[i-1,j]@a if i else np.zeros_like(a)
            if j:
                value=value+table[i,j-1]@b
            table[i,j]=value
    return tr(table[n,m])


def mean(a,b,n,m):
    return Q(word_sum(a,b,n,m),comb(n+m,n))


def quartic_coefficients():
    rows=[]
    for j in range(11):
        c=comb(j+3,3)
        a=Q(1,c)-Q(1,4)**j
        b=(Q(j+1,c)-Q(1,2)**j)/2
        d=Q(comb(j+2,2),c)-Q(3,4)**j
        assert (not (a or b or d)) if j<2 else (a>0 and a*d>b*b)
        rows.append(dict(j=j,entries=list(map(str,(a,b,d))),det=str(a*d-b*b)))
    for k in (1,3):
        assert Q(k,4)**10 <= Q(1,4)*Q(comb(10+k-1,k-1),comb(13,3))
    return rows


def two_spectrum():
    b=mat([[1,2,0,-1],[2,-3,1,2],[0,1,1,3],[-1,2,3,1]])
    low, cross, high=b[:2,:2],b[:2,2:],b[2:,2:]
    x,y=low@cross,cross@high
    a=mat(np.diag([1,1,16,16]))
    rows=[]
    for n in range(1,25):
        ws=[w((2,)*k+(1,)*(4-k),n) for k in (1,2,3)]
        mixed=4*ws[0]*tr(x.T@x)+4*ws[2]*tr(y.T@y)+4*ws[1]*tr(x.T@y)
        rhs=tr(power(mat(np.diag([1,1,2**n,2**n]))@b,4))
        defect=mean(a,b,n,4)-rhs
        assert defect==mixed+2*ws[1]*tr(power(cross.T@cross,2))
        assert ws[0]*ws[2]>(ws[1]/2)**2
        rows.append(dict(n=n,defect=str(defect)))
    return rows


def sign_separation():
    b=mat(np.diag([-3,-1,0,2]))
    c=mat([[3,1,0,-1],[1,2,1,0],[0,1,3,1],[-1,0,1,2]])
    rows=[]
    for r in range(1,17):
        a=power(c,2*r)
        g=lambda x,y: Q(sum(x**j*y**(2*r-j) for j in range(2*r+1)),2*r+1)
        for s,t in product(range(-4,5),repeat=2):
            assert g(s,t)>=(abs(s*t)**r if s*t>0 else 0)
            if s*t<0:
                assert g(s,t)==Q(s**(2*r+1)-t**(2*r+1),(2*r+1)*(s-t))
        lhs=mean(a,b,2,2*r)
        assert lhs==sum(a[i,j]**2*g(b[i,i],b[j,j]) for i,j in product(range(4),repeat=2))
        pieces=[mat(np.diag([max(sign*x,0) for x in b.diagonal()])) for sign in [1,-1]]
        rhs=tr(power(c@b@c,2*r))
        separated=sum(tr(power(c@p@c,2*r)) for p in pieces)
        bound=sum(tr(power(a@power(p,r),2)) for p in pieces)
        assert lhs>=bound>=separated>=rhs
        rows.append(dict(r=r,lhs=str(lhs),sign_kernel_bound=str(bound),
                         separated_trace=str(separated),rhs=str(rhs)))
    return rows


def binary_bmv():
    v=mat([[1,2,0],[1,-2,1],[2,1,-1],[0,1,2]])
    b=v@v.T
    p=mat(np.diag([0,0,1,1]))
    q=np.eye(4,dtype=object)-p
    rows=[]
    for m in (4,5,6,7,8):
        # X=v^T Qv and Y=v^T Pv share the coefficient traces of (Q+tP)B.
        co=[word_sum(v.T@q@v,v.T@p@v,m-k,k) for k in range(m+1)]
        assert min(co)>=0
        for n in (1,3,5,8,13):
            a=q+2**m*p
            rhs=tr(power((q+2**n*p)@b,m))
            defect=mean(a,b,n,m)-rhs
            assert defect==sum(co[k]*w((2,)*k+(1,)*(m-k),n) for k in range(m+1))
        rows.append(dict(m=m,count_coefficients=co))
    return rows


def obstructions():
    a=mat([[1,20,210],[20,402,4240],[210,4240,44903]])
    b=mat([[36501,-3820,190],[-3820,401,-20],[190,-20,1]])
    def minors(x):
        a,b,c=x[0]
        _,d,e=x[1]
        _,_,f=x[2]
        return [a,a*d-b*b,a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-d*c)]
    assert min(minors(a)+minors(b))>0
    data=[]
    gram=mat([[1,1,1],[1,10,-8],[1,-8,10]])
    for m in [4,5,6]:
        word='A'*(m-1)+'BA'+'B'*(m-1)
        trace=tr(power(a,m-1)@b@a@power(b,m-1))
        assert trace<0
        signed=sum(prod(gram[w[i-1],w[i]] for i in range(m))
                   for w in product(range(3),repeat=m) if w.count(1)==w.count(2)==1)
        assert signed==m*(m-1-18)<0
        pin_a=mat(np.diag([1,2]))
        pin_b=mat([[2,1],[1,2]])
        pin=tr(power(2*pin_a,m))
        rhs=tr(power(pin_a@pin_b,m))
        assert pin<rhs
        assert mean(pin_a,pin_b,m,m)>=rhs
        data.append(dict(m=m,n=m,word=word,word_trace=trace,
                     balanced_word=tr(power(a@b,m)),three_colour_coefficient=signed,
                     pinched=pin,balanced_in_pinching_example=rhs,
                     averaged_in_pinching_example=str(mean(pin_a,pin_b,m,m))))
    full=mat([[1000,900,10],[900,1000,-1],[10,-1,10]])
    cut=full.copy()
    cut[2,:2]=cut[:2,2]=0
    assert min(minors(full))>0
    counter=[]
    for m in (4,5,6,8):
        for signs in ([1,4,-1],[2,8,1]):
            bdiag=mat(np.diag(signs))
            difference=mean(full,bdiag,3,m)-mean(cut,bdiag,3,m)
            assert difference<0
            counter.append(dict(n=3,m=m,bdiag=signs,defect=str(difference)))
    return dict(two_block_pinching=dict(A=full.tolist(),compressed=cut.tolist(),
                leading_minors=minors(full),rows=counter),word_A=a.tolist(),word_B=b.tolist(),leading_minors=[minors(a),minors(b)],
                colours_gram=gram.tolist(),pinch_A=[[1,0],[0,2]],pinch_B=[[2,1],[1,2]],rows=data)


def raw_kernels():
    out=[]
    for m,ns in [(4,range(1,25)),(5,[3,4,5,6,7,8,10]),(6,[3,4,5,6,7,8,9,12]),(8,[4,5,6,7,8,9,12])]:
        for n in ns:
            # Root variables 1,2 correspond to physical values 1,2^m.
            off=w((2,)+(1,)*(m-1),n)
            diag=w((2,2)+(1,)*(m-2),n)
            assert off>0 and diag>0
            item=dict(n=n,m=m,raw_anchor_block=[["0",str(off)],[str(off),str(diag)]],
                      determinant=str(-off**2))
            if m%2==0:
                alt=w((1,2)*(m//2),n)
                item.update(pair_flat_offdiag=str(alt),pair_flat_det=str(-alt**2))
            out.append(item)
    return out


def hessian():
    samples=[]
    for m in (4,5,6):
        b=mat(np.diag([-2,-1,3] if m%2==0 else [0,1,3]))
        x=mat([[2,1,-1],[1,1,2],[-1,2,3]])
        h2=m*m*tr(x@x@power(b,m))-m*sum(tr(x@power(b,j)@x@power(b,m-j)) for j in range(m))
        assert h2>0
        for n in (3,5,7):
            # [t^2] from polynomial products with e^(tX) truncated at degree two.
            def append(series,letter):
                return [sum((series[j]@letter[k-j] for j in range(k+1)),np.zeros_like(x)) for k in range(3)]
            one=np.eye(3,dtype=object)
            zero=np.zeros_like(x)
            expx=[one,x,Q(1,2)*(x@x)]
            eb=[b,zero,zero]
            table={(0,0):[one,zero,zero]}
            for i,j in product(range(n+1),range(m+1)):
                if i+j:
                    l=append(table[i-1,j],expx) if i else [zero]*3
                    r=append(table[i,j-1],eb) if j else [zero]*3
                    table[i,j]=[left+right for left,right in zip(l,r)]
            p=Q(n,m)
            rhs=[one,zero,zero]
            for _ in range(m):
                rhs=append(rhs,[b,p*x@b,p*p/2*(x@x@b)])
            value=Q(np.trace(table[n,m][2]),comb(n+m,m))-np.trace(rhs[2])
            assert value==Q(n*(n+m),2*m*m*(m+1))*h2
            samples.append(dict(n=n,m=m,quadratic_coefficient=str(value)))
    return samples


if __name__=='__main__':
    print(json.dumps(dict(binary_quartic_gram_taylor=quartic_coefficients(),
        binary_quartic_matrix=two_spectrum(),two_A_all_even=sign_separation(),
        binary_psd_bmv=binary_bmv(),auxiliary_counterexamples=obstructions(),
        raw_psd_obstructions=raw_kernels(),local_hessian=hessian()),indent=2))
