"""Check signed-matrix candidates and phase examples directly from trace powers."""
from verify import *
def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def trace(A):return sum(row[i] for i,row in enumerate(A))
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def ident(d):return [[int(i==j) for j in range(d)] for i in range(d)]
def diag(xs):return [[v*int(i==j) for j in range(len(xs))] for i,v in enumerate(xs)]
def trace_power(A,m):
    out=ident(len(A))
    for _ in range(m):out=mm(out,A)
    return trace(out)
def word_sum(A,B,n,m):
    # Sum of all words with exactly i copies of B, by appending the last letter.
    d=len(A);z=diag([0]*d);layers=[ident(d)]+[z]*m
    for _ in range(n+m):
        layers=[add(mm(v,A),mm(layers[i-1],B)) if i else mm(v,A) for i,v in enumerate(layers)]
    return trace(layers[m])
def det(M):
    return sum((1 if p in [(0,1,2),(1,2,0),(2,0,1)] else -1)*prod(M[i][p[i]] for i in range(3))
           for p in __import__('itertools').permutations(range(3)))

def gaussian_mm(A,B):
    a,b=A;c,d=B
    return ([[x-y for x,y in zip(r,s)] for r,s in zip(mm(a,c),mm(b,d))],add(mm(a,d),mm(b,c)))
def gaussian_add(A,B):return add(A[0],B[0]),add(A[1],B[1])
def gaussian_power(A,n):
    z=diag([0]*len(A[0]));R=ident(len(z)),z
    for _ in range(n):R=gaussian_mm(R,A)
    return R
def signed():
    cases=read('hermitian_search.json')
    assert len(cases)==8 and sum(r['starts'] for r in cases)==256
    for q in cases:
        a,rb,ib=q['best'];d=len(a);z=diag([0]*d);s=10**9
        A=diag([round(s*h) for h in a]),z
        B=tuple([[round(s*v) for v in line] for line in mat] for mat in (rb,ib))
        assert all(B[0][i][j]==B[0][j][i] and B[1][i][j]==-B[1][j][i] for i,j in product(range(d),repeat=2))
        layer=[(ident(d),z)]+[(z,z)]*6
        for _ in range(12):
            layer=[gaussian_add(gaussian_mm(v,A),gaussian_mm(layer[i-1],B)) if i else gaussian_mm(v,A) for i,v in enumerate(layer)]
        v=gaussian_power(gaussian_mm(A,B),6)
        assert trace(v[1])==trace(layer[6][1])==0
        numerator=trace(layer[6][0])-924*trace(v[0])
        assert numerator>=0
        report(check='rationalized_hermitian_candidate',d=d,complex=q['complex'],starts=q['starts'],normalized_defect=str(Q(numerator,924*s**12)))

def phase_walks():
    from collections import Counter
    classes=Counter()
    for w in product(range(3),repeat=5):
        arrows=Counter(zip(w,w[1:]+w[:1]))
        shift=[arrows[i,j]-arrows[j,i] for i,j in ((0,1),(1,2),(2,0))]
        assert shift[0]==shift[1]==shift[2] and abs(shift[0])<=1
        if len(set(w))==1:continue
        off=sum(c for (i,j),c in arrows.items() if i!=j)
        tri=abs(shift[0])
        # v^2 D(B)-D(C) in units of the unsigned monomial, tau=-v^3 R.
        raw=Counter();raw[2+3*tri]+=(-1)**tri;raw[off]-=(-1)**tri
        desired={2:1,4:-1} if off==4 else {3:1,5:-1} if off==3 else {}
        assert all(raw[k]==desired.get(k,0) for k in set(raw)|set(desired))
        classes[off]+=1
    assert sum(classes.values())==240
    report(check='real_comparison',oriented_nonconstant_walks=240,by_offdiagonal_steps=classes,comparison_polynomial_residual=0)

def examples():
    # Full-rank branch with fixed unit diagonals and all moduli 1/4.
    r=Q(1,4);absolute=-r**3;floor=(3*r*r-1)/2
    assert floor<absolute and 1+2*absolute-3*r*r==Q(25,32)
    # Complex rank-two Gram: vectors (1,0), (3/5,4/5), (3/5,4*(-3+4i)/25).
    p=Q(9,25);q=Q(3**2+64**2,125**2);tau=Q(-27,3125)
    assert p<1 and q<1 and 1+2*tau-2*p-q==0 and tau<0 and tau**2<p*p*q
    report(check='fixed_phase_fibers',real_full_rank_min_determinant='25/32',complex_rank_two_min_tau=str(tau),real_rank_two_in_second_fiber=False)
    root=[3,2,1]
    B=[[1,-6,-4],[-6,117,-12],[-4,-12,32]]
    assert det(B)==0 and all(B[i][i]*B[j][j]>B[i][j]**2 for i,j in combinations(range(3),2))
    C=[r[:] for r in B];C[2][2]+=1;assert det(C)==81
    for n in (6,7,8):
        def raw(b):
            return Q(word_sum(diag([t**5 for t in root]),b,n,5),comb(n+5,5))-trace_power(mm(diag([t**n for t in root]),b),5)
        u,v=raw(B),raw(C)
        delta=comb(n+4,4)*(v-u)
        assert 0<v<u and delta.denominator==1
        report(check='real_schur_diagonal',n=n,rank_two_normalized_defect=str(u),rank_three_normalized_defect=str(v),unnormalized_change=int(delta))
    # coefficient [xy] for roots (1,1+x,(1+x)(1+y)), direct dual numbers
    # equivalent to exact mixed derivatives. The simple fixed B is integral.
    M=[[2,-2,-1],[-2,8,-2],[-1,-2,2]];assert det(M)==0
    for n in (6,7,8):
        coeff=0
        for w in product(range(3),repeat=5):
            cyclic=prod(M[i][j] for i,j in zip(w,w[1:]+w[:1]))
            d=0
            for pows in powers(n,5):
                p=sum(v for v,i in zip(pows,w) if i>0);q=sum(v for v,i in zip(pows,w) if i==2)
                d+=25*p*q
            d-=comb(n+4,4)*n*n*(5-w.count(0))*w.count(2)
            coeff+=cyclic*d
        assert coeff<0
        report(check='integer_PSD_root_coefficient',n=n,mixed_coefficient=coeff)
def binary():
    for k,g in enumerate(read('binary.json'),2):
        x=[Q(g.get(str(i),0)) for i in range(len(paths(6,2)[1]))]
        def w(s):
            j=sum(s)
            return comb(11,6-k)*sum(prod(a**r for a,r in zip(s,ex)) for ex in powers(k,6))-462*comb(j,k)
        count=path_identity(6,2,x,w);p=0
        for M in gram_matrices(6,2,x,True):
            f=factor(M);confirm(M,f);p+=len(M)
        report(check='arbitrary_binary_spectrum',shift_degree=k,pivots=p,labeled_nonconstant_words=count,polynomial_residual=0,ldl_matrix_residual=0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    signed();phase_walks();examples();binary()
