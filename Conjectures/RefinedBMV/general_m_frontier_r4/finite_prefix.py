"""Independent integer expansion of the bordered determinant for the finite prefix."""
import ctypes as ct
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

class Z(ct.Structure):
    _fields_ = [('alloc',ct.c_int), ('size',ct.c_int), ('limbs',ct.c_void_p)]

lib = ct.CDLL('libgmp.so.10')
ptr = ct.POINTER(Z)
def bind(name, *types, result=None):
    f = getattr(lib, '__gmpz_' + name)
    f.argtypes, f.restype = types, result
    return f

init = bind('init',ptr)
clear = bind('clear',ptr)
load = bind('import',ptr,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p)
save = bind('export',ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ptr,result=ct.c_void_p)
add = bind('add',ptr,ptr,ptr)
sub = bind('sub',ptr,ptr,ptr)
mul = bind('mul',ptr,ptr,ptr)
power = bind('pow_ui',ptr,ptr,ct.c_ulong)
bits = bind('sizeinbase',ptr,ct.c_int,result=ct.c_size_t)
negative = bind('neg',ptr,ptr)

class Integer:
    def __init__(self, n=0):
        self.v=Z()
        init(self.v)
        if n:
            data=abs(n).to_bytes((abs(n).bit_length()+7)//8,'little')
            load(self.v,len(data),-1,1,0,0,data)
            if n<0: negative(self.v,self.v)
    def __del__(self):
        clear(self.v)
    def combine(self,other,op):
        if not isinstance(other,Integer): other=Integer(other)
        out=Integer()
        op(out.v,self.v,other.v)
        return out
    def __add__(self,other): return self.combine(other,add)
    __radd__=__add__
    def __sub__(self,other): return self.combine(other,sub)
    def __mul__(self,other): return self.combine(other,mul)
    __rmul__=__mul__
    def __pow__(self,n):
        out=Integer()
        power(out.v,self.v,n)
        return out
    def __int__(self):
        k=(bits(self.v,2)+7)//8
        data=ct.create_string_buffer(k)
        save(data,None,-1,1,0,0,self.v)
        return (-1 if self.v.size<0 else 1)*int.from_bytes(data.raw,'little')

edges=((0,1),(0,2),(1,2))
unit=tuple(tuple(int(k==j) for k in range(3)) for j in range(3))
zero=(0,0,0)

@cache
def border_terms():
    # 2*C( n+3,3 ) times each M, v, c entry. Leave each W as a symbol.
    w=lambda *i: tuple(sorted(i))
    vs=[w(i,i,*[k for k in range(3) if i!=k]) for i in range(3)]
    mat=[[[] for _ in range(4)] for _ in range(4)]
    for e,(i,j) in enumerate(edges):
        k=3-i-j
        p=unit[e]
        mat[i][i].append((p,w(i,i,i,j),2))
        mat[j][j].append((p,w(i,j,j,j),2))
        mat[i][j]=mat[j][i]=[(p,w(i,i,j,j),1)]
        mat[3][3].extend([(tuple(2*t for t in p),w(i,i,j,j),1),
                          (tuple(1-t for t in p),vs[k],2)])
    for i in range(3):
        mat[i][3]=[(zero,vs[i],2)]
        mat[3][i]=[((1,1,1),vs[i],2)]
    terms=defaultdict(int)
    for pi in permutations(range(4)):
        sign=(-1)**sum(pi[i]>pi[j] for i,j in combinations(range(4),2))
        for factors in product(*(mat[i][pi[i]] for i in range(4))):
            powers,slots,mults=zip(*factors)
            terms[tuple(map(sum,zip(*powers))),tuple(sorted(slots))]+=sign*prod(mults)
    return {k:t for k,t in terms.items() if t}

@cache
def emission(p,pi):
    # q[pi[0]]=X+Y+Z, q[pi[1]]=Y+Z, q[pi[2]]=Z.
    a,b,c=(p[j] for j in pi)
    return {(i,j,5-i-j):comb(a,i)*comb(a-i+b,j)
            for i in range(a+1) for j in range(a-i+b+1)}

def verify(n):
    deg=30*n
    count=comb(n+3,3)
    # l1 bounds use roots <= 3 at u=w=1 (4 is a convenient majorant).
    mult=sum(abs(t) for t in border_terms().values())
    height=mult*(2*count)**4*4**deg*3**5
    width=(height.bit_length()+8)//8
    stride=deg+1
    base=1<<(8*width)
    u,w=Integer(base),Integer(base**stride)
    root=(Integer(1),u+1,u+w+1)
    root4=[r**4 for r in root]
    @cache
    def W(slot):
        h=[Integer(1)]+[Integer() for _ in range(n)]
        for i in slot:
            for k in range(1,n+1): h[k]=h[k]+root4[i]*h[k-1]
        return h[n]-(prod(root[i] for i in slot)**n)*count
    pol={}
    for (p,slots),factor in border_terms().items():
        assert sum(p)==5 and max(p)<=4
        value=prod(W(slot) for slot in slots)*factor
        pol[p]=pol.get(p,0)+value
    g=[(root[j]-root[i])*root[j]**(2*n-1) for i,j in edges]
    gp=[[v**k for k in range(5)] for v in g]
    for p in pol: pol[p]=pol[p]*prod(gp[j][4-p[j]] for j in range(3))
    size=1+deg*stride
    ones=((1<<(8*width*size))-1)//(base-1)
    signbits=ones*(base//2)
    positives=0
    for pi in permutations(range(3)):
        factors=defaultdict(list)
        for p,val in pol.items():
            for key,f in emission(p,pi).items():
                factors[key].append((f,val))
        for row in factors.values():
            v=int(sum(f*p for f,p in row))
            if v<0 or v.bit_length()>8*width*size or v&signbits:
                raise ArithmeticError(('negative packed coefficient',n,pi))
            positives+=((v+signbits-ones)&signbits).bit_count()
    return dict(n=n,positive=positives,negative=0,sectors=6,degree=deg)

if __name__=='__main__':
    import sys,json
    for n in map(int,sys.argv[1:]):
        print(json.dumps(verify(n)),flush=True)
