"""Two scalar comparisons give phase-unrestricted quintic positivity."""
from quintic import SLOTS
from affine import source,finite,uniform
import argparse,json

def row(c,kind):
    out=[]
    for k in SLOTS:
        if min(k):
            out.append(-1 if max(k)==3 else -2)
        else:
            missing=k.index(0)
            out.append(c if (missing==1)==(kind=='outer') else 0)
    return tuple(out)

def sectors(c):
    for a,b in [(1,0),(0,1)]:
        raw,_=source(row(c,'adjacent'))
        co={(i+a*j,j+b*i,p+a*q,q+b*p):v for (i,j,p,q),v in raw.items()}
        N=41
        for axis in (sorted({(i,p) for i,j,p,q in co}),sorted({(j,q) for i,j,p,q in co})):
            N=max(N,max((p-q)//(j-i)+1 for (i,p),(j,q) in zip(axis,axis[1:]) if i!=j))
        z=dict(c=c,shear=[a,b],N=N,finite_negative=sum(finite(co,n)[2] for n in range(1,N)))
        if not z['finite_negative']:
            z['uniform']=uniform(co,N)
        print(json.dumps(z,separators=(',',':')),flush=True)

def run(c):
    for kind in ['outer','adjacent']:
        r=row(c,kind)
        co,den=source(r)
        small=[finite(co,n) for n in range(1,41)]
        out={'c':c,'kind':kind,'row':r,'den':den,'finite_negative':sum(z[2] for z in small)}
        if not out['finite_negative']:
            out['uniform']=uniform(co,41)
        print(json.dumps(out,separators=(',',':')),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('constants',nargs='+',type=int)
    p.add_argument('--sectors',action='store_true')
    opts=p.parse_args()
    for c in opts.constants:
        (sectors if opts.sectors else run)(c)
