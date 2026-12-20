import kernel as k
from kernel import *
from refine import parse
from summary import combine
from gmpy2 import mpz
BITS=384
def compact_source():
    return source().replace('1 <<< 512','1 <<< '+str(BITS)).replace('<<< 76800','<<< '+str(150*BITS)).replace('<<< 511','<<< '+str(BITS-1)).replace('<<< 2560','<<< '+str(5*BITS)).replace('<<< 12800','<<< '+str(25*BITS)).replace('let scale : Int := (g.den*b.den : Nat)','''let q := Nat.lcm (Nat.lcm g.den b.den) W.natAbs
      let scale : Int := Int.ofNat (q / W.natAbs)''').replace('(g.num*b.den*W) (b.num*g.den*W)','(g.num*(q/g.den : Nat)) (b.num*(q/b.den : Nat))')
def intervals(box,plane,ang,k,d,W):
    i,j=geo.PAIRS[k]
    l,h,L,H=[int(a*d) for a in box[i]+box[j]]
    g,b=ang
    q=math.lcm(g.denominator,b.denominator,W)
    u,v,m,g,b=[int(a*q) for a in (*plane,g,b)]
    xx=2*(l+h);yy=2*(L+H);rr=4*d
    boundP=(abs(m)*rr+abs(u)*xx+abs(v)*yy+(abs(g)+4*abs(b))*rr)*1024**2
    bound=((2*(xx**2+yy**2)+5*rr**2)*q*1024**2)**2*1024+4*(xx+yy)**2*1024*boundP**2
    if bound.bit_length()>=BITS:raise ValueError(('bits',bound.bit_length()))
    B=mpz(1)<<BITS; X=B;Y=B**5;T=B**25;mask=((B**150-1)//(B-1))<<(BITS-1)
    x=(l+h*X)*(1+Y);y=(L+H*Y)*(1+X);r=d*(1+X)*(1+Y)
    w=512*(1+T);n=x*x+y*y
    C=((2*n+5*r*r)*q*w*w)**2*w
    def go(a,z):
        t=(a-512)+(z-512)*T
        D=n*w-2*x*y*t
        P=(m*r+u*x+v*y)*w*w-g*r*t*w+b*r*(3*t*t-w*w)
        return ((C-4*D*P*P+mask)&mask)==mask
    ends=[];a=0
    while a<1024:
        h=1024;l=a
        if go(a,h):l=h
        else:
            while h-l>1:
                m1=(l+h)//2
                if go(a,m1):l=m1
                else:h=m1
        if l==a:raise ValueError(('cover',k,a))
        a=l;ends.append(a)
    return sum(a<<(11*i) for i,a in enumerate(ends)),len(ends)
def inputs():
    roots,n,l,m,a,z=data()
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    keep=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    accepted={p for p,r in rows.items() if r.get('needs_sos')==[]}
    final=combine(roots,a,rows,accepted,keep)
    choices=[p for p in final if final[p] in ('merged','tensor')]
    paths=random.Random(20261213).sample(choices,50)
    k.intervals=intervals
    k.merged=lambda p,l,m:merged(p,l,m) if p in m else parse(rows[p])
    records=[dict(encode(p,n,l,m),tier=final[p]) for p in paths]
    print(Counter(r['tier'] for r in records),flush=True)
    (HERE/'compactInputs.json').write_text(json.dumps(records))
if __name__=='__main__':
    if not (HERE/'compactInputs.json').exists():inputs()
    rec=json.loads((HERE/'compactInputs.json').read_bytes())[:int(sys.argv[1])]
    print([r['segments'] for r in rec],flush=True)
    if rec:bench(rec,'compact'+str(len(rec)),compact_source())
