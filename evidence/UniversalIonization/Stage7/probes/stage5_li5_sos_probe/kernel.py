from common import *
import tempfile,os,subprocess
from itertools import chain
ROOT=HERE.parents[4]
QUEUE=ROOT/'scripts/build_queue.sh'
LEAN=Path.home()/'.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'
FAST=HERE.parents[1]/'lean/W4Ionization/LithiumDianion/Li5FastCore.lean'
CORE=r"""import Init
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
namespace Probe
def sq (x : Int) := x*x
def base : Nat := 1 <<< 512
def mask : Nat := (((1 <<< 76800)-1) / (base-1)) <<< 511
def checkSeg (l h L H d q u v m g b a z : Int) : Bool :=
  let X : Int := base
  let Y : Int := (1 : Nat) <<< 2560
  let T : Int := (1 : Nat) <<< 12800
  let x := (l+h*X)*(1+Y)
  let y := (L+H*Y)*(1+X)
  let r := d*(1+X)*(1+Y)
  let t := a+z*T
  let w := 512*(1+T)
  let n := sq x+sq y
  let D := n*w-2*x*y*t
  let A := 2*n+5*sq r
  let P := (m*r+u*x+v*y)*sq w - g*r*t*w + b*r*(3*sq t-sq w)
  let F := sq (A*q*sq w)*w - 4*D*sq P
  let xx := 2*(l+h)
  let yy := 2*(L+H)
  let rr := 4*d
  let tt : Int := 1024
  let nn := sq xx+sq yy
  let boundP := (m.natAbs*rr+u.natAbs*xx+v.natAbs*yy+(g.natAbs+4*b.natAbs : Nat)*rr)*sq tt
  let bound := sq ((2*nn+5*sq rr)*q*sq tt)*tt + 4*sq (xx+yy)*tt*sq boundP
  decide (bound < (base : Int)/2) && (((F + mask).toNat &&& mask) == mask)
def cover (f : Int → Int → Bool) (w a : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let b := w % 2048
    decide (a < b) && decide (b ≤ 1024) && f (Int.ofNat a-512) (Int.ofNat b-512) &&
      (b == 1024 || cover f (w >>> 11) b n)
def pairs : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def ids := [0,1,2,3,4]
def idx (i j : Nat) := i*(9-i)/2+j-i-1
def readZ (w i : Nat) : Int :=
  let n := (w >>> (i*64)) % 18446744073709551616
  if n%2=0 then Int.ofNat (n/2) else Int.negSucc (n/2)
def rat (x y : Int) : Rat := x / (y : Rat)
def sum5 (f : Nat → Rat) := f 0+f 1+f 2+f 3+f 4
def dot (v : Nat → Rat) (off rows i j : Nat) :=
  ((List.range rows).map fun t => v (off+5*t+i)*v (off+5*t+j)).sum
def rad (l h s b d lam : Rat) (c : Rat × Rat × Rat × Rat) : Rat :=
  let a := max l c.1
  let z := min h c.2.1
  let p := s-c.2.2.1
  let t := c.2.2.2
  let f := fun r => p*r-t
  if z < a then 1000000 else
  let left := if a < b then min (f a) (f (min b z)) else 1000000
  let y := max b a
  let g := fun r => f r+lam*(r-b)*(r-b)-lam/(2*d)
  let x := b-p/(2*lam)
  if z < y then left else
    min left (if 0 < lam && y ≤ x && x ≤ z then g x else min (g y) (g z))
def cells : List (Rat × Rat × Rat × Rat) := CELLS
def low (l h s : Rat) (i : Nat) :=
  let (b,d,lam) : Rat × Rat × Rat :=
    if i=0 then (23/20,22189/6250,2407/10000) else
    if i=1 then (2,126409/200000,5161/10000) else (0,1,0)
  cells.foldl (fun a t => min a (rad l h s b d lam t)) 1000000
def check (d W : Int) (w rowsU rowsV : Nat) (covers : List Nat) : Bool :=
  let z := readZ w
  let l := fun i => z (2*i)
  let h := fun i => z (2*i+1)
  let r := fun i => rat (h i) d
  let v := fun i => rat (z i) W
  let K := fun i j => if i=j then 0 else v (10+idx (min i j) (max i j))
  let s := fun i => v (20+i)
  let u := fun k => v (25+3*k)
  let y := fun k => v (26+3*k)
  let m := fun k => v (27+3*k)
  let U := dot v 55 rowsU
  let V := dot v (55+5*rowsU) rowsV
  let c := fun i => (1+5/(2*r i*r i))/4
  let constant := -(sum5 fun i => c i * ((sum5 fun j => K i j*K i j)+s i*s i)+U i i+V i i)
  let slope := fun i => -3+((pairs.map fun (j,k) =>
     if i=j then u (idx j k) else if i=k then y (idx j k) else 0).sum)
  let total := constant + (pairs.map fun (i,j) => m (idx i j)).sum +
    sum5 fun i => low (rat (l i) d) (r i) (slope i) i
  decide (0 < d) && decide (0 < W) && (covers.length == 10) &&
    (ids.all fun i => decide (0 ≤ l i ∧ l i ≤ h i ∧ 0 < h i ∧ h i ≤ 700*d)) &&
    (decide ((77/2:Rat) ≤ total)) &&
    ((pairs.zip covers).all fun ((i,j),coverData) =>
      let k := idx i j
      let g := -2*(c i*(1-s i)+c j*(1-s j))*K i j -
        2*sum5 (fun t => c t*K t i*K t j) - 2*U i j
      let b := V i j
      let scale : Int := (g.den*b.den : Nat)
      cover (checkSeg (l i) (h i) (l j) (h j) d (scale*W)
        (z (25+3*k)*scale) (z (26+3*k)*scale) (z (27+3*k)*scale)
        (g.num*b.den*W) (b.num*g.den*W)) coverData 0 1024)
end Probe
"""
def source():
    cells=FAST.read_text().split('def screenCells : List Cell := ')[1].split('def checkQuadratic')[0].replace('⟨','(').replace('⟩',')')
    return CORE.replace('CELLS',cells)
def intervals(box,plane,ang,k,d,W):
    i,j=geo.PAIRS[k]
    l,h,L,H=[int(a*d) for a in box[i]+box[j]]
    g,b=ang
    q=g.denominator*b.denominator*W
    u,v,m,g,b=[int(a*q) for a in (*plane,g,b)]
    # Same homogeneous polynomial as the Lean checker. Python supplies endpoints only.
    B=1<<512; X=B;Y=B**5;T=B**25;mask=((B**150-1)//(B-1))<<511
    x=(l+h*X)*(1+Y);y=(L+H*Y)*(1+X);r=d*(1+X)*(1+Y)
    w=512*(1+T);n=x*x+y*y
    C=((2*n+5*r*r)*q*w*w)**2*w
    def go(a,z):
        t=(a-512)+(z-512)*T
        D=n*w-2*x*y*t
        P=(m*r+u*x+v*y)*w*w-g*r*t*w+b*r*(3*t*t-w*w)
        if ((C-4*D*P*P+mask)&mask)==mask:return [z]
        if z-a<2:raise ValueError(('cover',k,a,z))
        return go(a,(a+z)//2)+go((a+z)//2,z)
    ends=go(0,1024)
    return sum(a<<(11*i) for i,a in enumerate(ends)),len(ends)
def encode(p,n,l,m):
    box=n[p];dual,planes=merged(p,l,m);K,s,U,V=dual
    _,ang=support.field(box,dual)
    radii=list(chain.from_iterable(box));vals=K+s+list(chain.from_iterable(planes+U+V))
    d=math.lcm(*(x.denominator for x in radii))
    W=math.lcm(*(x.denominator for x in vals))
    ns=[int(x*d) for x in radii]+[int(x*W) for x in vals]
    words=[2*x if x>=0 else -2*x-1 for x in ns]
    if max(words)>=2**64:raise ValueError('word overflow')
    packed=sum(a<<(64*i) for i,a in enumerate(words))
    pairs=[intervals(box,P,A,k,d,W) for k,(P,A) in enumerate(zip(planes,ang))]
    cs=','.join(hex(w) for w,_ in pairs)
    return dict(path=p,segments=sum(t for w,t in pairs),args=f'{d} {W} {hex(packed)} {len(U)} {len(V)} [{cs}]')
def bench(records,tag,core=None,body=None):
    core=source() if core is None else core
    if body is None:body='\n'.join("theorem ok%d : check %s = true := by decide +kernel"%(i,r['args']) for i,r in enumerate(records))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        tmp=Path(tmp)
        env=dict(os.environ,LEAN_PATH=str(tmp),TMPDIR=str(tmp),CRNT_LAKE_JOBS='1',CRNT_BUILD_SLOTS='8',CRNT_LEAN_THREADS='2',PATH=str(Path(sys.executable).parent)+':'+os.environ['PATH'])
        info={'count':len(records),'paths':[a['path'] for a in records],'segments':[a.get('segments') for a in records]}
        for mod,code in [('ProbeCore',core),('Batch','import ProbeCore\nopen Probe\nset_option maxRecDepth 6000\nset_option maxHeartbeats 8000000\n'+body+'\n#print axioms ok0\n')]:
            f=tmp/(mod+'.lean');f.write_text(code)
            cmd=[str(QUEUE),'/usr/bin/time','-f','METRICS %e %U %S %M',str(LEAN),'-j2','-DwarningAsError=true','-o',mod+'.olean',f.name]
            t=time.monotonic()
            res=subprocess.run(cmd,cwd=tmp,env=env,capture_output=True,text=True)
            log=res.stdout+res.stderr
            print(mod,log[:1300],flush=True)
            (HERE/(tag+mod+'.log')).write_text(log[:8000])
            if res.returncode:raise RuntimeError(mod)
            wall,user,sys_s,rss=log.split('METRICS ')[1].splitlines()[0].split()
            info[mod]=dict(wall_s=float(wall),user_s=float(user),system_s=float(sys_s),max_rss_KiB=int(rss),olean_bytes=f.with_suffix('.olean').stat().st_size,source_bytes=f.stat().st_size,queue_inclusive_s=time.monotonic()-t)
        (HERE/(tag+'.json')).write_text(json.dumps(info,indent=2)+'\n')
        print(info['Batch'],flush=True)
if __name__=='__main__':
    cnt=int(sys.argv[1])
    if not (HERE/'inputs.json').exists():
        roots,n,l,m,a,z=data()
        choices=[p for p in a if p in m and a[p]=='p12']
        paths=random.Random(20261213).sample(choices,50)
        records=[encode(p,n,l,m) for p in paths]
        (HERE/'inputs.json').write_text(json.dumps(records))
    records=json.loads((HERE/'inputs.json').read_text())[:cnt]
    print([r['segments'] for r in records],flush=True)
    bench(records,'packed'+str(cnt))
