"""Build the exact fixed-axis finite-difference kernels and their input addresses."""
from collections import defaultdict
from math import comb
from generate_terms import HERE,NS,interior_square,q_chart
from generate_groups import grouped

scope=NS+'.Phase4AStrip'
def ints(xs): return '['+','.join(str(x) for x in xs)+']'

def main():
    p=interior_square();q=q_chart(p)
    a,b=grouped(p),grouped(q)
    keys=sorted(a.keys() | b.keys())
    for tag,poly,sources,reverse in [('Gap',p,a,True),('Beta',q,b,False)]:
        order=sorted(x for x in poly if x[1]!=0)
        for m,u,y,h in keys:
            order.extend((-m,0,u,v,0,y,z,z+h) for v,z,c in sources[m,u,y,h])
        raw=defaultdict(lambda:defaultdict(list));cs=defaultdict(lambda:defaultdict(lambda:defaultdict(int)))
        for i,key in enumerate(order):
            m,r,u,v,_,y,z,e=key
            if reverse: m,r,u,v,y,z=r,m,v,u,z,y
            axis=(r,v,z);raw[axis][m].append(i)
            c=int(poly[key]*5184)
            for t in range(y+1): cs[axis][m][u+t,18+e-y]+=c*(-1)**t*comb(y,t)
        domains=sorted(raw)
        for shard,first in enumerate(range(0,len(domains),8)):
            lines=['import Phase4AProjectionBase','namespace '+scope+'.'+tag,
                   'set_option maxRecDepth 15000','set_option maxHeartbeats 0']
            for j,axis in enumerate(domains[first:first+8],first):
                r,v,z=axis;target=f'axis{j}';axisval=f'({r},{v},{z})'
                blocks=[]
                for m,ids in sorted(raw[axis].items()):
                    name=f'b{j}m{-m}';uu=defaultdict(list)
                    for (u,h),c in sorted(cs[axis][m].items()):
                        if c: uu[u].append((h,c))
                    weights=['⟨'+str(u)+',['+','.join('('+str(h)+','+str(c)+')' for h,c in v0)+']⟩' for u,v0 in sorted(uu.items())]
                    lines += [f'def {name} : Block := ⟨{m},{ints(ids)},['+','.join(weights)+']⟩',
                              f'theorem {name}_ok : {name}.Valid {str(reverse).lower()} {axisval} := by constructor <;> decide +kernel']
                    blocks.append(name)
                lines += [f'def {target} : Target := ⟨{axisval},['+','.join(blocks)+']⟩']
            (HERE/f'Phase4A{tag}Target{shard}.lean').write_text('\n'.join(lines+['end '+scope+'.'+tag])+'\n')
        key=(-2,0,8) if reverse else (0,0,6);idx=domains.index(key)
        print(tag,'targets',len(domains),'anchor',idx,'source terms',len(order),flush=True)
        if reverse:
            lines=[f'import Phase4A{tag}Target{idx//8}','import Phase4AGapCharges4','namespace '+scope+'.Gap',
                'open RefinedBMV.AllNCubic.Interior.Phase4AGapStrip',
                'set_option maxHeartbeats 0','set_option maxRecDepth 10000',
                f'theorem anchor52 : projectionDigits axis{idx} 52 4 12 (row52.controls-1) (fun j => (row52.digit row52.leader j:Int)) = true := by decide +kernel',
                'end '+scope+'.Gap']
            (HERE/'Phase4AGapAnchor52.lean').write_text('\n'.join(lines)+'\n')
if __name__=='__main__': main()
