import re
from collections import defaultdict
from generate_terms import HERE, NS, interior_square, q_chart
from generate_groups import grouped

def main():
    poly=interior_square(); a=grouped(poly); b=grouped(q_chart(poly))
    order=sorted(k for k in poly if k[1])
    for key in sorted(set(a)|set(b)):
        m,u,y,delta=key
        order.extend((-m,0,u,v,0,y,z,z+delta) for v,z,c in a[key])
    sectors=defaultdict(list)
    for i,k in enumerate(order):
        sectors[-k[0],-k[1]].append(i)
    modules=[f for f in sorted(HERE.glob('SlicedR*.lean')) if f.stem!='SlicedR2']
    for module in modules:
        out=[f"import {module.stem}","import Phase4ASpanRecord",f"namespace {NS}","set_option maxRecDepth 50000","set_option maxHeartbeats 0"]
        ms=re.findall(r'theorem matchR(\d+)M(\d+) ',module.read_text())
        for rr,mm in ms:
            m,r=int(mm),int(rr)
            ix=sectors[m,r]
            if ix:
                assert ix[-1]+1-ix[0]==len(ix)
                cost=sum(int(abs(poly[order[i]]*5184)) for i in ix)
                out.append(f"theorem wordShapeR{r}M{m} : Phase4ASpanRecord {ix[0]} {len(ix)} {m} {r} {cost} := by constructor <;> decide +kernel")
                out.append(f"theorem packedWordsR{r}M{m} : ((phase4aRun {ix[0]} {len(ix)}).packed == Phase4A.tableR{r}M{m}Part0) = true := by decide +kernel")
        head=out[:5];body=out[5:]
        mname="Phase4AWords"+module.stem
        chunks=[body[i:i+2] for i in range(0,len(body),2)]
        for i,chunk in enumerate(chunks):
            (HERE/f"{mname}At{i}.lean").write_text("\n".join(head+chunk+[f"end {NS}"])+"\n")
        (HERE/f"{mname}.lean").write_text("".join(f"import {mname}At{i}\n" for i in range(len(chunks))))
    print("nonempty word spans",sum(bool(ix) for ix in sectors.values()),"words",sum(map(len,sectors.values())))
if __name__=='__main__': main()
