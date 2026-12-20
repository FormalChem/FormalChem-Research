from collections import defaultdict
from generate_terms import HERE,NS,interior_square
from interior_taylor import rate_polynomials
import re

def main():
    p=interior_square(); values=rate_polynomials(p)
    keys={(m,u,r,v) for m,r,u,v,h in values}
    bs=sorted({(m,u) for m,u,r,v in keys}); qs=sorted({(r,v) for m,u,r,v in keys})
    by=defaultdict(list)
    for m,u,r,v in sorted(keys):
        by[-m,-r].append((bs.index((m,u)),qs.index((r,v))))
    ns=NS+".LowOrders"
    for f in sorted(HERE.glob("Phase4AWordsSliced*At*.lean")):
        m0=re.search(r'Phase4ASpanRecord (\d+) (\d+) (\d+) (\d+) (\d+)',f.read_text())
        if not m0: continue
        start,n,m,r,_=map(int,m0.groups())
        ids=by[m,r];name=f"rateR{r}M{m}"
        out=[f"import Phase4ALowColumn{i}" for i in sorted({j//5 for i,j in ids})]
        out+=["import Phase4ARateTransform",f"namespace {ns}","set_option maxRecDepth 20000","set_option maxHeartbeats 0",
              f"def {name} : List Cell := ["+",".join(f"c{i}q{j}" for i,j in ids)+"]",
              f"theorem {name}_legal : {name}.all (Cell.rateShape {m} {r}) = true := by decide +kernel",
              f"theorem {name}_budget : ({name}.map Cell.mass).sum < 2^62 := by decide +kernel",
              f"theorem {name}_shape : (phase4aSpanWords {start} {n}).all infinityShape = true := by decide +kernel",
              f"theorem {name}_exact : (List.range 16).all (fun h => transformedSource {start} {n} h == transformedTarget {name} h) = true := by decide +kernel",
              f"end {ns}"]
        (HERE/f"Phase4ARateR{r}M{m}.lean").write_text("\n".join(out)+"\n")
    print("rate transform",len(by),"slices",len(keys),"rate cells")
if __name__=='__main__':main()
