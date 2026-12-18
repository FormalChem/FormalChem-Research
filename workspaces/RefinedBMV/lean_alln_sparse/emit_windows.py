from generate_terms import NS, HERE
from generate_groups import grouped, interior_square, q_chart
import json


def main():
    data=json.loads((HERE/".olean_sparse/rectangle_witnesses.json").read_text())
    raw=interior_square()
    a,b=grouped(raw),grouped(q_chart(raw))
    keys=sorted(set(a)|set(b))
    order=sorted(k for k in raw if k[1])
    for m,u,y,delta in keys:
        order.extend((-m,0,u,v,0,y,z,z+delta) for v,z,c in a[m,u,y,delta])
    charges={tuple(k):c<<(128*owner) for k,owner,bi,qi,c in data['allocations']}
    full=sum(c<<(128*i) for i,c in enumerate(data['charges']))
    assert full==sum(charges.values())
    rows=[charges.get(k,0) for k in order]
    top=[]
    def join(name,proofs,start,end,total):
        # Group indices, lengths and kernel numeral sums are definitionally equal.
        while len(proofs)>1:
            proofs=[f"(Phase4AWindow.join {proofs[i]} {proofs[i+1]})" if i+1<len(proofs) else proofs[i]
                    for i in range(0,len(proofs),2)]
        return f"theorem {name} : Phase4AWindow {start} {end-start} 0x{total:x} := {proofs[0]}"
    for shard,start in enumerate(range(0,len(rows),2048)):
        end=min(start+2048,len(rows))
        out=["import Phase4AWindows",f"namespace {NS}.RectangleLedger","set_option maxHeartbeats 0","set_option maxRecDepth 10000"]
        chunks=[]
        for lo in range(start,end,128):
            hi=min(end,lo+128)
            name=f"slotWindow{lo}"
            chunks.append(name)
            out += [f"theorem {name} : Phase4AWindow {lo} {hi-lo} 0x{sum(rows[lo:hi]):x} := by",
                    "  constructor <;> decide +kernel"]
        name=f"indexWindow{shard}"
        top.append(name)
        out+= [join(name,chunks,start,end,sum(rows[start:end])),f"end {NS}.RectangleLedger"]
        (HERE/f"Phase4AWindow{shard}.lean").write_text("\n".join(out)+"\n")
    out=[f"import Phase4AWindow{i}" for i in range(len(top))]+[f"namespace {NS}.RectangleLedger",
         join('indexedReceiptChecks',top,0,len(rows),full),f"end {NS}.RectangleLedger"]
    (HERE/"Phase4AIndexedReceipts.lean").write_text("\n".join(out)+"\n")
    print(len(top),"index shards")

if __name__=='__main__': main()
