"""Deduplicate the analytic comparisons used by the rounded strip controls."""
import re
from generate_terms import HERE,NS
from generate_rectangle import witness
from strip_row_source import read_rows

def axis(t): return "⟨"+",".join(map(str,t))+"⟩"

def main():
    ns=NS+".Phase4ARatio"
    all_witnesses={}
    records=[]
    for name,nsh,shift,anchor in [('Beta',38,4,(0,0,6)),('Gap',5,20,(-2,0,8))]:
        for j in range(nsh):
            p=HERE/f'Phase4A{name}Charges{j}.lean'
            for record in read_rows(p.read_text()):
                row,cut=record.order,record.cutoff
                ratios=[n for _,n in record.costs]
                axes=record.axes
                assert len(axes)==len(ratios)>0
                ids=[]
                for a,n in zip(axes,ratios):
                    key=int(cut),shift,anchor,a
                    raised,expected=witness(*key)
                    assert expected==n
                    if key not in all_witnesses: all_witnesses[key]=(len(all_witnesses),raised,n)
                    ids.append(all_witnesses[key][0])
                records.append((name,j,int(row),ids))
    assert len(records)==422
    items=list(all_witnesses.items())
    for off in range(0,len(items),96):
        out=["import Phase4AAxisBase",f"namespace {ns}","set_option maxRecDepth 3000","set_option maxHeartbeats 0"]
        for i in range(off,min(off+96,len(items)),8):
            vals=[]
            for (k,s,p,a),(index,raised,n) in items[i:i+8]:
                assert index==i+len(vals)
                vals.append(f"⟨{k},{s},{axis(a)},{axis(p)},{str(raised).lower()},{n}⟩")
            name=f"stripAxes{i}"
            out += [f"def {name} : List Witness := ["+",".join(vals)+"]",
                    f"theorem {name}_valid : {name}.all Witness.valid = true := by decide +kernel"]
        (HERE/f"Phase4AStripAxes{off//96}.lean").write_text("\n".join(out+[f"end {ns}"])+"\n")
    for typ,count in [('Beta',38),('Gap',5)]:
        for shard in range(count):
            out=[f"namespace {NS}.Phase4A{typ}Strip"]
            for name,s,k,ids in records:
                if typ==name and s==shard:
                    out.append(f"def row{k}AxisIds : Array Nat := #["+",".join(map(str,ids))+"]")
            (HERE/f"Phase4A{typ}AxisIds{shard}.lean").write_text("\n".join(out+[f"end {NS}.Phase4A{typ}Strip"])+"\n")
    print("strip rows",len(records),"analytic comparisons",sum(len(r[-1]) for r in records),
          "unique witnesses",len(items),"shards",(len(items)+95)//96)
if __name__=='__main__': main()
