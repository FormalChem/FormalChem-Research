"""Emit the unique rectangle ratio witnesses used by the indexed receipt proofs."""
import json
from generate_terms import HERE, NS

def main():
    data=json.loads((HERE/".olean_sparse/rectangle_witnesses.json").read_text())
    axes=data["axes"]
    def axis(x):
        return "⟨"+",".join(map(str,x))+"⟩"
    for start in range(0,len(axes),96):
        out=["import Phase4AAxisBase",f"namespace {NS}.Phase4ARatio","set_option maxHeartbeats 0",
             "set_option maxRecDepth 10000"]
        for i in range(start,min(len(axes),start+96),8):
            ws=[]
            for (k,s,p,a),(index,raised,n) in axes[i:i+8]:
                assert index == i+len(ws)
                ws.append(f"⟨{k},{s},{axis(a)},{axis(p)},{str(raised).lower()},{n}⟩")
            out += [f"def rectAxes{i} : List Witness := ["+",\n".join(ws)+"]",
                    f"theorem rectAxes{i}_ok : rectAxes{i}.all Witness.valid = true := by decide +kernel"]
        (HERE/f"Phase4ARectAxes{start//96}.lean").write_text("\n".join(out+[f"end {NS}.Phase4ARatio"])+"\n")

if __name__ == "__main__":
    main()
