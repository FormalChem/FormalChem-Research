"""Index rectangle receipts in the same order as phase4aTerm."""
import json
from generate_terms import HERE, NS, interior_square, q_chart, word
from generate_groups import grouped

def table(name, values, bits):
    from packed_words import table as packed_table
    return packed_table(NS,name,values,bits)


def main():
    data=json.loads((HERE/".olean_sparse/rectangle_witnesses.json").read_text())
    poly=interior_square()
    aa,bb=grouped(poly),grouped(q_chart(poly))
    order=sorted(k for k in poly if k[1])
    keys=sorted(set(aa)|set(bb))
    for g in keys:
        m,u,y,delta=g
        order.extend((-m,0,u,v,0,y,z,z+delta) for v,z,c in aa[g])
    assert len(order)==len(set(order))==len(poly) and set(order)==set(poly)
    index={k:i for i,k in enumerate(order)}
    meta=[0]*len(order)
    anchors=[tuple(k) for k in data["anchors"]]
    for i,k in enumerate(anchors):
        meta[index[k]]=1 + (i<<2)
    for k,owner,b,q,c in data["allocations"]:
        assert b<4096 and q<4096 and c<2**96
        meta[index[tuple(k)]]=2+(owner<<2)+(b<<6)+(q<<18)+(c<<30)
    (HERE/"Phase4AReceiptTable.lean").write_text(table("phase4aReceipt",meta,126))
    rawzero=[word(k,poly[k]) for k in order if k[1]==0]
    (HERE/"Phase4AZeroWords.lean").write_text(table("phase4aZeroWord",rawzero,80))
    out=["import Phase4ACommonTerms","import Phase4AZeroWords","import Phase4AReceiptTable",
         f"namespace {NS}",
         "def phase4aOrigWord (i : Nat) : Nat := if i < 139273 then Phase4ACommonTermsWord i else phase4aZeroWord (i-139273)",
         "def phase4aAnchorIndex (i : Nat) : Nat := #["+",".join(str(index[k]) for k in anchors)+"][i]?.getD 0",
         "def phase4aAnchorWord (i : Nat) : Nat := #["+",".join(str(word(k,poly[k])) for k in anchors)+"][i]?.getD 0",
         "def phase4aAnchorTotal (i : Nat) : Nat := #["+",".join(map(str,data["charges"]))+"][i]?.getD 0",
         "end "+NS]
    (HERE/"Phase4ARectIndex.lean").write_text("\n".join(out)+"\n")
    n=len(data['axes'])
    out=[f"import Phase4ARectAxes{i}" for i in range((n+95)//96)]+[f"namespace {NS}.Phase4ARatio","set_option maxRecDepth 15000"]
    leaves=[]
    for i in range(0,n,96):
        names=[f"rectAxes{j}" for j in range(i,min(i+96,n),8)]
        name=f"rectLayer{i}"
        out += [f"def {name} := "+" ++ ".join(names),
                f"theorem {name}_valid : {name}.all Witness.valid = true := by",
                "  simp only ["+name+", List.all_append, "+", ".join(m+"_ok" for m in names)+", Bool.and_self]"]
        leaves.append(name)
    out += ["def rectAxes := "+" ++ ".join(leaves),
            "theorem rectAxes_valid : rectAxes.all Witness.valid = true := by",
            "  simp only [rectAxes, List.all_append, "+", ".join(m+"_valid" for m in leaves)+", Bool.and_self]",
            "end "+NS+".Phase4ARatio"]
    (HERE/"Phase4ARectAxes.lean").write_text("\n".join(out)+"\n")
    print("indexed receipts",len(meta),"r=0 words",len(rawzero),"indices",[index[k] for k in anchors])

if __name__ == "__main__":
    main()
