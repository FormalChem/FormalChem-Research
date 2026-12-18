from generate_terms import HERE,NS
from generate_groups import grouped,interior_square,q_chart

def right_join(names):
    out=names[-1]
    for n in reversed(names[:-1]):
        out=f"(Phase4AGroupWindow.join {n} {out})"
    return out

def main():
    raw=interior_square()
    a,b=grouped(raw),grouped(q_chart(raw))
    keys=sorted(set(a)|set(b))
    first=0
    groups=[]
    for offset in range(0,len(keys),8):
        n=sum(len(a[k]) for k in keys[offset:offset+8])
        groups.append((first,n))
        first+=n
    leaves=[]
    for j in range(0,len(groups),8):
        first=groups[j][0]
        out=["import Phase4AOriginalTerms","import Phase4AZeroCheck",f"namespace {NS}","set_option maxHeartbeats 0"]
        ns=[]
        for k in range(j,min(j+8,len(groups))):
            s,n=groups[k]
            out.append(f"private theorem groupCheck{k} : Phase4AGroupWindow {s} {n} phase4aGroups{k} := by\n  constructor <;> decide +kernel")
            ns.append(f"groupCheck{k}")
        name=f"groupLeafCheck{j}"
        size=sum(n for _,n in groups[j:j+8])
        out += [f"theorem {name} : Phase4AGroupWindow {first} {size} phase4aGroupLeaf{j} := {right_join(ns)}",f"end {NS}"]
        (HERE/f"Phase4AZeroCheck{j//8}.lean").write_text("\n".join(out)+"\n")
        leaves.append(name)
    out=[f"import Phase4AZeroCheck{i}" for i in range(len(leaves))]+[f"namespace {NS}","set_option maxRecDepth 10000",
         f"theorem phase4a_raw_words_match : Phase4AGroupWindow 0 10459 phase4aGroups := {right_join(leaves)}",f"end {NS}"]
    (HERE/"Phase4AZeroChecked.lean").write_text("\n".join(out)+"\n")
if __name__=='__main__':main()
