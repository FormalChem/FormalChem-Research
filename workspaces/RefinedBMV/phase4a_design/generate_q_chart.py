from collections import defaultdict
from pathlib import Path

from finite_form import interior_square
from taylor_certificate import q_chart
from generate_identity import BITS, WIDTHS, data_defs, offset

OUT=Path(__file__).resolve().parent/".olean_bench"


def main():
    poly=interior_square()
    chart=q_chart(poly)
    assert {k:c for k,c in poly.items() if k[1]} == {k:c for k,c in chart.items() if k[1]}
    volume=1
    for w in WIDTHS[:-1]:
        volume*=w
    expo_gap=WIDTHS[0]*WIDTHS[1]*WIDTHS[2]
    expo_Lq=WIDTHS[0]
    sources=defaultdict(lambda:defaultdict(dict))
    targets=defaultdict(dict)
    for k,c in poly.items():
        if not k[1]:
            m=-k[0]
            v,z=k[3],k[6]
            _,j=offset(k)
            sources[m][v,z][j-m*volume-v*expo_gap-z*expo_Lq]=int(c*5184)
    for k,c in chart.items():
        if not k[1]:
            m=-k[0]
            _,j=offset(k)
            targets[m][j-m*volume]=int(c*5184)
    head=["import SlicedR0","namespace Phase4A","set_option maxRecDepth 20000",
          "set_option maxHeartbeats 0"]
    for chunk,offset_m in enumerate(range(2,max(sources)+1,4)):
        out=head[:]
        for m in range(offset_m,min(offset_m+4,max(sources)+1)):
            packed=[]
            for i,((v,z),data) in enumerate(sorted(sources[m].items())):
                name=f"chartInputM{m}C{i}Part"
                out.append(data_defs(name,{0:data},word_slots=32).rsplit("\n",1)[0])
                packed.append((v,z,name+"0"))
            out.append(f"theorem chartSourceM{m} : "
                       f"(({ ' + '.join(f'shift {name} {BITS*(v*expo_gap+z*expo_Lq)}' for v,z,name in packed) })"
                       f" == tableR0M{m}Part0) = true := by decide +kernel")
            terms=[]
            for v,z,name in packed:
                edge=6-v-z
                assert edge>=0
                terms.append(f"(shift {name} {BITS*(v*expo_gap+z*expo_Lq)} *"
                             f" (shift 1 {BITS*(expo_Lq+1)} + shift 1 {BITS*expo_gap}) ^ ({edge}:Nat))")
            name=f"chartTargetM{m}Part"
            out.append(data_defs(name,{0:targets[m]},word_slots=32).rsplit("\n",1)[0])
            out.append(f"theorem chartTargetM{m} : (({ ' + '.join(terms) }) == {name}0) = true"
                       " := by decide +kernel")
        (OUT/f"QChartPart{chunk}.lean").write_text("\n".join(out)+"\nend Phase4A\n")


if __name__=="__main__":
    main()
