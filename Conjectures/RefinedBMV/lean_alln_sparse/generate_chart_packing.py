from collections import Counter
from generate_terms import HERE,NS,interior_square,q_chart
from generate_groups import grouped

def main():
    raw=interior_square(); a,b=grouped(raw),grouped(q_chart(raw))
    sizes=Counter()
    for k in sorted(a.keys() | b.keys()):sizes[k[0]]+=len(b[k])
    first=0
    for shard,lo in enumerate(range(2,16,4)):
        out=[f'import QChartPart{shard}','import Phase4AQChartRun','namespace '+NS,'set_option maxHeartbeats 0','set_option maxRecDepth 20000']
        for m in range(lo,min(16,lo+4)):
            n=sizes[m]
            out.extend([f'theorem chartWordShapeM{m} : (List.range\' {first} {n}).all (fun i =>',
                        f'    let w := phase4aChartZeroWord i; decide (phase4aWordDigit w 0 = {m} ∧ phase4aWordDigit w 1 = 0)) = true := by decide +kernel',
                        f'theorem chartWordsM{m} : (chartWordRun {n} {first} {n}).packed = Phase4A.chartTargetM{m}Part0 := by decide +kernel'])
            first+=n
        (HERE/f'Phase4AQChartWords{shard}.lean').write_text('\n'.join(out+['end '+NS])+'\n')
    assert first==7474

if __name__=='__main__': main()
