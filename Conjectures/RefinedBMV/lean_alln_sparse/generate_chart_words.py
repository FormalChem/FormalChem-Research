"""Index the q-chart zero sector with the same group-window proofs as the raw chart."""
from generate_terms import HERE,NS,interior_square,q_chart,word
from generate_groups import grouped
from packed_words import table

def join(xs):
    z=xs[-1]
    for v in reversed(xs[:-1]): z=f'(QChartWindow.join {v} {z})'
    return z

def main():
    p=interior_square(); chart=q_chart(p)
    a,b=grouped(p),grouped(chart)
    keys=sorted(set(a)|set(b))
    zero=[word((-m,0,u,v,0,y,z,z+h),chart[-m,0,u,v,0,y,z,z+h]) for m,u,y,h in keys for v,z,_ in b[m,u,y,h]]
    assert len(zero)==7474
    (HERE/'Phase4AQZeroWords.lean').write_text(table(NS,'phase4aChartZeroWord',zero,80))
    s=(HERE/'Phase4AZeroCheck.lean').read_text()
    s='import Phase4AQZeroWords\nimport Phase4AZeroCheck\nnamespace '+NS+'\n\n'+s[s.index('def phase4aCheckGroup'):]
    def adapt(s):
        for before,after in [('phase4aCheckGroup','qCheckGroup'),('phase4aGroupRaw','qGroupChart'),
                   ('Phase4AGroupWindow','QChartWindow'),('phase4aZeroWord','phase4aChartZeroWord'),('g.raw.map','g.chart.map')]:
            s=s.replace(before,after)
        return s
    s=adapt(s).replace('def qCheckGroup :','def phase4aQWord (i : Nat) := if i<139273 then Phase4ACommonTermsWord i else phase4aChartZeroWord (i-139273)\n\ndef qCheckGroup :')
    (HERE/'Phase4AQZeroCheck.lean').write_text(s)
    leaves=[];start=0
    for block in range(0,len(keys),64):
        out=['import Phase4AOriginalTerms','import Phase4AQZeroCheck','namespace '+NS,'set_option maxHeartbeats 0']
        names=[];base=start
        for offset in range(block,min(block+64,len(keys)),8):
            n=sum(len(b[g]) for g in keys[offset:offset+8]);i=offset//8
            nm=f'qGroupCheck{i}'
            out.append(f'private theorem {nm} : QChartWindow {start} {n} phase4aGroups{i} := by constructor <;> decide +kernel')
            names.append(nm);start+=n
        v=f'qGroupLeaf{block//8}';leaves.append(v)
        out.append(f'theorem {v} : QChartWindow {base} {start-base} phase4aGroupLeaf{block//8} := {join(names)}')
        (HERE/f'Phase4AQZeroCheck{block//64}.lean').write_text('\n'.join(out+['end '+NS])+'\n')
    imports=[f'import Phase4AQZeroCheck{k}' for k in range(len(leaves))]
    (HERE/'Phase4AQZeroChecked.lean').write_text('\n'.join(imports+['namespace '+NS,'set_option maxRecDepth 10000',
        f'theorem phase4a_q_words_match : QChartWindow 0 7474 phase4aGroups := {join(leaves)}','end '+NS])+'\n')
    s=(HERE/'Phase4AWordSound.lean').read_text()
    for x,y in [('import Phase4AZeroCheck','import Phase4AQZeroChecked'),('Phase4ACheckedWords','Phase4ACheckedQWords'),('phase4a_term_word','phase4a_q_term_word'),('phase4aTerm','phase4aQChartTerm'),('phase4aCount','phase4aQChartCount'),
                ('10459','7474'),('phase4aOrigWord','phase4aQWord'),('Size_false','Size_true'),('raw_decodes','chart_decodes'),
                ('Sector false','Sector true'),('Term false','Term true'),('zeroTerm_get false','zeroTerm_get true'),('Bool.false_eq_true,ite_false','ite_true')]:
        s=s.replace(x,y)
    (HERE/'Phase4AQWordSound.lean').write_text(adapt(s))
    print('q-chart zero-sector words',start,flush=True)

if __name__=='__main__':main()
