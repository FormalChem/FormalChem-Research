from generate_terms import HERE,NS,append_parts
from generate_low_partition import stmt_file
import re
ns=NS+'.LowOrders'
def cons_proof(names):
    ans='List.forall_mem_nil _'
    for n in reversed(names): ans=f'List.forall_mem_cons.mpr ⟨{n},{ans}⟩'
    return ans
def app_proof(names):
    v=names[-1]
    for n in reversed(names[:-1]): v=f'List.forall_mem_append.mpr ⟨{n},{v}⟩'
    return v
def address_orders():
    from generate_low_partition import members
    counts=[len(members(HERE/f'Phase4ALowColumn{j//5}.lean',f'col{j}')) for j in range(85)]
    mask=sum(1<<(256*j+i) for j,n in enumerate(counts) for i in range(n))
    n=sum(counts)
    lines=[f'private def occupied : Nat := {hex(mask)}',
           f'private theorem occupied_count : (selected {85*256} occupied).length={n} := by decide +kernel']
    for name in ['span','cols','rows']:
        xs=f'({name}Packets.flatMap Packet.ids)'
        lines += [f'private theorem {name}Addresses : {xs}.Perm (selected {85*256} occupied) := by',
                  f'  apply perm_selected _ _ _ (by decide +kernel); rw [occupied_count]; decide +kernel']
    lines += ['private theorem spanOrder : (spanPackets.flatMap Packet.ids).mergeSort = (colsPackets.flatMap Packet.ids).mergeSort := sorted_congr (spanAddresses.trans colsAddresses.symm)',
              'private theorem rowOrder : (colsPackets.flatMap Packet.ids).mergeSort = (rowsPackets.flatMap Packet.ids).mergeSort := sorted_congr (colsAddresses.trans rowsAddresses.symm)']
    return lines
def main():
    spans=[]
    for f in HERE.glob('Phase4AWordsSliced*At*.lean'):
        s,n,m,r,c=map(int,re.search(r'Phase4ASpanRecord (\d+) (\d+) (\d+) (\d+) (\d+)',f.read_text()).groups())
        spans.append((s,n,m,r,c,f.stem))
    spans.sort()
    slice_parts=[]
    for i in range(0,len(spans),8):
        idx=i//8;name=f'slices{idx}';data=spans[i:i+8];slice_parts.append(name)
        out=[];items=[];proofs=[]
        for s,n,m,r,c,f in data:
            tag=f'R{r}M{m}';item='slice'+tag;items.append(item);proofs.append(item+'_ok')
            out += [f'def {item} : Slice := ⟨{s},{n},spanPacket{tag}⟩',
                    f'theorem {item}_ok : {item}.Correct := by',
                    f'  exact span_rate_value wordShape{tag} (by decide +kernel) rate{tag}_shape rate{tag} rate{tag}_legal rate{tag}_budget rate{tag}_exact']
        out += [f'def {name} : List Slice := ['+','.join(items)+']',
                f'theorem {name}_ok : ∀ x ∈ {name},x.Correct := '+cons_proof(proofs)]
        stmt_file(f'Phase4ALowSlicePart{idx}', ['Phase4ALowAssembly',f'Phase4ASpanPacket{idx}']+[x[-1] for x in data],out)
    groups=[('cols','Column','Checked','verifiedCol','checkedCol','colPackets','Phase4AColPacket',85,5),
            ('rows','Row','Checked','verifiedRow','checkedRow','rowPackets','Phase4ARowPacket',233,16)]
    imps=['Phase4AFootprint','Phase4ALowAssembly','Phase4AZeroChecked']+[f'Phase4ALowSlicePart{i}' for i in range(len(slice_parts))]
    out=[]
    for group,typ,_,element,prf,bucket,mod,count,per in groups:
        parts=[]
        for i in range(0,count,per):
            idx=i//per;g=f'{group}Part{idx}';parts.append(g);imps.append(mod+str(idx))
            out += [f'private def {g} : List {typ} := ['+','.join(f'{element}{t}' for t in range(i,min(i+per,count)))+']',
                    f'private theorem {g}_ok : ∀ x ∈ {g},x.Checked := '+cons_proof([f'{prf}{t}' for t in range(i,min(i+per,count))])]
        out += [f'private def {group} := '+append_parts(parts),
                f'private theorem {group}_ok : ∀ x ∈ {group},x.Checked := '+app_proof([p+'_ok' for p in parts]),
                f'private def {group}Packets := '+append_parts(bucket+str(i) for i in range(len(parts))),
                f'private theorem {group}Linked : ∀ p ∈ {group}Packets,p.Linked lookupCell := '+
                app_proof([f'{bucket}{i}_linked' for i in range(len(parts))]),
                f'private theorem {group}Map : {group}.map {typ}.packet={group}Packets := by rfl']
    out += ['private def slices := '+append_parts(slice_parts),
            'private theorem slices_ok : ∀ v ∈ slices,v.Correct := '+app_proof([x+'_ok' for x in slice_parts]),
            'private def spanPackets := '+append_parts(f'spanPackets{i}' for i in range(len(slice_parts))),
            'private theorem spanLinked : ∀ p ∈ spanPackets,p.Linked lookupCell := '+app_proof([f'spanPackets{i}_linked' for i in range(len(slice_parts))]),
            'private theorem spanMap : slices.map Slice.packet=spanPackets := by rfl',
            'open Phase4AAddresses']
    out.extend(address_orders())
    for i in range(8):
        out += [f'private theorem cornerRow{i} : ∀ l : Fin 13, 5≤l.val → 18+{i}+l.val<31 → middleSum cols {i} l.val=0 := by decide +kernel']
    out += ['private theorem allCorners : ∀ i : Fin 8, ∀ l : Fin 13, 5≤l.val → 18+i.val+l.val<31 → middleSum cols i.val l.val=0 := by',
            '  intro i; fin_cases i']
    for i in range(8):out.append(f'  · exact cornerRow{i}')
    out += ['theorem checked_vanish (e : ℝ) (he : InRange 22 e) (k l : Nat) (h : k<18 ∨ l<5 ∨ k+l<31) :',
            '    coeff Finset.univ phase4aTerm 20 4 k l e=0 := by',
            '  apply vanish_assembled slices cols rows (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            '    slices_ok cols_ok rows_ok _ _ allCorners phase4a_raw_words_match e he k l h',
            '  · have hp := perm_cells lookupCell _ _ spanLinked colsLinked spanOrder',
            '    rw [← spanMap,← colsMap] at hp',
            '    simpa only [List.flatMap_map,sliceCells,columnCells,Function.comp_def] using hp',
            '  · have hp := perm_cells lookupCell _ _ colsLinked rowsLinked rowOrder',
            '    rw [← colsMap,← rowsMap] at hp',
            '    simpa only [List.flatMap_map,columnCells,rowCells,Function.comp_def] using hp']
    stmt_file('Phase4ALowVanish',imps,out)
if __name__=='__main__': main()
