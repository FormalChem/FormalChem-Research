"""Link the three evaluation orders through column-local integer addresses."""
from generate_terms import HERE, NS
import re

ns=NS+'.LowOrders'

def members(file, definition):
    pat=rf'^def {definition} : List Cell := \[([^\]]*)\]'
    body=re.search(pat,file.read_text(),re.M).group(1)
    return re.findall(r'c\d+q\d+',body)

def stmt_file(name,imports,body):
    lines=[f'import {mod}' for mod in dict.fromkeys(imports)]
    lines += [f'namespace {ns}','set_option maxRecDepth 40000','set_option maxHeartbeats 0',*body,f'end {ns}']
    (HERE/(name+'.lean')).write_text('\n'.join(lines)+'\n')

def array(values):
    return '#['+','.join(map(str,values))+']'

def ids(values):
    return '['+','.join(map(str,values))+']'

def partition(name, names):
    body=[f'def {name} : List Packet := ['+','.join(names)+']']
    pf='List.forall_mem_nil _'
    for n in reversed(names):
        pf=f'List.forall_mem_cons.mpr ⟨{n}_linked,{pf}⟩'
    return body+[f'theorem {name}_linked : ∀ p ∈ {name}, p.Linked lookupCell := {pf}']

def main():
    cols=[members(HERE/f'Phase4ALowColumn{j//5}.lean',f'col{j}') for j in range(85)]
    address={n:j*256+i for j,c in enumerate(cols) for i,n in enumerate(c)}
    out=['private def arrays : Array (Array Cell) := '+array([f'col{j}.toArray' for j in range(85)]),
        'def lookupCell (n : Nat) : Cell := (((arrays[n/256]?).getD #[])[n%256]?).getD default']
    stmt_file('Phase4ARateLookup',[f'Phase4ALowColumn{i}' for i in range(17)]+['Phase4ARatePartition'],out)
    for j0 in range(0,85,5):
        shard=j0//5
        out=[];names=[]
        for j in range(j0,min(j0+5,85)):
            pack=f'colPacket{j}'
            out += [f'def {pack} : Packet := ⟨{ids([address[n] for n in cols[j]])},col{j}⟩',
                    f'theorem {pack}_linked : {pack}.Linked lookupCell := by rfl',
                    f'def verifiedCol{j} : Column := ⟨{pack},q{j},'+array([f'col{j}k{k}' for k in range(18,26)])+'⟩',
                    f'theorem checkedCol{j} : verifiedCol{j}.Checked := by',
                    f'  refine ⟨col{j}_digits,col{j}_mass,by decide +kernel,betaVanish{j},?_⟩',
                    '  intro i; fin_cases i']
            out += [f'  · exact eq_of_beq col{j}k{k}_ok' for k in range(18,26)]
            names.append(pack)
        stmt_file(f'Phase4AColPacket{shard}',['Mathlib.Tactic.FinCases','Mathlib.Data.Fintype.Basic','Phase4ARateLookup',f'Phase4ALowProjection{shard}'],out+partition(f'colPackets{shard}',names))
    for i0 in range(0,233,16):
        shard=i0//16;out=[];names=[]
        for i in range(i0,min(i0+16,233)):
            pack=f'rowPacket{i}';cs=members(HERE/f'Phase4ALowRow{shard}.lean',f'row{i}')
            out += [f'def {pack} : Packet := ⟨{ids([address[n] for n in cs])},row{i}⟩',
                    f'theorem {pack}_linked : {pack}.Linked lookupCell := by rfl',
                    f'def verifiedRow{i} : Row := ⟨{pack},b{i}⟩',
                    f'theorem checkedRow{i} : verifiedRow{i}.Checked := by',
                    f'  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,gapVanish{i}⟩']
            names.append(pack)
        stmt_file(f'Phase4ARowPacket{shard}',['Phase4ARateLookup',f'Phase4ALowRow{shard}'],out+partition(f'rowPackets{shard}',names))
    loc=[]
    for f in sorted(HERE.glob('Phase4AWordsSliced*At*.lean')):
        s,n,m,r,c=map(int,re.search(r'Phase4ASpanRecord (\d+) (\d+) (\d+) (\d+) (\d+)',f.read_text()).groups())
        loc.append((s,n,m,r,c,f.stem))
    loc.sort()
    for j0 in range(0,len(loc),8):
        shard=j0//8;out=[];imports=['Phase4ARateLookup'];names=[]
        for s,n,m,r,c,proof in loc[j0:j0+8]:
            base=f'R{r}M{m}';pack=f'spanPacket{base}';mod='Phase4ARate'+base
            cs=members(HERE/(mod+'.lean'),'rate'+base)
            out += [f'def {pack} : Packet := ⟨{ids([address[x] for x in cs])},rate{base}⟩',
                    f'theorem {pack}_linked : {pack}.Linked lookupCell := by rfl']
            imports.append(mod);names.append(pack)
        stmt_file(f'Phase4ASpanPacket{shard}',imports,out+partition(f'spanPackets{shard}',names))
    print(len(address),'column addresses;',len(loc),'physical slices',flush=True)

if __name__=='__main__': main()
