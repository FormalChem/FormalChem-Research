from generate_terms import HERE,NS,append_parts
from pathlib import Path
import re
from packed_words import table
from strip_row_source import read_rows
ns=NS+'.Phase4AStrip'
def store(name,imports,scope,lines):
    content=['import '+i for i in dict.fromkeys(imports)]+['namespace '+scope,'set_option maxRecDepth 30000','set_option maxHeartbeats 0',*lines,'end '+scope]
    dst=HERE/(name+'.lean'); text='\n'.join(content)+'\n'
    if not dst.exists() or dst.read_text()!=text: dst.write_text(text)
def address_certificates(direction,files,scope):
    count=149732 if direction=='Gap' else 146747
    imports=[];parts=[];numbers=[];current=[];deps=[]
    full=0;total=0
    for j,source in files:
        ids=[]
        for line in source.read_text().splitlines():
            if line.startswith('def b'):
                values=re.search(r' : Block := ⟨-?\d+,\[([^\]]*)\]',line)[1]
                ids.extend(map(int,values.split(',')))
        mask=0
        for i in ids: mask |= 1<<i
        full |= mask;total += len(ids)
        part=f'addressMask{j}';parts.append(part+'_bits');numbers.append(part+'_size')
        get=f'(targets{j}.flatMap Target.ids)'
        deps.append(f'Phase4A{direction}TargetPart{j}')
        current += [f'def {part} : Nat := {hex(mask)}',
                    f'theorem {part}_bits : Phase4AAddresses.bits {get} = {part} := by decide +kernel',
                    f'theorem {part}_size : {get}.length = {len(ids)} := by decide +kernel']
        if (j+1)%6==0 or j==files[-1][0]:
            name=f'Phase4A{direction}Coverage{j//6}';imports.append(name)
            store(name,['Phase4AAddressBits']+deps,scope,current);current=[];deps=[]
    assert full==(1<<count)-1 and total==count
    proof=[f'theorem targets_cover : (targets.flatMap Target.ids).mergeSort = List.range {count} := by',
           '  apply Phase4AAddresses.sorted_range',
           '  apply Phase4AAddresses.perm_range',
           '  · simp only [targets,List.flatMap_append,Phase4AAddresses.bits_append,'+','.join(parts)+'] <;> decide +kernel',
           '  · simp only [targets,List.flatMap_append,List.length_append,'+','.join(numbers)+'] <;> decide +kernel']
    return imports,proof

def build_gap_layout():
    scope=NS+'.Phase4AStrip.Gap'
    suffix=''
    size=mask=0
    for j in range(16,-1,-1):
        ids=list(range(6*j,min(98,6*j+6)))
        leaves=['targets'+str(i) for i in ids]
        cov='Phase4AGapCoverage'+str(j)
        source=(HERE/(cov+'.lean')).read_text()
        imports=[cov,'Phase4AFootprint']
        if suffix:
            leaves.append(suffix)
            imports.append('Phase4AGapTargetSuffix'+str(j+1))
        validity=leaves[-1]+'_valid'
        for name in reversed(leaves[:-1]):
            validity=f'List.forall_mem_append.mpr ⟨{name}_valid,{validity}⟩'
        positive=[n+'_positive' for n in leaves]
        masks=[f'addressMask{i}_bits' for i in ids]
        sizes=[f'addressMask{i}_size' for i in ids]
        if suffix:
            masks.append(suffix+'_bits')
            sizes.append(suffix+'_size')
        for i in ids:
            mask|=int(re.search(rf'^def addressMask{i} : Nat := (0x[0-9a-fA-F]+)$',source,re.M)[1],16)
            size+=int(re.search(rf'^theorem addressMask{i}_size : .*\.length = (\d+) :=',source,re.M)[1])
        suffix='layoutSuffix'+str(j)
        body=[
            f'def {suffix} : List Target := '+append_parts(leaves),
            f'theorem {suffix}_valid : ∀ g∈{suffix},∀ b∈g.blocks,b.Valid true g.axis := '+validity,
            f'theorem {suffix}_positive : {suffix}.all (fun g => g.Positive 20)=true := by',
            f'  simp only [{suffix},List.all_append,'+','.join(positive)+',Bool.and_self]',
            f'theorem {suffix}_bits : Phase4AAddresses.bits ({suffix}.flatMap Target.ids)={hex(mask)} := by',
            f'  simp only [{suffix},List.flatMap_append,Phase4AAddresses.bits_append,'+','.join(masks)+'] <;> decide +kernel',
            f'theorem {suffix}_size : ({suffix}.flatMap Target.ids).length={size} := by',
            f'  simp only [{suffix},List.flatMap_append,List.length_append,'+','.join(sizes)+'] <;> decide +kernel']
        store('Phase4AGapTargetSuffix'+str(j),imports,scope,body)
        checks=[]
        witnesses=[]
        for i in ids:
            n=min(8,781-8*i)
            name='axisRange'+str(i)
            checks.append(f'private theorem {name} : targets{i}.map Target.axis = axesInRange allAxes {8*i} {n} := by decide +kernel')
            witnesses.append(name)
        deps=['Phase4ATargetAxisRange','Phase4AGapAxesData','Phase4AGapTargetSuffix'+str(j)]
        if j<16:
            deps.append('Phase4AGapAxisRange'+str(j+1))
            witnesses.append('layoutAxes'+str(j+1))
        witness=witnesses[-1]
        for left in reversed(witnesses[:-1]):
            witness=f'(target_axes_append {left} {witness})'
        checks.append(f'theorem layoutAxes{j} : {suffix}.map Target.axis = axesInRange allAxes {48*j} {781-48*j} := '+witness)
        store('Phase4AGapAxisRange'+str(j),deps,scope,checks)
    assert size==149732 and mask==(1<<size)-1
    store('Phase4AGapTargetLayout',['Phase4AGapAxisRange0'],scope,[
        'def targets : List Target := layoutSuffix0',
        'theorem targets_valid : ∀ g ∈ targets,∀ b∈g.blocks,b.Valid true g.axis := layoutSuffix0_valid',
        'theorem targets_positive : targets.all (fun g => g.Positive 20)=true := layoutSuffix0_positive',
        'theorem targets_axes : (targets.map Target.axis).toArray=allAxes.asArray := target_axes_array layoutAxes0',
        'theorem targets_cover : (targets.flatMap Target.ids).mergeSort=List.range 149732 := by',
        '  apply Phase4AAddresses.sorted_range',
        '  apply Phase4AAddresses.perm_range',
        '  · rw [targets,layoutSuffix0_bits] <;> decide +kernel',
        '  · rw [targets,layoutSuffix0_size]'])

def build():
    for direction,nsh,k0,k1,tail,fixed,peak,anchor,rev in [('Gap',5,5,53,20,4,12,(-2,0,8),True),('Beta',38,18,392,4,20,58,(0,0,6),False)]:
        scope=ns+'.'+direction
        files=sorted((int(p.stem.split('Target')[-1]),p) for p in HERE.glob('Phase4A'+direction+'Target[0-9]*.lean'))
        axes=[];blocks=[]
        for shard,p in files:
            lines=p.read_text().splitlines()
            for line in lines:
                m=re.match(r'def axis(\d+) : Target := ⟨\((-?\d+),(\d+),(\d+)\),\[(.*?)\]⟩',line)
                if m:
                    i,x,u,d,names=m.groups();assert int(i)==len(axes)
                    axes.append((int(x),int(u),int(d)));blocks.append(names.split(','))
        assert len(axes) in (781,210)
        lookup={v:i for i,v in enumerate(axes)};size=len(axes);target_parts=[]
        for shard,p in files:
            first=8*shard;last=min(size,first+8)
            names=[f'axis{j}' for j in range(first,last)]
            body=[f'def targets{shard} : List Target := ['+','.join(names)+']']
            lens=[]
            for j in range(first,last):
                pf='List.forall_mem_nil _'
                for b in reversed(blocks[j]):pf=f'List.forall_mem_cons.mpr ⟨{b}_ok,{pf}⟩'
                body.append(f'theorem axis{j}_valid : ∀ b ∈ axis{j}.blocks,b.Valid {str(rev).lower()} axis{j}.axis := '+pf)
                lens.append(f'axis{j}_valid')
            pf='List.forall_mem_nil _'
            for q in reversed(lens):pf=f'List.forall_mem_cons.mpr ⟨{q},{pf}⟩'
            body+= [f'theorem targets{shard}_valid : ∀ g ∈ targets{shard}, ∀ b ∈ g.blocks,b.Valid {str(rev).lower()} g.axis := '+pf,
                    f'theorem targets{shard}_positive : targets{shard}.all (fun g => g.Positive {tail}) = true := by decide +kernel']
            stem=f'Phase4A{direction}TargetPart{shard}';store(stem,[p.stem,'Phase4APlacement'],scope,body);target_parts.append(stem)
        def arr(x):return '#['+','.join(map(str,x))+']'
        label=lambda a:'('+','.join(map(str,a))+')'
        def packed(name,values,width):
            return table(scope,name,values,width).splitlines()[1:-1]
        def balanced(items):
            while len(items)>1:
                items=[f'(RangeCheck.join {items[i]} {items[i+1]})' if i+1<len(items) else items[i] for i in range(0,len(items),2)]
            return items[0]
        def checks(name,fn,count):
            acc=[];witness=[]
            for off in range(0,count,24):
                n=min(24,count-off);proof=f'{name}At{off}';witness.append(proof)
                acc.append(f'private theorem {proof} : RangeCheck ({fn}) {off} {n} := by decide +kernel')
            return acc,balanced(witness)
        body=packed('axisBits',[(-m)+(u<<5)+(d<<10) for m,u,d in axes],15)
        body.append(f'def allAxes : AxisTable := ⟨{size},fun i => axisOfWord (axisBits i)⟩')
        store('Phase4A'+direction+'AxesData',['Phase4APlacement'],scope,body)
        parts=[f'targets{j}' for j,p in files]
        def append_pf(names):
            z=names[-1]
            for name in reversed(names[:-1]):z=f'List.forall_mem_append.mpr ⟨{name},{z}⟩'
            return z
        body=['def targets : List Target := '+append_parts(parts),
              f'theorem targets_valid : ∀ g ∈ targets,∀ b∈g.blocks,b.Valid {str(rev).lower()} g.axis := '+append_pf([p+'_valid' for p in parts]),
              f'theorem targets_positive : targets.all (fun g => g.Positive {tail})=true := by',
              '  simp only [targets,List.all_append,'+','.join(p+'_positive' for p in parts)+',Bool.and_self]',
              'theorem targets_axes : (targets.map Target.axis).toArray=allAxes.asArray := by decide +kernel']
        covers,proof=address_certificates(direction,files,scope)
        if direction=='Gap':
            build_gap_layout()
        else:
            store(f'Phase4A{direction}TargetLayout',target_parts+['Phase4A'+direction+'AxesData','Phase4AFootprint']+covers,scope,body+proof)
        for shard in range(nsh):
            ch='Phase4A'+direction+'Charges'+str(shard)
            s=(HERE/(ch+'.lean')).read_text()
            body=[f'open {NS}.Phase4A{direction}Strip']
            for record in read_rows(s):
                k=record.order;tail_axes=record.axes
                tags=[0]*size;tags[lookup[anchor]]=1;neg=[]
                for j,ax in enumerate(tail_axes):
                    idx=lookup[ax];assert tags[idx]==0
                    tags[idx]=j+2;neg.append(idx)
                body += packed(f'tags{k}',tags,10)+packed(f'negative{k}',neg,10)
                body.append(f'def place{k} : Placement := ⟨{lookup[anchor]},{len(neg)},tags{k},negative{k}⟩')
                cs,csProof=checks(f'validCost{k}',f'place{k}.costOK row{k} allAxes',len(neg))
                ts,tsProof=checks(f'validTag{k}',f'place{k}.tagOK',len(tags))
                body+=cs+ts+[f'theorem place{k}_ok : place{k}.valid row{k} {label(anchor)} allAxes=true :=',
                    f'  place{k}.valid_of_checks row{k} {label(anchor)} allAxes (by decide +kernel) {csProof} {tsProof}']
            store(f'Phase4A{direction}Place{shard}',[ch,'Phase4APlacement','Phase4A'+direction+'AxesData'],scope,body)
        print(direction,size,'ordered targets',nsh,'placement shards',flush=True)
if __name__=='__main__': build()
