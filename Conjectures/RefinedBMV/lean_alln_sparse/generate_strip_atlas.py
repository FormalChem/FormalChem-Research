from generate_terms import HERE,NS
import re
ns=NS+'.Phase4ARatio'

def tree(names,starts):
    if len(names)==1:return names[0]
    m=len(names)//2
    return f'(VerifiedBank.join {starts[m]} {tree(names[:m],starts[:m])} {tree(names[m:],starts[m:])})'

def main():
    mods=sorted((int(p.stem.removeprefix('Phase4AStripAxes')),p) for p in HERE.glob('Phase4AStripAxes*.lean'))
    all_names=[];starts=[];imps=[]
    for j,f in mods:
        nums=[int(x) for x in re.findall(r'def stripAxes(\d+)',f.read_text())]
        names=[f'(VerifiedBank.leaf stripAxes{x} stripAxes{x}_valid)' for x in nums]
        mn=f'Phase4AStripAtlasPart{j}';name=f'stripPart{j}'
        out=['import Phase4AStripAtlasCore','import '+f.stem,'namespace '+ns,
             'def '+name+' : VerifiedBank := '+tree(names,nums),'end '+ns]
        (HERE/(mn+'.lean')).write_text('\n'.join(out)+'\n')
        imps.append('import '+mn);all_names.append(name);starts.append(nums[0])
    (HERE/'Phase4AStripAtlas.lean').write_text('\n'.join(imps+['namespace '+ns,
            'def stripAtlas : VerifiedBank := '+tree(all_names,starts),'end '+ns])+'\n')
    for typ,count,begin,stop,shift,anchor in [('Beta',38,18,392,4,'⟨0,0,6⟩'),('Gap',5,5,53,20,'⟨-2,0,8⟩')]:
        for shard in range(count):
            scope=NS+'.Phase4A'+typ+'Strip'
            out=['import Phase4AStripAtlas',f'import Phase4A{typ}Charges{shard}',f'import Phase4A{typ}AxisIds{shard}',
                 'namespace '+scope,'open Phase4ARatio','set_option maxRecDepth 10000','set_option maxHeartbeats 0']
            for k in range(begin+10*shard,min(stop,begin+10*shard+10)):
                out += [f'theorem row{k}_axes : coversRow stripAtlas row{k} row{k}AxisIds {shift} {anchor} = true := by decide +kernel']
            (HERE/f'Phase4A{typ}Comparisons{shard}.lean').write_text('\n'.join(out+['end '+scope])+'\n')

if __name__=='__main__': main()
